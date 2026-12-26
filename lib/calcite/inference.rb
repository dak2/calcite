class Calcite
  # The first traversal reuses the compiler's scope and control flow rules.
  # Each argument starts with all possible types. Each constraint describes
  # legal tuples of types, so a later use can narrow an earlier call.
  module Inference
    private

    def infer_types
      pending = @pending.dup
      @constraints = []
      @defaultable = []
      @pending.keys.each { |name| compile_method(name) }
      propagate
      # Not a list or string: a bare `a - b`, `a * b` or `a < b` has no evidence for either, so it stays an Int.
      # Not every ambiguous variable: `a.include?(b)` must still ask for a signature.
      loop do
        defaulted = @defaultable.select do |type|
          type.size > 1 && type.include?(INT) && type.select! { |t| t == INT }
        end
        break if defaulted.empty?
        propagate
      end

      @functions.each do |name, f|
        @signatures[name] = f.env.map do |key, type|
          candidates = Array(type)
          fail_at(pending[name], "ambiguous type for #{name}.#{key}. Supply a signature with --rbs FILE") unless candidates.one?
          candidates.first
        end
      end
      @constraints = nil
      @functions.clear
      @pending = pending
    end

    def propagate
      loop do
        changed = false
        @constraints.each do |node, vars, choices|
          choices.select! { |row| vars.each_index.all? { |i| vars[i].include?(row[i]) } }
          fail_at(node, "incompatible types") if choices.empty?
          vars.each_with_index do |var, i|
            allowed = choices.map { |row| row[i] }
            changed = true if var.select! { |t| allowed.include?(t) }
          end
        end
        break unless changed
      end
    end

    def constrain(node, types, choices)
      @constraints << [node, types.map { |t| Array(t) }, choices.dup]
    end

    def equal_types(node, a, b)
      return constrain(node, [a, b], EQUATABLE.map { |t| [t, t] }) if @constraints
      fail_at(node, "expected #{a}, got #{b}") unless a == b
    end

    def infer_operation(n, receiver, args, env)
      # Not unified blindly: `[]` or `[x.to_s]` beside a string array is a string array.
      hint = STRINGS if receiver == STRINGS && %i[== !=].include?(n.name)
      arg_types = args.map { |arg| expression(arg, env, want: hint).last }
      operands = [receiver, *arg_types]
      result = case n.name
               when :==, :!=
                 if [receiver, arg_types.first].any? { |t| NULLABLE.include?(t) }
                   coerce(n, ["", receiver], OPTION)
                   coerce(n, ["", arg_types.first], OPTION)
                 else
                   equal_types(n, receiver, arg_types.first)
                 end
                 BOOL
               when :+
                 equal_types(n, receiver, arg_types.first)
                 receiver
               when :nil?
                 fail_at(n, "expected an Integer? or [Integer, Integer]? value. Supply a signature with --rbs FILE") unless [OPTION, PAIR_OPTION].include?(receiver)
                 BOOL
               when :include?
                 constrain(n, operands, [[STRING, STRING], [INTS, INT]])
                 BOOL
               when :count, :index, :find_index
                 fail_at(n, "expected one argument") unless args.size == 1
                 constrain(n, operands, [[INTS, INT]])
                 n.name == :count ? INT : OPTION
               when :length, :size, :empty?
                 constrain(n, operands, [[STRING], [INTS], [PAIRS], [STRINGS]])
                 n.name == :empty? ? BOOL : INT
               when :chars
                 fail_at(n, "expected zero arguments") unless args.empty?
                 equal_types(n, receiver, STRING)
                 STRINGS
               when :split
                 equal_types(n, receiver, STRING)
                 equal_types(n, arg_types.first, STRING)
                 STRINGS
               when :join
                 fail_at(n, "expected zero or one argument") unless args.size <= 1
                 constrain(n, operands, args.empty? ? [[STRINGS]] : [[STRINGS, STRING]])
                 STRING
               when :start_with?, :end_with?
                 constrain(n, operands, [[STRING, STRING]])
                 BOOL
               when :sum
                 args.empty? ? equal_types(n, receiver, INTS) : constrain(n, operands, [[INTS, INT]])
                 INT
               when :reverse
                 fail_at(n, "expected zero arguments") unless args.empty?
                 constrain(n, operands, [[INTS], [STRING], [PAIRS], [STRINGS]])
                 receiver
               when :min, :max
                 if args.empty?
                   equal_types(n, receiver, INTS)
                   OPTION
                 else
                   constrain(n, operands, [[INTS, INT]])
                   INTS
                 end
               when :fetch
                 fail_at(n, "expected two arguments") unless args.size == 2
                 constrain(n, operands, [[INTS, INT, INT]])
                 INT
               when :take, :drop
                 constrain(n, operands, [[INTS, INT]])
                 INTS
               when :rotate
                 args.empty? ? equal_types(n, receiver, INTS) : constrain(n, operands, [[INTS, INT]])
                 INTS
               when :first, :last
                 if args.empty? && receiver == PAIRS
                   fail_at(n, "expected an array a guard has shown to be nonempty") unless proved_nonempty?(n.receiver)
                   PAIR
                 elsif args.empty?
                   equal_types(n, receiver, INTS)
                   proved_nonempty?(n.receiver) ? INT : OPTION
                 else
                   constrain(n, operands, [[INTS, INT]])
                   INTS
                 end
               when :sort, :uniq, :any?
                 equal_types(n, receiver, INTS) unless n.name == :any? && [PAIRS, STRINGS].include?(receiver)
                 n.name == :any? ? BOOL : INTS
               when :[]
                 constrain(n, operands, [[INTS, INT], [PAIR, INT], [PAIRS, INT]])
                 receiver == PAIRS ? PAIR : INT
               when :divmod
                 operands.each { |t| equal_types(n, t, INT) }
                 PAIR
               when :to_s
                 equal_types(n, receiver, INT)
                 STRING
               when :!
                 equal_types(n, receiver, BOOL)
                 BOOL
               when :-
                 constrain(n, operands, [[INT, INT], [INTS, INTS]])
                 @defaultable.concat(operands.grep(Array))
                 receiver
               when :<, :>, :<=, :>=
                 constrain(n, operands, [[INT, INT], [STRING, STRING]])
                 @defaultable.concat(operands.grep(Array))
                 BOOL
               when :<=>
                 constrain(n, operands, [[INT, INT], [STRING, STRING]])
                 @defaultable.concat(operands.grep(Array))
                 INT
               when :&, :|
                 operands.each { |t| equal_types(n, t, INTS) }
                 INTS
               when :*
                 constrain(n, operands, [[INT, INT], [INTS, INT], [STRING, INT]])
                 @defaultable.concat(operands.grep(Array))
                 receiver
               when :/, :div, :%, :-@, :abs, :succ, :pred, :**, :gcd, :lcm, :clamp, :between?,
                    :even?, :odd?, :zero?, :positive?, :negative?
                 operands.each { |t| equal_types(n, t, INT) }
                 %i[- * / div % -@ abs succ pred ** gcd lcm clamp].include?(n.name) ? INT : BOOL
               else
                 fail_at(n, "unsupported operation #{n.name}")
               end
      ["", result]
    end
  end
end
