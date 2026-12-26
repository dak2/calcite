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
          type.size > 1 && type.include?("Int") && type.select! { |t| t == "Int" }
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

    def empty_array?(node) = node.is_a?(Ast::ArrayNode) && node.elements.empty?

    def infer_operation(n, receiver, args, env)
      arg_types = args.map { |arg| expression(arg, env).last }
      operands = [receiver, *arg_types]
      result = case n.name
               when :==, :!=
                 if [receiver, arg_types.first].any? { |t| NULLABLE.include?(t) }
                   coerce(n, ["", receiver], OPTION)
                   coerce(n, ["", arg_types.first], OPTION)
                 elsif receiver == STRINGS && empty_array?(args.first)
                   # Not unified: `[]` is typed as the string array it is compared with.
                 else
                   equal_types(n, receiver, arg_types.first)
                 end
                 "Bool"
               when :+
                 equal_types(n, receiver, arg_types.first)
                 receiver
               when :nil?
                 fail_at(n, "expected an Integer? or [Integer, Integer]? value. Supply a signature with --rbs FILE") unless [OPTION, PAIR_OPTION].include?(receiver)
                 "Bool"
               when :include?
                 constrain(n, operands, [["String", "String"], ["List Int", "Int"]])
                 "Bool"
               when :count, :index, :find_index
                 fail_at(n, "expected one argument") unless args.size == 1
                 constrain(n, operands, [["List Int", "Int"]])
                 n.name == :count ? "Int" : OPTION
               when :length, :size, :empty?
                 constrain(n, operands, [["String"], ["List Int"], [PAIRS], [STRINGS]])
                 n.name == :empty? ? "Bool" : "Int"
               when :chars
                 fail_at(n, "expected zero arguments") unless args.empty?
                 equal_types(n, receiver, "String")
                 STRINGS
               when :split
                 equal_types(n, receiver, "String")
                 equal_types(n, arg_types.first, "String")
                 STRINGS
               when :join
                 fail_at(n, "expected zero or one argument") unless args.size <= 1
                 constrain(n, operands, args.empty? ? [[STRINGS]] : [[STRINGS, "String"]])
                 "String"
               when :start_with?, :end_with?
                 constrain(n, operands, [["String", "String"]])
                 "Bool"
               when :sum
                 args.empty? ? equal_types(n, receiver, "List Int") : constrain(n, operands, [["List Int", "Int"]])
                 "Int"
               when :reverse
                 fail_at(n, "expected zero arguments") unless args.empty?
                 constrain(n, operands, [["List Int"], ["String"], [PAIRS]])
                 receiver
               when :min, :max
                 if args.empty?
                   equal_types(n, receiver, "List Int")
                   OPTION
                 else
                   constrain(n, operands, [["List Int", "Int"]])
                   "List Int"
                 end
               when :fetch
                 fail_at(n, "expected two arguments") unless args.size == 2
                 constrain(n, operands, [["List Int", "Int", "Int"]])
                 "Int"
               when :take, :drop
                 constrain(n, operands, [["List Int", "Int"]])
                 "List Int"
               when :rotate
                 args.empty? ? equal_types(n, receiver, "List Int") : constrain(n, operands, [["List Int", "Int"]])
                 "List Int"
               when :first, :last
                 if args.empty? && receiver == PAIRS
                   fail_at(n, "expected an array a guard has shown to be nonempty") unless proved_nonempty?(n.receiver)
                   PAIR
                 elsif args.empty?
                   equal_types(n, receiver, "List Int")
                   proved_nonempty?(n.receiver) ? "Int" : OPTION
                 else
                   constrain(n, operands, [["List Int", "Int"]])
                   "List Int"
                 end
               when :sort, :uniq, :any?
                 equal_types(n, receiver, "List Int") unless n.name == :any? && [PAIRS, STRINGS].include?(receiver)
                 n.name == :any? ? "Bool" : "List Int"
               when :[]
                 constrain(n, operands, [["List Int", "Int"], [PAIR, "Int"], [PAIRS, "Int"]])
                 receiver == PAIRS ? PAIR : "Int"
               when :divmod
                 operands.each { |t| equal_types(n, t, "Int") }
                 PAIR
               when :to_s
                 equal_types(n, receiver, "Int")
                 "String"
               when :!
                 equal_types(n, receiver, "Bool")
                 "Bool"
               when :-
                 constrain(n, operands, [["Int", "Int"], ["List Int", "List Int"]])
                 @defaultable.concat(operands.grep(Array))
                 receiver
               when :<, :>, :<=, :>=
                 constrain(n, operands, [["Int", "Int"], ["String", "String"]])
                 @defaultable.concat(operands.grep(Array))
                 "Bool"
               when :<=>
                 constrain(n, operands, [["Int", "Int"], ["String", "String"]])
                 @defaultable.concat(operands.grep(Array))
                 "Int"
               when :&, :|
                 operands.each { |t| equal_types(n, t, "List Int") }
                 "List Int"
               when :*
                 constrain(n, operands, [["Int", "Int"], ["List Int", "Int"], ["String", "Int"]])
                 @defaultable.concat(operands.grep(Array))
                 receiver
               when :/, :div, :%, :-@, :abs, :succ, :pred, :**, :gcd, :lcm, :clamp, :between?,
                    :even?, :odd?, :zero?, :positive?, :negative?
                 operands.each { |t| equal_types(n, t, "Int") }
                 %i[- * / div % -@ abs succ pred ** gcd lcm clamp].include?(n.name) ? "Int" : "Bool"
               else
                 fail_at(n, "unsupported operation #{n.name}")
               end
      ["", result]
    end
  end
end
