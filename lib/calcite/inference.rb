class Calcite
  # The first traversal reuses the compiler's scope and control flow rules.
  # Each argument starts with all possible types. Each constraint describes
  # legal tuples of types, so a later use can narrow an earlier call.
  module Inference
    private

    # Not a check of the program: a file without unannotated methods is solved only for its `[]`,
    # and a failure here leaves the precise errors to the compile that follows.
    def solve_types
      @empty_vars = {}
      @empty_types = {}
      return infer_types if @annotations.value?(nil)

      pending = @pending.dup
      begin
        infer_types
      rescue Error
        @empty_types = settle_empty_lists
        @constraints = nil
        @functions.clear
        @pending = pending
        @facts = Set.new
        @current = nil
        @self_function = nil
        @result_want = nil
      end
    end

    # Not a verdict: the program is rejected later with a precise error, and this only decides
    # each `[]` from the constraints that still hold, so that error is not blamed on a `[]`.
    def settle_empty_lists
      constraints = @constraints.reject { |_, _, choices| choices.empty? }
      loop do
        changed = false
        constraints.each do |_, vars, choices|
          rows = choices.select { |row| vars.each_index.all? { |i| vars[i].include?(row[i]) } }
          next if rows.empty?

          choices.replace(rows)
          vars.each_with_index do |var, i|
            allowed = rows.map { |row| row[i] }
            changed = true if var.select! { |t| allowed.include?(t) }
          end
        end
        break unless changed
      end
      @empty_vars.transform_values { |type| type.include?(INTS) ? INTS : type.first }
    end

    # Not a copy: the variable stays open unless exactly one candidate is left.
    def only(type) = type.one? ? type.first : type

    # Not a guess: a block needs its element type now, so use what the constraints so far already settle.
    def settled(type)
      return type unless @constraints && type.is_a?(Array) && type.include?(STRINGS)

      propagate_new
      only(type)
    end

    # Not only `[]`: an element or block result may be a variable that the constraints already fix.
    def resolved(type)
      return type unless @constraints && type.is_a?(Array)

      propagate_new
      only(type)
    end

    # Not an integer array yet: elements whose type is still open make a list variable, so a later use can pick strings.
    # Keyed by role and position: a literal and the `map` called on it start at the same place.
    def list_of_open(key, elements)
      list = @empty_vars["of:#{key}"] ||= [INTS, STRINGS]
      elements.each { |item, type| constrain(item, [type, list], [[INT, INTS], [STRING, STRINGS]]) }
      ["", list]
    end

    # Not INT by default: a `[]` still open between integers and strings has an element that is open too.
    def open_list?(type) = type.is_a?(Array) && type.size > 1 && type.all? { |t| ELEMENTS.key?(t) }

    def element_of(node, list)
      element = list.map { |t| ELEMENTS.fetch(t) }
      @elements << element
      constrain(node, [list, element], list.map { |t| [t, ELEMENTS.fetch(t)] })
      element
    end

    # One type variable per `[]`: an integer array unless a use says string array.
    def empty_list_var(n)
      key = empty_key(n)
      return [empty_list(@empty_types[key]), @empty_types[key]] unless @constraints

      ["", @empty_vars[key] ||= [INTS, STRINGS]]
    end

    # Not the node itself: a counted loop with a block parameter rebuilds its body, and a copy is the same `[]`.
    def empty_key(n) = "#{n.line}:#{n.column}"

    def infer_types
      pending = @pending.dup
      @constraints = []
      @watchers = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      @propagated = 0
      @defaultable = []
      @elements = []
      @pending.keys.each { |name| compile_method(name) }
      propagate
      apply_defaults
      @empty_types = @empty_vars.transform_values(&:first)

      signatures_from(pending)
      @constraints = nil
      @functions.clear
      @pending = pending
    end

    # Not a list or string: a bare `a - b`, `a * b` or `a < b` has no evidence for either, so it stays an Int.
    # Not every ambiguous variable: `a.include?(b)` must still ask for a signature.
    def apply_defaults
      loop do
        defaulted = @defaultable.select do |type|
          type.size > 1 && type.include?(INT) && type.select! { |t| t == INT }
        end
        break if defaulted.empty?

        propagate
      end
      defaulted = @empty_vars.values.select { |type| type.size > 1 && type.select! { |t| t == INTS } }
      propagate unless defaulted.empty?
    end

    def signatures_from(pending)
      @functions.each do |name, f|
        @signatures[name] = f.env.map do |key, type|
          candidates = Array(type)
          fail_at(pending[name], "ambiguous type for #{name}.#{key}. Supply a signature with --rbs FILE") unless candidates.one?
          candidates.first
        end
      end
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
      vars = types.map { |t| Array(t) }
      vars.each { |var| @watchers[var] << @constraints.size if var.size > 1 }
      @constraints << [node, vars, choices.dup]
    end

    # Not a full pass per call: only the constraints added since, and those that share a narrowed variable.
    # Narrowing is monotone, so the result equals the full pass; a failure is undone and rerun there for its error.
    def propagate_new
      undo = []
      queue = (@propagated...@constraints.size).to_a
      queued = queue.to_h { |i| [i, true] }
      until queue.empty?
        i = queue.pop
        queued.delete(i)
        _, vars, choices = @constraints[i]
        rows = choices.select { |row| vars.each_index.all? { |k| vars[k].include?(row[k]) } }
        if rows.size != choices.size
          undo << [choices, choices.dup]
          choices.replace(rows)
        end
        if rows.empty?
          undo.reverse_each { |list, old| list.replace(old) }
          return propagate
        end
        vars.each_with_index do |var, k|
          allowed = rows.map { |row| row[k] }
          kept = var.select { |t| allowed.include?(t) }
          next if kept.size == var.size

          undo << [var, var.dup]
          var.replace(kept)
          @watchers[var].each do |j|
            next if queued[j]

            queued[j] = true
            queue << j
          end
        end
      end
      @propagated = @constraints.size
    end

    def equal_types(node, a, b)
      return constrain(node, [a, b], (EQUATABLE + record_types).map { |t| [t, t] }) if @constraints
      fail_at(node, "expected #{a}, got #{b}") unless a == b
    end

    def infer_operation(n, receiver, args, env)
      receiver = settled(receiver) if %i[first last []].include?(n.name)
      # Not unified blindly: `[x.to_s]` beside a string array is a string array.
      hint = STRINGS if settled(receiver) == STRINGS && %i[== !=].include?(n.name)
      arg_types = args.map { |arg| expression(arg, env, want: hint).last }
      operands = [receiver, *arg_types]
      result = case n.name
               when :==, :!=
                 if [receiver, arg_types.first].any? { |t| NULLABLE.include?(t) || t == STRING_OPTION || record_option?(t) }
                   want = option_for([receiver, arg_types.first])
                   coerce(n, ["", receiver], want)
                   coerce(n, ["", arg_types.first], want)
                 else
                   equal_types(n, receiver, arg_types.first)
                 end
                 BOOL
               when :+
                 equal_types(n, receiver, arg_types.first)
                 receiver
               when :nil?
                 fail_at(n, "expected a nullable value. Supply a signature with --rbs FILE") unless receiver == OPTION || receiver == STRING_OPTION || pair_option?(receiver) || record_option?(receiver)
                 BOOL
               when :include?
                 # Not a new row: an unknown receiver stays a String or integer array, so no signature changes.
                 constrain(n, operands, settled(receiver) == STRINGS ? [[STRINGS, STRING]] : [[STRING, STRING], [INTS, INT]])
                 BOOL
               when :count, :index, :find_index
                 fail_at(n, "expected one argument") unless args.size == 1
                 constrain(n, operands, settled(receiver) == STRINGS ? [[STRINGS, STRING]] : [[INTS, INT]])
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
                 # Not a guess from a variable default: strings only when the receiver is known to be strings or is open and the default is a string literal.
                 if settled(receiver) == STRINGS || (open_list?(receiver) && args.last.is_a?(Ast::StringNode))
                   constrain(n, operands, [[STRINGS, INT, STRING]])
                   STRING
                 else
                   constrain(n, operands, [[INTS, INT, INT]])
                   INT
                 end
               when :take, :drop
                 if settled(receiver) == STRINGS
                   constrain(n, operands, [[STRINGS, INT]])
                   STRINGS
                 else
                   constrain(n, operands, [[INTS, INT]])
                   INTS
                 end
               when :rotate
                 args.empty? ? equal_types(n, receiver, INTS) : constrain(n, operands, [[INTS, INT]])
                 INTS
               when :first, :last
                 if args.empty? && [PAIRS, STRINGS].include?(receiver)
                   if receiver == STRINGS && !proved_nonempty?(n.receiver)
                     STRING_OPTION
                   else
                     fail_at(n, "expected an array a guard has shown to be nonempty") unless proved_nonempty?(n.receiver)
                     receiver == PAIRS ? PAIR : STRING
                   end
                 elsif args.empty? && proved_nonempty?(n.receiver, option: true) && open_list?(receiver)
                   element_of(n, receiver)
                 elsif args.empty?
                   equal_types(n, receiver, INTS)
                   proved_nonempty?(n.receiver, option: true) ? INT : OPTION
                 else
                   # Not a new guess: an array of strings only when the receiver is already known to be one.
                   list = settled(receiver) == STRINGS ? STRINGS : INTS
                   constrain(n, operands, [[list, INT]])
                   list
                 end
               when :sort, :uniq
                 # Not an open receiver: a `[]` still defaults to integers, as before.
                 if settled(receiver) == STRINGS
                   constrain(n, operands, [[STRINGS]])
                   STRINGS
                 else
                   equal_types(n, receiver, INTS)
                   INTS
                 end
               when :any?
                 # Not an identity test: a `[]` receiver is still a variable here.
                 constrain(n, operands, [[INTS], [PAIRS], [STRINGS]])
                 BOOL
               when :[]
                 constrain(n, operands, [[INTS, INT], [PAIR, INT], [PAIRS, INT], [STRINGS, INT]])
                 open_list?(receiver) ? element_of(n, receiver) : { PAIRS => PAIR, STRINGS => STRING }.fetch(receiver, INT)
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
