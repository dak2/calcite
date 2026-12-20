class Calcite
  # The first traversal reuses the compiler's scope and control flow rules.
  # Each argument starts with all possible types. Each constraint describes
  # legal tuples of types, so a later use can narrow an earlier call.
  module Inference
    private

    def infer_types
      pending = @pending.dup
      @constraints = []
      @pending.keys.each { |name| compile_method(name) }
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

    def constrain(node, types, choices)
      @constraints << [node, types.map { |t| Array(t) }, choices.dup]
    end

    def equal_types(node, a, b)
      return constrain(node, [a, b], TYPES.values.map { |t| [t, t] }) if @constraints
      fail_at(node, "expected #{a}, got #{b}") unless a == b
    end

    def infer_operation(n, receiver, args, env)
      arg_types = args.map { |arg| expression(arg, env).last }
      operands = [receiver, *arg_types]
      result = case n.name
               when :+, :==, :!=
                 equal_types(n, receiver, arg_types.first)
                 n.name == :+ ? receiver : "Bool"
               when :include?
                 constrain(n, operands, [["String", "String"], ["List Int", "Int"]])
                 "Bool"
               when :length, :size, :empty?
                 constrain(n, operands, [["String"], ["List Int"]])
                 n.name == :empty? ? "Bool" : "Int"
               when :start_with?, :end_with?
                 constrain(n, operands, [["String", "String"]])
                 "Bool"
               when :sum, :reverse
                 equal_types(n, receiver, "List Int")
                 n.name == :sum ? "Int" : "List Int"
               when :sort, :uniq, :first, :last, :any?
                 equal_types(n, receiver, "List Int")
                 if %i[first last].include?(n.name)
                   "Int"
                 else
                   n.name == :any? ? "Bool" : "List Int"
                 end
               when :[]
                 constrain(n, operands, [["List Int", "Int"]])
                 "Int"
               when :!
                 equal_types(n, receiver, "Bool")
                 "Bool"
               when :-, :*, :/, :div, :%, :-@, :abs, :<, :>, :<=, :>=,
                    :even?, :odd?, :zero?, :positive?, :negative?
                 operands.each { |t| equal_types(n, t, "Int") }
                 %i[- * / div % -@ abs].include?(n.name) ? "Int" : "Bool"
               else
                 fail_at(n, "unsupported operation #{n.name}")
               end
      ["", result]
    end
  end
end
