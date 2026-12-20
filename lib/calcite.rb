require "prism"
require "set"
require_relative "calcite/inference"
require_relative "calcite/comparison"
require_relative "calcite/signatures"

class Calcite
  include Inference
  include Signatures

  class Error < StandardError; end
  TYPES = { "Integer" => "Int", "bool" => "Bool", "String" => "String", "Array[Integer]" => "List Int" }.freeze
  # Not decreasing_tactic: it cannot read Bool guards such as `decide (n <= 0)`.
  DECREASING = "all_goals (first | omega | (simp at *; omega) | (simp_all; omega))"
  Function = Data.define(:name, :env, :type, :body, :termination)

  def initialize(source, rbs: nil)
    @functions = {}
    @helpers = Hash.new { |h, k| h[k] = [] }
    @loops = Hash.new(0)
    @facts = Set.new
    parsed = Prism.parse(source)
    error = parsed.errors.first
    fail_at(error, error.message) if error
    @comments = parsed.comments.to_h { |c| [c.location.start_line, c.location.slice.strip] }
    @pending = {}
    @constants = {}
    methods = method_nodes(parsed.value.statements.body)
    methods.each do |node|
      fail_at(node, "expected a method definition") unless node.is_a?(Prism::DefNode)
      if @module_name
        fail_at(node, "expected def self.method") unless node.receiver.is_a?(Prism::SelfNode)
      elsif node.receiver
        fail_at(node, "expected a top-level method")
      end
      unless node.name.match?(/\A[a-z][a-z0-9]*(?:_[a-z0-9]+)*\??\z/) && !@pending.key?(node.name)
        fail_at(node, "expected unique snake_case name")
      end
      @pending[node.name] = node
    end
    @annotations = @pending.transform_values { |node| annotations(node) }
    read_rbs(rbs) if rbs
    @signatures = {}
    infer_types if @annotations.value?(nil)
    @pending.keys.each { |name| compile_method(name) }
    @comments.each do |line, text|
      if text.match?(/\A#\s*(?:requires|ensures):/)
        raise Error, "#{line}: move this property to a Lean file and pass --proofs FILE"
      end
      raise Error, "#{line}: misplaced signature" if text.start_with?("#:")
    end
    raise Error, "no methods found" if @functions.empty?
  end

  def namespace = "Rules"

  def definitions
    # Each helper goes right before its host, so the helpers' callees come first.
    ordered = @functions.values.flat_map { |f| [*@helpers[f.name].map { |h| [h, true] }, [f, false]] }
    defs = ordered.map do |f, helper|
      # Not a lint fix per loop: a helper takes every local, so some go unused.
      quiet = helper ? "set_option linter.unusedVariables false in\n" : ""
      measure = f.termination && "\ntermination_by #{f.termination}\ndecreasing_by #{DECREASING}"
      "#{quiet}def «#{f.name}» #{binders(f)} : #{f.type} :=\n  #{f.body}#{measure}"
    end
    "namespace #{namespace}\n\n#{defs.join("\n\n")}\n\nend #{namespace}\n"
  end

  def exports
    @functions.keys.map { |name| "#{namespace}.#{name}" }
  end

  private

  def method_nodes(nodes)
    mod = nodes.first
    return nodes unless nodes.size == 1 && mod.is_a?(Prism::ModuleNode)
    unless mod.constant_path.is_a?(Prism::ConstantReadNode) && mod.body.is_a?(Prism::StatementsNode)
      fail_at(mod, "expected one named module with a method body")
    end

    @module_name = mod.name
    constants, methods = mod.body.body.partition { |n| n.is_a?(Prism::ConstantWriteNode) }
    constants.each do |node|
      fail_at(node, "duplicate constant") if @constants.key?(node.name)
      fail_at(node, "expected integer constant") unless node.value.is_a?(Prism::IntegerNode)
      @constants[node.name] = expression(node.value, {})
    end
    methods
  end

  def fail_at(node, message)
    loc = node.location
    raise Error, "#{loc.start_line}:#{loc.start_column + 1}: #{message}"
  end

  def local(name)
    raise Error, "unsupported identifier #{name}" unless name.match?(/\A[a-zA-Z_][a-zA-Z_0-9]*\z/)
    "v_#{name}"
  end
  def binders(f) = f.env.map { |k, t| "(#{local(k)} : #{t})" }.join(" ")

  def annotations(node)
    line = node.location.start_line - 1
    comment = @comments[line]
    return unless comment&.start_with?("#:")
    @comments.delete(line)
    match = /\A#:\s*\(([^()]*)\)\s*->\s*(Integer|bool|String|Array\[Integer\])\z/.match(comment)
    fail_at(node, "invalid signature") unless match
    args = match[1].strip
    types = args.empty? ? [] : args.split(",", -1).map { |s| TYPES[s.strip] }
    fail_at(node, "unknown argument type") if types.include?(nil)
    [types, TYPES.fetch(match[2])]
  end

  # Emit each callee before its callers. Only a method's own name resolves to
  # itself (see @current), so mutual recursion still finds no definition.
  def compile_method(name)
    return @functions[name] if @functions.key?(name)
    n = @pending.delete(name)
    return unless n

    types, result = @annotations[name]
    params = n.parameters
    args = params&.requireds || []
    types ||= @signatures[name] || args.map { TYPES.values }
    unless args.size == types.size && (!params || params.compact_child_nodes == args) &&
           args.all? { |a| a.is_a?(Prism::RequiredParameterNode) }
      fail_at(n, "expected #{types.size} required positional parameters")
    end
    env = args.map(&:name).zip(types).to_h
    fail_at(n, "duplicate argument") if env.size != args.size
    fail_at(n, "empty or exceptional method") unless n.body.is_a?(Prism::StatementsNode)
    calls = self_calls(n.body, n.name)
    previous = [@current, @self_function, @facts]
    @current = n.name
    # Not the caller's guards: the callee's locals are unrelated names.
    @facts = Set.new
    if calls.empty?
      code, actual = sequence(n.body.body, env)
      result ||= actual
      equal_types(n, result, actual)
    else
      code, result = recursive_body(n, env, result)
    end
    @current, @self_function, @facts = previous
    measure = termination(n, env, calls) if !calls.empty? && !@constraints
    @functions[n.name] = Function.new(n.name, env, result, code, measure)
  end

  # A recursive call needs its result type before the body is known. Try each
  # type and keep the only one the body agrees with.
  def recursive_body(n, env, result)
    # Not a guess in inference mode: a shared variable that constraints narrow.
    candidates = result ? [result] : @constraints ? [TYPES.values.dup] : TYPES.values
    found = candidates.filter_map do |type|
      @self_function = Function.new(n.name, env, type, nil, nil)
      code, actual = sequence(n.body.body, env)
      equal_types(n, type, actual)
      [code, type]
    rescue Error
      raise if candidates.one?
    end
    fail_at(n, "ambiguous result type for recursive #{n.name}. Supply a signature") unless found.one?
    found.first
  end

  def self_calls(node, name, found = [])
    if node.is_a?(Prism::CallNode) && node.name == name &&
       (!node.receiver || (@module_name && node.receiver.is_a?(Prism::SelfNode)))
      found << node
    end
    node.compact_child_nodes.each { |child| self_calls(child, name, found) }
    found
  end

  # Not a search over measures: one integer argument must shrink by a positive
  # literal in every recursive call. Lean still checks the proof.
  def termination(n, env, calls)
    names = env.keys
    index = names.each_index.find do |i|
      env.values[i] == "Int" && calls.all? { |c| shrinks?(c.arguments&.arguments&.[](i), names[i]) }
    end
    fail_at(n, "cannot infer termination for #{n.name}: no integer argument shrinks by a literal in every recursive call") unless index
    "#{local(names[index])}.toNat"
  end

  def shrinks?(arg, name)
    return false unless arg.is_a?(Prism::CallNode) && arg.name == :- && arg.receiver.is_a?(Prism::LocalVariableReadNode)
    amount = arg.arguments&.arguments
    arg.receiver.name == name && amount&.size == 1 && amount.first.is_a?(Prism::IntegerNode) && amount.first.value.positive?
  end

  def sequence(nodes, env, allow_return: true)
    n, *rest = nodes
    if n.is_a?(Prism::WhileNode)
      fail_at(n, "expected a result after the loop") if rest.empty?
      call, names = loop_call(n, env)
      body, result = forgetting(names) { sequence(rest, env, allow_return: allow_return) }
      pattern = names.one? ? local(names.first) : "(#{names.map { |name| local(name) }.join(', ')})"
      return ["(match #{call} with | #{pattern} => #{body})", result]
    end
    if n.is_a?(Prism::LocalVariableWriteNode) || n.is_a?(Prism::LocalVariableOperatorWriteNode)
      value, type = write_value(n, env)
      return [value, type] if rest.empty?
      body, result = forgetting([n.name]) { sequence(rest, env.merge(n.name => type), allow_return: allow_return) }
      return ["(let #{local(n.name)} := #{value}; #{body})", result]
    end
    if n.is_a?(Prism::ReturnNode)
      args = n.arguments&.arguments || []
      fail_at(n, "expected one final return value") unless allow_return && rest.empty? && args.size == 1
      return expression(args.first, env)
    end
    unless rest.empty?
      if allow_return && conditional?(n) && !alternative(n) && n.statements&.body&.size == 1 &&
         n.statements.body.first.is_a?(Prism::ReturnNode)
        # The guard is `return x if c`: the statements run when c holds, the rest when it fails.
        holds = !n.is_a?(Prism::UnlessNode)
        yes = assuming(n.predicate, holds) { sequence(n.statements.body, env) }
        no = assuming(n.predicate, !holds) { sequence(rest, env) }
        return branch(n, yes, no, env)
      end
      fail_at(n, "only assignments and return guards may precede the result")
    end
    expression(n, env, tail: true)
  end

  def write_value(n, env)
    value, type = expression(n.value, env)
    return [value, type] unless n.is_a?(Prism::LocalVariableOperatorWriteNode)
    op = n.binary_operator
    fail_at(n, "expected +=, -= or *= on integers") unless env.key?(n.name) && %i[+ - *].include?(op)
    equal_types(n, env[n.name], "Int")
    equal_types(n, type, "Int")
    ["(#{local(n.name)} #{op} #{value})", type]
  end

  # A loop becomes a tail-recursive helper over every local in scope. It returns
  # the variables the body assigns. Not a mutable-state encoding: Lean sees only
  # a pure function, so proofs about the loop are ordinary recursion proofs.
  def loop_call(n, env)
    fail_at(n, "unsupported do-while loop") if n.begin_modifier?
    stmts = n.statements&.body || []
    fail_at(n, "expected a loop body") if stmts.empty?
    assigned = stmts.filter_map do |s|
      s.name if s.is_a?(Prism::LocalVariableWriteNode) || s.is_a?(Prism::LocalVariableOperatorWriteNode)
    end
    return forgetting(assigned) { loop_call_body(n, env, stmts) }
  end

  def loop_call_body(n, env, stmts)
    test = expect(n.predicate, env, "Bool")
    updates = {}
    # Not mutual recursion: the helper would need the host, which comes after it.
    fail_at(n, "unsupported recursive call inside a loop") unless self_calls(n, @current).empty?
    steps = stmts.map do |s|
      unless (s.is_a?(Prism::LocalVariableWriteNode) || s.is_a?(Prism::LocalVariableOperatorWriteNode)) && env.key?(s.name)
        fail_at(s, "expected an assignment to an existing local")
      end
      value, type = write_value(s, env)
      equal_types(s, env[s.name], type)
      (updates[s.name] ||= []) << s
      "let #{local(s.name)} := #{value};"
    end
    names = updates.keys
    args = env.keys.map { |k| local(k) }.join(" ")
    call = "(#{namespace}.«__LOOP__» #{args})"
    return [call, names] if @constraints

    # Not _loopN: that is a valid user method name, and `__` is rejected for users.
    helper = "#{@current}__loop#{@loops[@current] += 1}"
    measure = loop_measure(n, env, updates)
    state = names.map { |name| local(name) }.join(", ")
    state = "(#{state})" unless names.one?
    type = names.map { |name| env[name] }.join(" × ")
    again = "(#{namespace}.«#{helper}» #{args})"
    code = "(if #{test} then (#{steps.join(' ')} #{again}) else #{state})"
    @helpers[@current] << Function.new(helper, env, type, code, measure)
    [call.sub("__LOOP__", helper), names]
  end

  # One conjunct must compare a variable that moves by a literal toward a fixed
  # bound. Not a search: Lean still checks the proof.
  def loop_measure(n, env, updates)
    conjuncts(n.predicate).each do |c|
      next unless c.is_a?(Prism::CallNode) && %i[< <= > >=].include?(c.name) && c.arguments&.arguments&.size == 1
      var = c.receiver
      next unless var.is_a?(Prism::LocalVariableReadNode) && updates[var.name]&.one? && env[var.name] == "Int"
      step = updates[var.name].first
      next unless step.is_a?(Prism::LocalVariableOperatorWriteNode) && step.value.is_a?(Prism::IntegerNode) && step.value.value.positive?
      up = c.name.start_with?("<")
      next unless step.binary_operator == (up ? :+ : :-)
      bound = c.arguments.arguments.first
      next if reads?(bound, updates.keys)
      limit = expect(bound, env, "Int")
      gap = up ? "#{limit} - #{local(var.name)}" : "#{local(var.name)} - #{limit}"
      gap += " + 1" if c.name.end_with?("=")
      return "(#{gap}).toNat"
    end
    fail_at(n, "cannot infer termination for loop: no variable moves by a literal toward a fixed bound")
  end

  def conjuncts(node)
    case node
    when Prism::AndNode then conjuncts(node.left) + conjuncts(node.right)
    when Prism::ParenthesesNode
      body = node.body
      body.is_a?(Prism::StatementsNode) && body.body.one? ? conjuncts(body.body.first) : [node]
    else [node]
    end
  end

  def reads?(node, names)
    (node.is_a?(Prism::LocalVariableReadNode) && names.include?(node.name)) ||
      node.compact_child_nodes.any? { |child| reads?(child, names) }
  end

  def conditional?(n) = n.is_a?(Prism::IfNode) || n.is_a?(Prism::UnlessNode)
  def alternative(n) = n.is_a?(Prism::UnlessNode) ? n.else_clause : n.subsequent

  def branch(n, yes, no, env)
    test = expect(n.predicate, env, "Bool")
    yes, no = no, yes if n.is_a?(Prism::UnlessNode)
    equal_types(n, yes.last, no.last)
    ["(if #{test} then #{yes.first} else #{no.first})", yes.last]
  end

  def expect(n, env, type)
    code, actual = expression(n, env)
    equal_types(n, type, actual)
    code
  end

  def expression(n, env, tail: false)
    case n
    when Prism::ConstantReadNode
      @constants.fetch(n.name) { fail_at(n, "unknown constant #{n.name}") }
    when Prism::StringNode
      text = n.unescaped
      unless text.ascii_only? || (text.encoding == Encoding::UTF_8 && text.valid_encoding?)
        fail_at(n, "expected a valid UTF-8 string")
      end
      # Escape controls, quotes and backslashes using Lean's fixed-width escapes.
      literal = text.gsub(/[[:cntrl:]"\\]/) { |ch| format('\\u%04x', ch.ord) }
      [%("#{literal}"), "String"]
    when Prism::ArrayNode
      items = n.elements.map { |item| expect(item, env, "Int") }
      ["([#{items.join(', ')}] : List Int)", "List Int"]
    when Prism::IntegerNode then ["(#{n.value} : Int)", "Int"]
    when Prism::TrueNode then ["true", "Bool"]
    when Prism::FalseNode then ["false", "Bool"]
    when Prism::LocalVariableReadNode
      [local(n.name), env.fetch(n.name) { fail_at(n, "unbound #{n.name}") }]
    when Prism::ParenthesesNode
      fail_at(n, "expected one expression") unless n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1
      expression(n.body.body.first, env)
    when Prism::AndNode, Prism::OrNode
      op = n.is_a?(Prism::AndNode) ? "&&" : "||"
      left = expect(n.left, env, "Bool")
      right = assuming(n.left, n.is_a?(Prism::AndNode)) { expect(n.right, env, "Bool") }
      ["(#{left} #{op} #{right})", "Bool"]
    when Prism::IfNode, Prism::UnlessNode
      alt = alternative(n)
      fail_at(n, "both branches required") unless n.statements && alt && alt.statements
      holds = !n.is_a?(Prism::UnlessNode)
      other = assuming(n.predicate, !holds) do
        alt.is_a?(Prism::ElseNode) ? branch_body(alt.statements, env, tail) : expression(alt, env, tail: tail)
      end
      yes = assuming(n.predicate, holds) { branch_body(n.statements, env, tail) }
      branch(n, yes, other, env)
    when Prism::CaseNode then case_expression(n, env, tail)
    when Prism::CallNode then call(n, env)
    else fail_at(n, "unsupported #{n.type}")
    end
  end

  def case_expression(n, env, tail)
    subject, type = expression(n.predicate, env) if n.predicate
    fail_at(n, "case requires a nonempty else") unless n.else_clause&.statements
    code, result = branch_body(n.else_clause.statements, env, tail)
    # Fold from the last clause so the first matching when wins.
    n.conditions.reverse_each do |clause|
      fail_at(clause, "empty when branch") unless clause.statements
      body, actual = branch_body(clause.statements, env, tail)
      equal_types(clause, result, actual)
      tests = clause.conditions.map { |item| case_test(item, env, type) }
      code = "(if (#{tests.join(' || ')}) then #{body} else #{code})"
    end
    code = "(let caseValue := #{subject}; #{code})" if subject
    [code, result]
  end

  def case_test(item, env, type)
    return expect(item, env, "Bool") unless type
    return "(caseValue == #{expect(item, env, type)})" unless item.is_a?(Prism::RangeNode)

    equal_types(item, type, "Int")
    unless item.left && item.right
      fail_at(item, "expected a bounded integer range")
    end
    low = expect(item.left, env, "Int")
    high = expect(item.right, env, "Int")
    op = item.exclude_end? ? "<" : "<="
    "((decide (#{low} <= caseValue)) && (decide (caseValue #{op} #{high})))"
  end

  def branch_body(stmts, env, tail)
    # Branch-local bindings are safe only when no later statement can read them.
    return sequence(stmts.body, env, allow_return: false) if tail
    fail_at(stmts, "expected a single branch expression") unless stmts.body.size == 1
    expression(stmts.body.first, env)
  end

  # Lean function, required block result, call result.
  ARRAY_BLOCKS = {
    map: ["map", "Int", "List Int"],
    select: ["filter", "Bool", "List Int"],
    all?: ["all", "Bool", "Bool"],
    any?: ["any", "Bool", "Bool"]
  }.freeze

  def array_block(n, env)
    list = expect(n.receiver, env, "List Int")
    block = n.block
    params = block.parameters
    if params.is_a?(Prism::BlockParametersNode) && params.locals.empty?
      args = params.parameters
      param = args&.requireds&.first
    end
    unless param.is_a?(Prism::RequiredParameterNode) && args.compact_child_nodes == [param]
      fail_at(block, "expected one explicit block parameter")
    end
    unless block.body.is_a?(Prism::StatementsNode) && block.body.body.size == 1
      fail_at(block, "expected a single block expression")
    end
    op, expected, result = ARRAY_BLOCKS.fetch(n.name)
    # The parameter shadows a local, so a guard on that local says nothing about it.
    body = forgetting([param.name]) { expect(block.body.body.first, env.merge(param.name => "Int"), expected) }
    ["(#{list}.#{op} (fun (#{local(param.name)} : Int) => #{body}))", result]
  end

  def list_end(n, left)
    fail_at(n, "expected a list proved nonempty by a guard") unless proved_nonempty?(n.receiver)
    helper = n.name == :first ? "List.headD" : "List.getLastD"
    ["(#{helper} #{left} 0)", "Int"]
  end

  # Not getD alone: its default would hide Ruby's nil. The guard makes it unreachable.
  # Not negative indexes: Ruby counts them from the end, but toNat clamps them to 0.
  def list_index(n, left, index, env)
    list = n.receiver
    ok = if index.is_a?(Prism::IntegerNode)
           index.value.zero? && proved_nonempty?(list)
         else
           index.is_a?(Prism::LocalVariableReadNode) && list.is_a?(Prism::LocalVariableReadNode) &&
             @facts.include?([:nonnegative, index.name]) && @facts.include?([:below, index.name, list.name])
         end
    fail_at(n, "expected an index a guard has shown to be within the list") unless ok
    ["(List.getD #{left} (#{expect(index, env, 'Int')}).toNat 0)", "Int"]
  end

  def proved_nonempty?(list)
    # sort, uniq, and reverse keep a list nonempty.
    if list.is_a?(Prism::CallNode) && %i[sort uniq reverse].include?(list.name) && !list.arguments && !list.block
      return proved_nonempty?(list.receiver)
    end
    list.is_a?(Prism::LocalVariableReadNode) &&
      (@facts.include?([:nonempty, list.name]) ||
       @facts.any? { |kind, i, owner| kind == :below && owner == list.name && @facts.include?([:nonnegative, i]) })
  end

  def division(n, left, divisor, env)
    op = n.name == :div ? "/" : n.name.to_s
    if divisor.is_a?(Prism::LocalVariableReadNode) && @facts.include?([:nonzero, divisor.name]) && env[divisor.name] == "Int"
      # Not x / y alone: Lean's division is Euclidean. A negative divisor needs both signs flipped.
      y = local(divisor.name)
      flipped = "((-#{left}) #{op} (-#{y}))"
      flipped = "(-#{flipped})" if op == "%"
      return ["(if (#{y} > 0) then (#{left} #{op} #{y}) else #{flipped})", "Int"]
    end
    unless divisor.is_a?(Prism::IntegerNode) && !divisor.value.zero?
      fail_at(divisor, "expected a nonzero integer literal, or a variable a guard has shown to be nonzero")
    end
    # Ruby rounds down. Lean's Euclidean division agrees for a positive divisor.
    # Negate both operands for a negative divisor, then restore the remainder sign.
    negative = divisor.value.negative?
    numerator = negative ? "(-#{left})" : left
    result = "(#{numerator} #{op} (#{divisor.value.abs} : Int))"
    result = "(-#{result})" if negative && op == "%"
    [result, "Int"]
  end

  # A fact is something an enclosing guard proved about locals, so Ruby cannot
  # raise ZeroDivisionError or return nil. Not path-sensitive beyond this: any
  # assignment to a name forgets every fact that mentions it.
  def assuming(condition, truth)
    saved = @facts
    @facts = saved | facts_of(condition, truth)
    yield
  ensure
    @facts = saved
  end

  def forgetting(names)
    saved = @facts
    @facts = Set.new(saved.reject { |_, *locals| locals.intersect?(names) })
    yield
  ensure
    @facts = saved
  end

  NEGATED = { :> => :<=, :>= => :<, :< => :>=, :<= => :>, :== => :!=, :!= => :== }.freeze
  FLIPPED = { :> => :<, :>= => :<=, :< => :>, :<= => :>=, :== => :==, :!= => :!= }.freeze
  COMPARISONS = FLIPPED.keys.freeze

  def facts_of(c, truth)
    case c
    when Prism::ParenthesesNode
      body = c.body
      body.is_a?(Prism::StatementsNode) && body.body.one? ? facts_of(body.body.first, truth) : Set.new
    when Prism::AndNode then truth ? facts_of(c.left, true) | facts_of(c.right, true) : Set.new
    when Prism::OrNode then truth ? Set.new : facts_of(c.left, false) | facts_of(c.right, false)
    when Prism::CallNode then call_facts(c, truth)
    else Set.new
    end
  end

  def call_facts(c, truth)
    return facts_of(c.receiver, !truth) if c.name == :! && c.receiver
    args = c.arguments&.arguments || []
    if c.receiver.is_a?(Prism::LocalVariableReadNode) && args.empty? && !c.block
      return Set[[:nonempty, c.receiver.name]] if truth == (c.name == :any?) && %i[any? empty?].include?(c.name)
    end
    left, op, right = case c.name
                      when :zero? then [term(c.receiver), :==, [:lit, 0]] if args.empty?
                      when :positive? then [term(c.receiver), :>, [:lit, 0]] if args.empty?
                      when :negative? then [term(c.receiver), :<, [:lit, 0]] if args.empty?
                      when *COMPARISONS then [term(c.receiver), c.name, term(args.first)] if args.one?
                      end
    return Set.new unless left && right
    op = NEGATED.fetch(op) unless truth
    left, op, right = right, FLIPPED.fetch(op), left if left.first == :lit || (left.first == :size && right.first == :var)
    comparison_facts(left, op, right)
  end

  def term(node)
    case node
    when Prism::IntegerNode then [:lit, node.value]
    when Prism::LocalVariableReadNode then [:var, node.name]
    when Prism::CallNode
      [:size, node.receiver.name] if %i[size length].include?(node.name) && !node.arguments && !node.block &&
                                      node.receiver.is_a?(Prism::LocalVariableReadNode)
    end
  end

  def comparison_facts(left, op, right)
    kind, name = left
    facts = Set.new
    case right.first
    when :lit
      k = right.last
      case kind
      when :var
        facts << [:nonzero, name] if (op == :> && k >= 0) || (op == :>= && k >= 1) || (op == :< && k <= 0) ||
                                     (op == :<= && k <= -1) || (op == :== && k != 0) || (op == :!= && k == 0)
        facts << [:nonnegative, name] if (op == :> && k >= -1) || (op == :>= && k >= 0) || (op == :== && k >= 0)
      when :size
        facts << [:nonempty, name] if (op == :> && k >= 0) || (op == :>= && k >= 1) || (op == :== && k >= 1) ||
                                      (op == :!= && k == 0)
      end
    when :size
      facts << [:below, name, right.last] if kind == :var && op == :<
    end
    facts
  end

  def call(n, env)
    args = n.arguments&.arguments || []
    fail_at(n, "unsupported safe navigation") if n.safe_navigation?
    if n.block
      unless n.receiver && n.block.is_a?(Prism::BlockNode) && args.empty? && ARRAY_BLOCKS.key?(n.name)
        fail_at(n, "unsupported block call")
      end
      return array_block(n, env)
    end
    if !n.receiver || (@module_name && n.receiver.is_a?(Prism::SelfNode))
      f = n.name == @current ? @self_function : compile_method(n.name)
      fail_at(n, "unknown or recursive method: #{n.name}") unless f
      fail_at(n, "wrong arity: #{n.name}") unless args.size == f.env.size
      values = args.zip(f.env.values).map { |a, t| expect(a, env, t) }
      return ["(#{(["#{namespace}.«#{n.name}»"] + values).join(' ')})", f.type]
    end
    if n.receiver.is_a?(Prism::ArrayNode) && %i[min max].include?(n.name)
      items = n.receiver.elements
      fail_at(n, "expected [x, y].min or [x, y].max") unless items.size == 2 && args.empty?
      a, b = items.map { |item| expect(item, env, "Int") }
      return ["(#{n.name.capitalize}.#{n.name} #{a} #{b})", "Int"]
    end
    left, type = expression(n.receiver, env)
    return infer_operation(n, type, args, env) if @constraints
    if type == "String"
      case n.name
      when :size, :length
        return ["(Int.ofNat (String.length #{left}))", "Int"] if args.empty?
      when :empty?
        return ["(String.isEmpty #{left})", "Bool"] if args.empty?
      when :+
        return ["(#{left} ++ #{expect(args.first, env, type)})", type] if args.size == 1
      when :start_with?, :end_with?, :include?
        op = { start_with?: "startsWith", end_with?: "endsWith", include?: "contains" }.fetch(n.name)
        return ["(String.#{op} #{left} #{expect(args.first, env, type)})", "Bool"] if args.size == 1
      end
    end
    if type == "List Int"
      case n.name
      when :size, :length
        return ["(Int.ofNat (List.length #{left}))", "Int"] if args.empty?
      when :empty?
        return ["(List.isEmpty #{left})", "Bool"] if args.empty?
      when :sum
        return ["(List.sum #{left})", "Int"] if args.empty?
      when :reverse
        return ["(List.reverse #{left})", type] if args.empty?
      when :include?
        return ["(List.contains #{left} #{expect(args.first, env, 'Int')})", "Bool"] if args.size == 1
      when :any?
        return ["(!(List.isEmpty #{left}))", "Bool"] if args.empty?
      when :sort
        return ["(List.mergeSort #{left} (fun a b => decide (a <= b)))", type] if args.empty?
      when :uniq
        return ["(List.eraseDups #{left})", type] if args.empty?
      when :first, :last
        return list_end(n, left) if args.empty?
      when :[]
        return list_index(n, left, args.first, env) if args.size == 1
      when :+
        return ["(#{left} ++ #{expect(args.first, env, type)})", type] if args.size == 1
      end
    end
    if args.empty?
      if type == "Int"
        case n.name
        when :even? then return ["((#{left} % 2) == 0)", "Bool"]
        when :odd? then return ["((#{left} % 2) == 1)", "Bool"]
        when :abs then return ["(let value := #{left}; if value < 0 then -value else value)", "Int"]
        when :zero? then return ["(#{left} == 0)", "Bool"]
        when :positive? then return ["(decide (#{left} > 0))", "Bool"]
        when :negative? then return ["(decide (#{left} < 0))", "Bool"]
        end
      end
      return ["(!#{left})", "Bool"] if n.name == :! && type == "Bool"
      return ["(-#{left})", "Int"] if n.name == :-@ && type == "Int"
    elsif args.size == 1
      return division(n, left, args.first, env) if type == "Int" && %i[/ div %].include?(n.name)
      right = expect(args.first, env, type)
      op = n.name.to_s
      return ["(#{left} #{op} #{right})", "Bool"] if %w[== !=].include?(op)
      if type == "Int"
        return ["(#{left} #{op} #{right})", "Int"] if %w[+ - *].include?(op)
        return ["(decide (#{left} #{op} #{right}))", "Bool"] if %w[< <= > >=].include?(op)
      end
    end
    fail_at(n, "unsupported #{type} operation #{n.name}")
  end
end
