require_relative "calcite/ast"
require_relative "calcite/types"
require_relative "calcite/inference"
require_relative "calcite/comparison"
require_relative "calcite/signatures"
require_relative "calcite/appends"
require_relative "calcite/records"

class Calcite
  include Types
  include Inference
  include Signatures
  include Appends
  include Records

  class Error < StandardError; end
  # Not decreasing_tactic: it cannot read Bool guards such as `decide (n <= 0)`.
  DECREASING = "all_goals (first | omega | (simp at *; omega) | (simp_all; omega))".freeze
  Function = Data.define(:name, :env, :type, :body, :termination)

  def initialize(input)
    @functions = {}
    @helpers = Hash.new { |h, k| h[k] = [] }
    @loops = Hash.new(0)
    @facts = Set.new
    error = input.error
    raise Error, "#{error["l"]}:#{error["c"] + 1}: #{error["m"]}" if error
    @comments = input.comments.to_h { |line, text| [line, text] }
    @pending = {}
    @constants = {}
    @record_decls = {}
    @records = {}
    methods = method_nodes(input.tree.body)
    methods.each do |node|
      fail_at(node, "expected a method definition") unless node.is_a?(Ast::DefNode)
      if @module_name
        fail_at(node, "expected def self.method") unless node.receiver.is_a?(Ast::SelfNode)
      elsif node.receiver
        fail_at(node, "expected a top-level method")
      end
      unless node.name.match?(/\A[a-z][a-z0-9]*(?:_[a-z0-9]+)*\??\z/) && !@pending.key?(node.name)
        fail_at(node, "expected unique snake_case name")
      end
      @pending[node.name] = node
      rewrite_appends(node) if node.body.is_a?(Ast::StatementsNode)
    end
    @annotations = @pending.transform_values { |node| annotations(node) }
    read_rbs(input.rbs) if input.rbs
    check_records
    @signatures = {}
    solve_types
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
    imports = ordered.any? { |f, _| f.env.values.any? { |type| hash_type?(type) } || hash_type?(f.type) } ? "import Std.Data.HashMap\n\n" : ""
    "#{imports}namespace #{namespace}\n\n#{(@records.values.map { |r| record_structure(r) } + defs).join("\n\n")}\n\nend #{namespace}\n"
  end

  def exports
    @functions.keys.map { |name| "#{namespace}.#{name}" }
  end

  private

  def method_nodes(nodes)
    mod = nodes.first
    return nodes unless nodes.size == 1 && mod.is_a?(Ast::ModuleNode)
    unless mod.constant_path.is_a?(Ast::ConstantReadNode) && mod.body.is_a?(Ast::StatementsNode)
      fail_at(mod, "expected one named module with a method body")
    end

    @module_name = mod.name
    constants, methods = mod.body.body.partition { |n| n.is_a?(Ast::ConstantWriteNode) }
    # Not a record when Data is reassigned: Ruby would call something else.
    data_replaced = constants.any? { |node| node.name == :Data }
    constants.each do |node|
      fail_at(node, "duplicate constant") if @constants.key?(node.name) || @record_decls.key?(node.name.to_s)
      next read_record_decl(node) if !data_replaced && record_definition?(node.value)
      fail_at(node, "expected integer constant") unless node.value.is_a?(Ast::IntegerNode)
      @constants[node.name] = expression(node.value, {})
    end
    methods
  end

  def fail_at(node, message)
    raise Error, "#{node.line}:#{node.column + 1}: #{message}"
  end

  def local(name)
    raise Error, "unsupported identifier #{name}" unless name.match?(/\A[a-zA-Z_][a-zA-Z_0-9]*\z/)
    "v_#{name}"
  end

  def binders(f) = f.env.map { |k, t| "(#{local(k)} : #{lean_text(t)})" }.join(" ")

  def annotations(node)
    line = node.line - 1
    comment = @comments[line]
    return unless comment&.start_with?("#:")
    @comments.delete(line)
    match = /\A#:\s*\(([^()]*)\)\s*->\s*(Integer\??|bool|String|Array\[Integer\]|Array\[String\]|\[Integer, Integer\]|\[String, Integer\]|Array\[\[String, Integer\]\]|\[String, String\]|Array\[\[String, String\]\])\z/.match(comment)
    fail_at(node, "invalid signature") unless match
    args = match[1].strip
    # Not split(","): a pair type `[Integer, Integer]` contains a comma.
    types = args.empty? ? [] : split_types(args).map { |s| TYPES[s.strip] }
    fail_at(node, "unknown argument type") if types.include?(nil)
    [types, TYPES.fetch(match[2])]
  end

  # Not String#<<: Spinel's string mutation is untested here, so parts are sliced.
  def split_types(text)
    parts = []
    depth = 0
    start = 0
    text.size.times do |i|
      ch = text[i, 1]
      depth += 1 if ch == "["
      depth -= 1 if ch == "]"
      next unless ch == "," && depth.zero?
      parts << text[start, i - start]
      start = i + 1
    end
    parts << text[start, text.size - start]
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
    types ||= @signatures[name] || args.map { DOMAIN.dup }
    unless args.size == types.size && (!params || params.children == args) &&
           args.all? { |a| a.is_a?(Ast::RequiredParameterNode) }
      fail_at(n, "expected #{types.size} required positional parameters")
    end
    env = args.map(&:name).zip(types).to_h
    fail_at(n, "duplicate argument") if env.size != args.size
    fail_at(n, "empty or exceptional method") unless n.body.is_a?(Ast::StatementsNode)
    calls = self_calls(n.body, n.name)
    previous = [@current, @self_function, @facts, @result_want, @loop_held]
    @result_want = pair_parts(result) || pair_option?(result) || result == STRING_OPTION || record_option?(result) || result == STRINGS || pair_list?(result) ? result : nil
    @current = n.name
    # Not the caller's guards: the callee's locals are unrelated names.
    @facts = Set.new
    @loop_held = nil
    if calls.empty?
      code, actual = sequence(n.body.body, env)
      fail_at(n, "expected a typed result, not nil") if actual == NIL && !result
      if (actual == TABLE || hash_type?(actual)) && !hash_type?(result)
        fail_at(n, result ? "expected #{result}, got a Hash" : "a returned Hash needs its type, such as `Hash[Integer, Integer]`, in the RBS file")
      end
      fail_at(n, "a partition cannot be returned") if actual == PARTITION
      result ||= actual
      code = coerce(n, [code, actual], result)
    else
      code, result = recursive_body(n, env, result)
    end
    @current, @self_function, @facts, @result_want, @loop_held = previous
    measure = termination(n, env, calls) if !calls.empty? && !@constraints
    @functions[n.name] = Function.new(n.name, env, result, code, measure)
  end

  def helper_mark = [@helpers[@current].size, @loops[@current]]

  def reset_helpers(mark)
    @helpers[@current].slice!(mark.first..)
    @loops[@current] = mark.last
  end

  # A recursive call needs its result type before the body is known. Try each
  # type and keep the only one the body agrees with.
  def recursive_body(n, env, result)
    # Not a guess in inference mode: a shared variable that constraints narrow.
    candidates = if result
                   [result]
                 else
                   @constraints ? [DOMAIN.dup] : DOMAIN
                 end
    found = candidates.filter_map do |type|
      mark = helper_mark
      @self_function = Function.new(n.name, env, type, nil, nil)
      code, actual = sequence(n.body.body, env)
      [coerce(n, [code, actual], type), type]
    rescue Error
      raise if candidates.one?

      # Not the failed candidate's helpers: nothing calls them.
      reset_helpers(mark)
      nil
    end
    fail_at(n, "ambiguous result type for recursive #{n.name}. Supply a signature") unless found.one?
    found.first
  end

  def self_calls(node, name, found = [])
    if node.is_a?(Ast::CallNode) && node.name == name &&
       (!node.receiver || (@module_name && node.receiver.is_a?(Ast::SelfNode)))
      found << node
    end
    node.children.each { |child| self_calls(child, name, found) }
    found
  end

  # Not a search over measures: one integer argument must shrink by a positive
  # literal in every recursive call. Lean still checks the proof.
  def termination(n, env, calls)
    names = env.keys
    index = names.each_index.find do |i|
      env.values[i] == INT && calls.all? { |c| shrinks?(c.arguments&.arguments&.[](i), names[i]) }
    end
    fail_at(n, "cannot infer termination for #{n.name}: no integer argument shrinks by a literal in every recursive call") unless index
    "#{local(names[index])}.toNat"
  end

  def shrinks?(arg, name)
    return false unless arg.is_a?(Ast::CallNode) && arg.name == :- && arg.receiver.is_a?(Ast::LocalVariableReadNode)
    amount = arg.arguments&.arguments
    arg.receiver.name == name && amount&.size == 1 && amount.first.is_a?(Ast::IntegerNode) && amount.first.value.positive?
  end

  def sequence(nodes, env, allow_return: true, want: nil)
    n, *rest = nodes
    if n.is_a?(Ast::WhileNode)
      fail_at(n, "expected a result after the loop") if rest.empty?
      call, names = loop_call(n, env)
      body, result = forgetting(names) { sequence(rest, env, allow_return: allow_return, want: want) }
      pattern = names.one? ? local(names.first) : "(#{names.map { |name| local(name) }.join(", ")})"
      return ["(match #{call} with | #{pattern} => #{body})", result]
    end
    if counted_loop?(n)
      fail_at(n, "expected a result after the loop") if rest.empty?
      setup, loop, scope = counted_loop(n, env)
      call, names = loop_call(loop, scope)
      body, result = forgetting(names) { sequence(rest, env, allow_return: allow_return, want: want) }
      pattern = names.one? ? local(names.first) : "(#{names.map { |name| local(name) }.join(", ")})"
      return ["(#{setup} (match #{call} with | #{pattern} => #{body}))", result]
    end
    return pair_assignment(n, rest, env, allow_return, want) if n.is_a?(Ast::MultiWriteNode)
    if n.is_a?(Ast::LocalVariableWriteNode) || n.is_a?(Ast::LocalVariableOperatorWriteNode)
      value, type = write_value(n, env)
      return [value, type] if rest.empty?
      body, result = forgetting([n.name]) { sequence(rest, env.merge(n.name => type), allow_return: allow_return, want: want) }
      return ["(let #{local(n.name)} := #{value}; #{body})", result]
    end
    if n.is_a?(Ast::ReturnNode)
      args = n.arguments&.arguments || []
      fail_at(n, "expected one final return value") unless allow_return && rest.empty? && args.size == 1
      return expression(args.first, env, tail: true, want: want)
    end
    unless rest.empty?
      if allow_return && conditional?(n) && !alternative(n) && n.statements&.body&.size == 1 &&
         n.statements.body.first.is_a?(Ast::ReturnNode)
        # The guard is `return x if c`: the statements run when c holds, the rest when it fails.
        holds = !n.is_a?(Ast::UnlessNode)
        yes = assuming(n.predicate, holds) { sequence(n.statements.body, env, want: want) }
        no = assuming(n.predicate, !holds) { sequence(rest, env, want: want) }
        return branch(n, yes, no, env)
      end
      fail_at(n, "only assignments and return guards may precede the result")
    end
    expression(n, env, tail: true, want: want)
  end

  # Not two index reads: `q, r = f(n - 1)` would call f twice, so the pair is bound once.
  def pair_assignment(n, rest, env, allow_return, want = nil)
    targets = n.lefts
    unless n.rest.nil? && n.rights.empty? && targets.size == 2 && targets.all?(Ast::LocalVariableTargetNode) &&
           targets.map(&:name).uniq.size == 2
      fail_at(n, "expected `q, r = pair` with two distinct locals")
    end
    fail_at(n, "expected a result after the assignment") if rest.empty?
    value, type = expression(n.value, env)
    # Not pair_parts alone: a partition is a pair of lists that no signature can name.
    parts = type == PARTITION ? [INTS, INTS] : pair_parts(type)
    fail_at(n, "expected a pair value") unless parts
    names = targets.map(&:name)
    body, result = forgetting(names) do
      sequence(rest, env.merge(names.first => parts.first, names.last => parts.last), allow_return: allow_return, want: want)
    end
    ["(match #{value} with | (#{names.map { |name| local(name) }.join(", ")}) => #{body})", result]
  end

  # Not a computed index: a pair has exactly the elements 0 and 1.
  def pair_element(n, left, args, pair)
    index = args.first
    ok = args.size == 1 && index.is_a?(Ast::IntegerNode) && [0, 1].include?(index.value)
    fail_at(n, "expected the index 0 or 1 on a pair") unless ok
    ["(#{left}).#{index.value + 1}", pair_parts(pair)[index.value]]
  end

  # Not left twice: a recursive receiver would be called once per part, so it is bound first.
  def divmod_pair(n, left, divisor, env)
    parts = %i[div %].map do |op|
      part = Ast.build("CallNode", n.line, n.column, n.fields.merge("name" => op))
      division(part, "dividend", divisor, env).first
    end
    ["(let dividend := #{left}; (#{parts.join(", ")}))", PAIR]
  end

  def write_value(n, env)
    return expression(plus_call(n), env) if n.is_a?(Ast::LocalVariableOperatorWriteNode) && n.binary_operator == :+ &&
                                            (n.value.is_a?(Ast::ArrayNode) || settled(env[n.name]) == STRINGS)

    value, type = expression(n.value, env)
    fail_at(n, "expected a typed value, not nil") if type == NIL
    fail_at(n, "expected `a, b = xs.partition { ... }`") if type == PARTITION
    if n.fields["appended"]
      constrain(n, [type], [[STRINGS], [INTS]]) if @constraints && type.is_a?(Array)
      # Not only a settled type: an empty array stays open until a later use picks its element.
      known = resolved(type)
      fail_at(n, "expected << on an integer or string array") unless [STRINGS, INTS].include?(known) || (known.is_a?(Array) && known.all? { |t| [STRINGS, INTS].include?(t) })
    end
    return [value, type] unless n.is_a?(Ast::LocalVariableOperatorWriteNode)
    op = n.binary_operator
    fail_at(n, "expected +=, -= or *= on integers") unless env.key?(n.name) && %i[+ - *].include?(op)
    current, current_type = read_local(n, env)
    equal_types(n, current_type, INT)
    equal_types(n, type, INT)
    ["(#{current} #{op} #{value})", type]
  end

  # Not a second rule: `names += x` is `names = names + x`, so it takes the same typing and guards.
  def plus_call(n)
    read = Ast.build("LocalVariableReadNode", n.line, n.column, { "name" => n.name })
    Ast.build("CallNode", n.line, n.column, { "name" => :+, "receiver" => read,
                                              "arguments" => Ast.build("ArgumentsNode", n.line, n.column, { "arguments" => [n.value] }) })
  end

  # A loop becomes a tail-recursive helper over every local in scope. It returns
  # the variables the body assigns. Not a mutable-state encoding: Lean sees only
  # a pure function, so proofs about the loop are ordinary recursion proofs.
  def loop_call(n, env)
    fail_at(n, "unsupported do-while loop") if n.begin_modifier?
    stmts = n.statements&.body || []
    fail_at(n, "expected a loop body") if stmts.empty?
    assigned = stmts.filter_map do |s|
      s.name if s.is_a?(Ast::LocalVariableWriteNode) || s.is_a?(Ast::LocalVariableOperatorWriteNode)
    end
    forgetting(assigned) { loop_call_body(n, env, stmts) }
  end

  LOOP_FACTS = %i[nonnegative below nonempty].freeze

  def loop_call_body(n, env, stmts)
    test = expect(n.predicate, env, BOOL)
    updates = {}
    # Not mutual recursion: the helper would need the host, which comes after it.
    fail_at(n, "unsupported recursive call inside a loop") unless self_calls(n, @current).empty?
    # Not every fact: only bounds checks. `nonzero`, `same_size` and counts would let guarded loops compile more than index reads.
    live = Set.new(facts_of(n.predicate, true).select { |kind, *| LOOP_FACTS.include?(kind) })
    base = @facts
    base_held = @loop_held
    # Not a rebuild per statement: a fact is removed once, when a local it names is assigned.
    by_local = Hash.new { |h, k| h[k] = [] }
    live.each { |fact| fact.drop(1).each { |local| by_local[local] << fact } }
    current = base | live
    held = (base_held || Set.new) | (live - base)
    steps = stmts.map do |s|
      unless (s.is_a?(Ast::LocalVariableWriteNode) || s.is_a?(Ast::LocalVariableOperatorWriteNode)) && env.key?(s.name)
        fail_at(s, "expected an assignment to an existing local")
      end
      # Not the whole body: the test held at the start, so a statement may rely on it until one of its locals is assigned.
      @facts = current
      @loop_held = held
      begin
        value, type = write_value(s, env)
      ensure
        @facts = base
        @loop_held = base_held
      end
      # Not a base filter: forgetting(assigned) already removed every base fact about an assigned local.
      dead = by_local.delete(s.name).to_a
      current.subtract(dead)
      held.subtract(dead)
      value = coerce(s, [value, type], env[s.name])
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
    # Not a bare pair: `×` is right-associative, so a pair inside the state needs parentheses.
    type = names.map { |name| pair_parts(env[name]) && !names.one? ? "(#{env[name]})" : lean_text(env[name]) }.join(" × ")
    again = "(#{namespace}.«#{helper}» #{args})"
    code = "(if #{test} then (#{steps.join(" ")} #{again}) else #{state})"
    @helpers[@current] << Function.new(helper, env, type, code, measure)
    [call.sub("__LOOP__", helper), names]
  end

  COUNTED = { times: [:<, :+, 0], upto: [:<=, :+, 1], downto: [:>=, :-, 1] }.freeze

  def counted_loop?(n) = n.is_a?(Ast::CallNode) && COUNTED.key?(n.name) && n.block.is_a?(Ast::BlockNode)

  # Not a new loop form: `n.times { |i| ... }` becomes a while loop over hidden
  # locals, so the termination proof and helper reuse the while path.
  # Not the block parameter as a local: it is block-scoped, so it is renamed.
  def counted_loop(n, env)
    _, step, argc = COUNTED.fetch(n.name)
    args = n.arguments&.arguments || []
    fail_at(n, "expected #{argc} argument#{"s" unless argc == 1}") unless n.receiver && args.size == argc
    fail_at(n, "unsupported identifier __index") if env.key?(:__index) || env.key?(:__limit)
    param = counted_param(n.block)
    stmts = n.block.body&.body
    fail_at(n.block, "expected a loop body") unless stmts && !stmts.empty?
    # Not a fresh name: an inner `__index` would hide the hidden counter.
    fail_at(n.block, "unsupported identifier __index") if stmts.any? { |s| rebinds?(s, :__index) || rebinds?(s, :__limit) }
    fail_at(n.block, "expected an unshadowed block parameter") if param && counted_conflict?(stmts, param)
    first = expect(n.receiver, env, INT)
    limit = n.name == :times ? first : expect(args.first, env, INT)
    start = n.name == :times ? "(0 : Int)" : first
    cmp = COUNTED.fetch(n.name).first
    body = param ? rename_reads(stmts, param, :__index) : stmts
    read = ->(name) { Ast.build("LocalVariableReadNode", n.line, n.column, { "name" => name }) }
    test = Ast.build("CallNode", n.line, n.column,
                     { "name" => cmp, "receiver" => read.call(:__index),
                       "arguments" => Ast.build("ArgumentsNode", n.line, n.column, { "arguments" => [read.call(:__limit)] }) })
    one = Ast.build("IntegerNode", n.line, n.column, { "value" => 1 })
    bump = Ast.build("LocalVariableOperatorWriteNode", n.line, n.column,
                     { "name" => :__index, "binary_operator" => step, "value" => one })
    block = Ast.build("StatementsNode", n.line, n.column, { "body" => body + [bump] })
    loop = Ast.build("WhileNode", n.line, n.column, { "predicate" => test, "statements" => block })
    setup = "let #{local(:__index)} := #{start}; let #{local(:__limit)} := #{limit};"
    [setup, loop, env.merge(__index: INT, __limit: INT)]
  end

  def counted_param(block)
    params = block.parameters
    return unless params
    fail_at(block, "expected one explicit block parameter") unless params.is_a?(Ast::BlockParametersNode) && params.locals.empty?
    only = params.parameters&.requireds
    fail_at(block, "expected one explicit block parameter") unless only&.size == 1 && params.parameters.children == only
    fail_at(block, "expected one explicit block parameter") unless only.first.is_a?(Ast::RequiredParameterNode)
    only.first.name
  end

  # Not a rename through a block that rebinds the name, or past an assignment to it: both would change which variable the body means.
  def counted_conflict?(stmts, name)
    stmts.any? { |s| rebinds?(s, name) }
  end

  def rebinds?(node, name)
    return true if node.is_a?(Ast::RequiredParameterNode) && node.name == name
    return true if (node.is_a?(Ast::LocalVariableWriteNode) || node.is_a?(Ast::LocalVariableOperatorWriteNode)) && node.name == name
    node.children.any? { |child| rebinds?(child, name) }
  end

  def rename_reads(node, from, to)
    return node.map { |item| rename_reads(item, from, to) } if node.is_a?(Array)
    return node unless node.is_a?(Ast::Node)
    fields = {}
    node.fields.each { |key, value| fields[key] = rename_reads(value, from, to) }
    fields["name"] = to if node.is_a?(Ast::LocalVariableReadNode) && node.name == from
    node.class.new(node.type, node.line, node.column, fields)
  end

  # One conjunct must compare a variable that moves by a literal toward a fixed
  # bound. Not a search: Lean still checks the proof.
  def loop_measure(n, env, updates)
    conjuncts(n.predicate).each do |c|
      next unless c.is_a?(Ast::CallNode) && %i[< <= > >=].include?(c.name) && c.arguments&.arguments&.size == 1
      var = c.receiver
      next unless var.is_a?(Ast::LocalVariableReadNode) && updates[var.name]&.one? && env[var.name] == INT
      step = updates[var.name].first
      next unless step.is_a?(Ast::LocalVariableOperatorWriteNode) && step.value.is_a?(Ast::IntegerNode) && step.value.value.positive?
      up = c.name.start_with?("<")
      next unless step.binary_operator == (up ? :+ : :-)
      bound = c.arguments.arguments.first
      next if reads?(bound, updates.keys)
      limit = expect(bound, env, INT)
      gap = up ? "#{limit} - #{local(var.name)}" : "#{local(var.name)} - #{limit}"
      gap += " + 1" if c.name.end_with?("=")
      return "(#{gap}).toNat"
    end
    fail_at(n, "cannot infer termination for loop: no variable moves by a literal toward a fixed bound")
  end

  def conjuncts(node)
    case node
    when Ast::AndNode then conjuncts(node.left) + conjuncts(node.right)
    when Ast::ParenthesesNode
      body = node.body
      body.is_a?(Ast::StatementsNode) && body.body.one? ? conjuncts(body.body.first) : [node]
    else [node]
    end
  end

  def reads?(node, names)
    (node.is_a?(Ast::LocalVariableReadNode) && names.include?(node.name)) ||
      node.children.any? { |child| reads?(child, names) }
  end

  def conditional?(n) = n.is_a?(Ast::IfNode) || n.is_a?(Ast::UnlessNode)
  def alternative(n) = n.is_a?(Ast::UnlessNode) ? n.else_clause : n.subsequent

  def branch(n, yes, no, env)
    test = expect(n.predicate, env, BOOL)
    yes, no = no, yes if n.is_a?(Ast::UnlessNode)
    yes_code, no_code, type = join(n, yes, no)
    ["(if #{test} then #{yes_code} else #{no_code})", type]
  end

  # Not a general union: an integer or a string meets nil, as Option Int or Option String.
  def join(n, a, b)
    types = [a.last, b.last]
    if types.any? { |t| NULLABLE.include?(t) || pair_option?(t) || t == STRING_OPTION || record_option?(t) }
      return [a.first, b.first, NIL] if a.last == NIL && b.last == NIL
      pair = types.find { |t| pair_parts(t) } || types.map { |t| pair_of_option(t) }.compact.first
      want = pair ? option_of(pair) : option_for(types)
      return [coerce(n, a, want), coerce(n, b, want), want]
    end
    # Not a table: beside a Hash value, a literal must become the same Std.HashMap.
    hashed = types.find { |t| hash_type?(t) }
    return [coerce(n, a, hashed), coerce(n, b, hashed), hashed] if hashed && types.include?(TABLE)
    equal_types(n, a.last, b.last)
    [a.first, b.first, a.last]
  end

  # Not OPTION for a string: nil beside a String is Option String, and any other mix fails in coerce.
  # Not a guess for an open type: only a String? result says an unresolved helper result beside nil is a string.
  def option_for(types)
    record = types.map { |t| @records.key?(t) ? t : record_option_of(t) }.compact.first
    return "Option #{record}" if record
    return STRING_OPTION if types.include?(STRING) || types.include?(STRING_OPTION)
    types.any?(Array) && @result_want == STRING_OPTION ? STRING_OPTION : OPTION
  end

  def coerce(n, pair, want)
    code, type = pair
    return code if type.is_a?(String) && type == want
    if pair_option?(want)
      return "(none : #{want})" if type == NIL
      return "(some #{code})" if type == pair_of_option(want)
    end
    if record_option?(want)
      return "(none : #{want})" if type == NIL
      return "(some #{code})" if type == record_option_of(want)
    end
    if want == STRING_OPTION
      return "(none : Option String)" if type == NIL
      if type == STRING || type.is_a?(Array)
        constrain(n, [type], [[STRING]]) if @constraints && type.is_a?(Array)
        return "(some #{code})"
      end
    end
    if want == OPTION
      return "(none : Option Int)" if type == NIL
      if type == INT || type.is_a?(Array)
        constrain(n, [type], [[INT]]) if @constraints && type.is_a?(Array)
        return "(some #{code})"
      end
    end
    # Not a plain list: the Hash must be a Std.HashMap, and the literal's keys are already distinct.
    return "(Std.HashMap.ofList #{code})" if type == TABLE && want == HASH
    equal_types(n, want, type)
    code
  end

  # Not a guess: a two-element array literal is a pair only where a signature wants one.
  # Not tail: a pair argument must not let a branch assign locals the caller then sees.
  def expect(n, env, type) = coerce(n, expression(n, env, want: type), type)

  def named_pair_type?(type) = type.is_a?(String) && type != PAIR && type != PAIRS && !(pair_parts(type) || pair_of_list(type)).nil?

  def pair_literal(n, env, pair = PAIR)
    fail_at(n, "expected two #{pair == PAIR ? "integers" : "components"} for a pair") unless n.elements.size == 2
    "(#{n.elements.zip(pair_parts(pair)).map { |item, part| expect(item, env, part) }.join(", ")})"
  end

  def expression(n, env, tail: false, want: nil)
    case n
    when Ast::ConstantReadNode
      @constants.fetch(n.name) { fail_at(n, "unknown constant #{n.name}") }
    when Ast::StringNode
      text = n.unescaped
      fail_at(n, "expected a valid UTF-8 string") unless n.valid_text?
      # Escape controls, quotes and backslashes using Lean's fixed-width escapes.
      literal = text.gsub(/[[:cntrl:]"\\]/) { |ch| format('\\u%04x', ch.ord) }
      [%("#{literal}"), STRING]
    when Ast::InterpolatedStringNode then interpolation(n, env)
    when Ast::HashNode then [hash_table(n, env), TABLE]
    when Ast::ArrayNode
      hint = want || (tail && @result_want)
      hinted = pair_parts(hint) ? hint : pair_of_option(hint)
      return [pair_literal(n, env, hinted), hinted] if hinted
      return [empty_list(hint), hint] if n.elements.empty? && pair_list?(hint)
      return empty_list_var(n) if n.elements.empty? && (@constraints || @empty_types.key?(empty_key(n)))
      if hint == STRINGS || n.elements.any?(Ast::StringNode)
        items = n.elements.map { |item| expect(item, env, STRING) }
        return [list_literal(items, STRINGS), STRINGS]
      end
      # Not the first element alone: any String element makes the array strings, so each is typed once, then coerced.
      parts = []
      kind = nil
      coerced = lambda do |eager = false|
        kind = parts.any? { |_, _, type| type == STRING } ? STRINGS : INTS
        deferred = false
        parts.map do |item, code, type|
          unless type.is_a?(Array) || [INT, STRING].include?(type)
            # Not always immediate while inferring: an earlier clash is a constraint, and constraints report in order.
            fail_at(item, "expected #{ELEMENTS.fetch(kind)}, got #{type}") if eager || !@constraints || !deferred
            constrain(item, [type], [[INT], [STRING]])
            # Not left for later: this constraint cannot hold, so report the first failing one now, before a later method's error.
            propagate
          end
          deferred ||= type.is_a?(Array) || type != ELEMENTS.fetch(kind)
          coerce(item, [code, type], ELEMENTS.fetch(kind))
        end
      end
      begin
        n.elements.each do |item|
          code, type = expression(item, env)
          parts << [item, code, resolved(type)]
        end
      rescue Error
        # Not the later error: an element already typed wrongly comes first, in source order.
        coerced.call(true)
        raise
      end
      concrete = parts.reject { |_, _, type| type.is_a?(Array) }
      if @constraints && concrete.none? { |_, _, type| type == STRING } && concrete.all? { |_, _, type| type == INT } && concrete.size < parts.size
        return list_of_open("literal:#{empty_key(n)}", parts.map { |item, _, type| [item, type] })
      end

      items = coerced.call
      [list_literal(items, kind), kind]
    when Ast::IntegerNode then ["(#{n.value} : Int)", INT]
    when Ast::NilNode then ["(none : Option Int)", NIL]
    when Ast::TrueNode then ["true", BOOL]
    when Ast::FalseNode then ["false", BOOL]
    when Ast::LocalVariableReadNode
      read_local(n, env)
    when Ast::ParenthesesNode
      fail_at(n, "expected one expression") unless n.body.is_a?(Ast::StatementsNode) && n.body.body.size == 1
      expression(n.body.body.first, env, tail: tail, want: want)
    when Ast::AndNode, Ast::OrNode
      op = n.is_a?(Ast::AndNode) ? "&&" : "||"
      left = expect(n.left, env, BOOL)
      right = assuming(n.left, n.is_a?(Ast::AndNode)) { expect(n.right, env, BOOL) }
      ["(#{left} #{op} #{right})", BOOL]
    when Ast::IfNode, Ast::UnlessNode
      alt = alternative(n)
      fail_at(n, "both branches required") unless n.statements && alt&.statements
      holds = !n.is_a?(Ast::UnlessNode)
      both = lambda do |hint|
        # Not else first: errors must come in source order.
        yes = assuming(n.predicate, holds) { branch_body(n.statements, env, tail, hint) }
        no = assuming(n.predicate, !holds) do
          alt.is_a?(Ast::ElseNode) ? branch_body(alt.statements, env, tail, hint) : expression(alt, env, tail: tail, want: hint)
        end
        [yes, no]
      end
      yes, other = both.call(want)
      branch(n, yes, other, env)
    when Ast::CaseNode then case_expression(n, env, tail, want)
    when Ast::CallNode then call(n, env)
    else fail_at(n, "unsupported #{n.type}")
    end
  end

  def case_expression(n, env, tail, want)
    subject, type = expression(n.predicate, env) if n.predicate
    fail_at(n, "case requires a nonempty else") unless n.else_clause&.statements
    code, result = branch_body(n.else_clause.statements, env, tail, want)
    # Fold from the last clause so the first matching when wins.
    n.conditions.reverse_each do |clause|
      fail_at(clause, "empty when branch") unless clause.statements
      body = branch_body(clause.statements, env, tail, want)
      tests = clause.conditions.map { |item| case_test(item, env, type) }
      body, rest, result = join(clause, body, [code, result])
      code = "(if (#{tests.join(" || ")}) then #{body} else #{rest})"
    end
    code = "(let caseValue := #{subject}; #{code})" if subject
    [code, result]
  end

  def case_test(item, env, type)
    return expect(item, env, BOOL) unless type
    # Not ==: Ruby ignores Hash order, lists do not.
    fail_at(item, "unsupported Hash operation ==") if type == TABLE || hash_type?(type)
    # Not ==: a record has no equality yet.
    fail_at(item, "unsupported record operation ==") if @records.key?(type)
    return "(caseValue == #{expect(item, env, type)})" unless item.is_a?(Ast::RangeNode)

    equal_types(item, type, INT)
    unless item.left && item.right
      fail_at(item, "expected a bounded integer range")
    end
    low = expect(item.left, env, INT)
    high = expect(item.right, env, INT)
    op = item.exclude_end? ? "<" : "<="
    "((decide (#{low} <= caseValue)) && (decide (caseValue #{op} #{high})))"
  end

  def branch_body(stmts, env, tail, want)
    # Branch-local bindings are safe only when no later statement can read them.
    return sequence(stmts.body, env, allow_return: false, want: want) if tail
    fail_at(stmts, "expected a single branch expression") unless stmts.body.size == 1
    expression(stmts.body.first, env, want: want)
  end

  # Lean function, required block result, call result.
  # Not List.idxOf alone: it returns the length for a missing item, but Ruby gives nil.
  def list_index_of(left, item)
    ["(let list := #{left}; let item := #{item}; if List.contains list item then some (Int.ofNat (List.idxOf item list)) else (none : Option Int))", OPTION]
  end

  ARRAY_BLOCKS = {
    sum: ["map", INT, INT],
    map: ["map", INT, INTS],
    select: ["filter", BOOL, INTS],
    filter: ["filter", BOOL, INTS],
    find_all: ["filter", BOOL, INTS],
    collect: ["map", INT, INTS],
    reject: ["filter", BOOL, INTS],
    take_while: ["takeWhile", BOOL, INTS],
    drop_while: ["dropWhile", BOOL, INTS],
    all?: ["all", BOOL, BOOL],
    any?: ["any", BOOL, BOOL],
    none?: ["any", BOOL, BOOL],
    count: ["filter", BOOL, INT],
    find: ["find?", BOOL, OPTION],
    detect: ["find?", BOOL, OPTION],
    find_index: ["findIdx?", BOOL, OPTION],
    index: ["findIdx?", BOOL, OPTION],
    min_by: ["min_by", INT, OPTION],
    max_by: ["max_by", INT, OPTION],
    partition: ["filter", BOOL, PARTITION],
    # Not pairs: a literal `[a, b]` here is two integers to splice in, unlike `map`.
    flat_map: ["flatMap", INTS, INTS],
    collect_concat: ["flatMap", INTS, INTS]
  }.freeze

  FOLDS = %i[inject reduce].freeze

  PAIR_BLOCKS = %i[sum map collect count all? any? none? select filter find_all reject min_by max_by find detect].freeze
  PAIR_FINDERS = %i[min_by max_by find detect].freeze

  def cons_call?(node) = node.is_a?(Ast::CallNode) && node.name == :each_cons && own_receiver?(node) && !node.block

  # Not Array: a method of this module may share a built-in's name.
  def own_receiver?(node) = node.receiver && !(@module_name && node.receiver.is_a?(Ast::SelfNode))

  # Not a value: Ruby's each_cons is an Enumerator, so it only feeds a block call or `to_a`.
  # Not each_cons(n): only adjacent pairs, which `List.zip` truncates to the shorter tail.
  def consecutive_pairs(node, env)
    args = node.arguments&.arguments || []
    fail_at(node, "expected each_cons(2)") unless args.size == 1 && args.first.is_a?(Ast::IntegerNode) && args.first.value == 2
    fail_at(node, "unsupported safe navigation") if node.safe_navigation?
    ["(let list := #{expect(node.receiver, env, INTS)}; List.zip list (List.tail list))", PAIRS]
  end

  def zip_call?(node) = node.is_a?(Ast::CallNode) && node.name == :zip && own_receiver?(node) && !node.block

  def pair_source?(node) = cons_call?(node) || zip_call?(node)

  def pair_source(node, env) = cons_call?(node) ? consecutive_pairs(node, env) : zipped_pairs(node, env)

  # Not Ruby's padding: a shorter argument gives nil pairs, so equal sizes must be proved by a guard.
  # Not a value: the result is an Enumerator-like chain, so it only feeds a block call or `to_a`.
  def zipped_pairs(node, env)
    pair = zip_pair(node, env)
    return [named_zip_list(node, env, pair), list_of(pair)] if pair

    args = node.arguments&.arguments || []
    fail_at(node, "unsupported safe navigation") if node.safe_navigation?
    left = node.receiver
    right = args.first
    unless args.one? && [left, right].all?(Ast::LocalVariableReadNode) && @facts.include?([:same_size, *[left.name, right.name].sort])
      fail_at(node, "zip needs two array locals guarded by xs.size == ys.size")
    end
    ["(List.zip #{expect(left, env, INTS)} #{expect(right, env, INTS)})", PAIRS]
  end

  # Not a guess at strings: the right local makes two strings only when it is already known to be strings.
  # A variable still open between types takes the integer reading, as the weights of a string array.
  def zip_pair(node, env)
    return nil unless zip_call?(node)

    args = node.arguments&.arguments || []
    left = node.receiver
    return nil unless left.is_a?(Ast::LocalVariableReadNode) && args.one? && args.first.is_a?(Ast::LocalVariableReadNode)
    return nil unless settled(env[left.name]) == STRINGS

    right = env[args.first.name]
    return STRING_PAIR if settled(right) == STRINGS

    constrain(node, [right], [[INTS]]) if @constraints && right.is_a?(Array) && right.size > 1 && right.include?(INTS)
    resolved(right) == INTS ? STRING_INT_PAIR : nil
  end

  # Not Ruby's padding: sizes must be proved equal, as for integer zip.
  def named_zip_list(zip, env, pair)
    left = zip.receiver
    right = zip.arguments.arguments.first
    fail_at(zip, "unsupported safe navigation") if zip.safe_navigation?
    fail_at(zip, "zip needs two array locals guarded by xs.size == ys.size") unless @facts.include?([:same_size, *[left.name, right.name].sort])
    "(List.zip #{expect(left, env, STRINGS)} #{expect(right, env, list_of(pair_parts(pair).last))})"
  end

  # Not a Range value: Ruby's Range is not an Array, so a range only feeds a block call, `to_a` or `sum`.
  def range_node(node)
    node = node.body.body.first while node.is_a?(Ast::ParenthesesNode) && node.body.is_a?(Ast::StatementsNode) && node.body.body.one?
    node
  end

  def range_call?(node)
    node = range_node(node)
    return true if node.is_a?(Ast::RangeNode)
    return false unless node.is_a?(Ast::CallNode) && own_receiver?(node) && !node.block && !node.safe_navigation?

    count = node.arguments&.arguments&.size.to_i
    (node.name == :times && count.zero?) || (node.name == :upto && count == 1)
  end

  # Not a length check: a descending range is empty in Ruby and `toNat` clamps to 0, so no guard is needed.
  # Not lazy: Ruby's Range is, so a huge range is instant there but linear in time and memory here.
  def range_list(node, env)
    node = range_node(node)
    if node.is_a?(Ast::RangeNode)
      fail_at(node, "expected a bounded integer range") unless node.left && node.right
      low = expect(node.left, env, INT)
      high = expect(node.right, env, INT)
      inclusive = !node.exclude_end?
    else
      args = node.arguments&.arguments || []
      low, high = node.name == :times ? ["(0 : Int)", expect(node.receiver, env, INT)] : [expect(node.receiver, env, INT), expect(args.first, env, INT)]
      inclusive = node.name == :upto
    end
    count = inclusive ? "(high - low + 1)" : "(high - low)"
    "(let low := #{low}; let high := #{high}; List.map (fun k => low + Int.ofNat k) (List.range #{count}.toNat))"
  end

  def array_block(n, env)
    list, list_type = if pair_source?(n.receiver)
                        pair_source(n.receiver, env)
                      elsif range_call?(n.receiver)
                        # Not index: Ruby's Range and Enumerator have find_index only.
                        fail_at(n, "index is not a Range method, use find_index") if n.name == :index
                        [range_list(n.receiver, env), INTS]
                      else
                        expression(n.receiver, env)
                      end
    list_type = settled(list_type)
    return string_block(n, list, env) if list_type == STRINGS
    return record_block(n, list, list_type, env) if record_list?(list_type)

    pairs = pair_list?(list_type)
    list = coerce(n.receiver, [list, list_type], INTS) unless pairs
    fail_at(n, "expected sum, map, select, reject, count, all?, any?, none?, find, detect, min_by or max_by on an array of pairs") if pairs && !PAIR_BLOCKS.include?(n.name)
    block = n.block
    params = block.parameters
    if params.is_a?(Ast::BlockParametersNode) && params.locals.empty?
      args = params.parameters
      names = args&.requireds
    end
    unless names&.size&.between?(1, pairs ? 2 : 1) && names.all?(Ast::RequiredParameterNode) &&
           args.children == names && names.map(&:name).uniq.size == names.size
      fail_at(block, pairs ? "expected one or two explicit distinct block parameters" : "expected explicit distinct block parameters")
    end
    param = names.first
    unless block.body.is_a?(Ast::StatementsNode) && block.body.body.size == 1
      fail_at(block, "expected a single block expression")
    end
    op, expected, result = ARRAY_BLOCKS.fetch(n.name)
    if pair_builder?(n.name, block)
      expected = PAIR
      result = PAIRS
    end
    # Not a list of integers: a filter over pairs keeps whole pairs.
    result = list_type if pairs && op == "filter" && result == INTS
    result = option_of(element_type(list_type)) if pairs && PAIR_FINDERS.include?(n.name)
    return pair_block(n, list, names, env, [op, expected, result], element_type(list_type)) if pairs
    # The parameter shadows a local, so a guard on that local says nothing about it.
    item = block.body.body.first
    code, type = forgetting([param.name]) { expression(item, env.merge(param.name => INT), want: expected) }
    type = resolved(type)
    return list_of_open("block:#{empty_key(block)}", [[item, type]]) if @constraints && %i[map collect].include?(n.name) && type.is_a?(Array)
    # Not an Int-only block: a String block result makes an array of strings, as `ids.map { |id| id.to_s }`.
    if %i[map collect].include?(n.name) && type == STRING
      return ["(#{list}.map (fun (#{local(param.name)} : Int) => #{code}))", STRINGS]
    end

    body = coerce(item, [code, type], expected)
    # Not List.partition: reject is filter with the predicate negated.
    body = "(!#{body})" if n.name == :reject
    return [extreme_by(n, list, local(param.name), body), result] if %i[min_by max_by].include?(n.name)
    return [partition_term(list, local(param.name), body), result] if n.name == :partition
    term = "(#{list}.#{op} (fun (#{local(param.name)} : Int) => #{body}))"
    term = "(!#{term})" if n.name == :none?
    # Not List.countP: Lydite's pinned fixtures cover filter and length.
    term = "(Int.ofNat (List.length #{term}))" if n.name == :count
    term = "(List.sum #{term})" if n.name == :sum
    # Not a Nat result: Ruby's index is an Integer, and Rules has no Option Nat.
    term = "(Option.map Int.ofNat #{term})" if %i[find_index index].include?(n.name)
    [term, result]
  end

  # Not a computed pair: only a literal `[a, b]` as the whole block makes pairs, as the result type must be certain.
  def pair_builder?(name, block)
    %i[map collect].include?(name) && block.body.body.first.is_a?(Ast::ArrayNode)
  end

  # Not " ": Ruby splits on runs of whitespace for it. Not an empty separator: Ruby splits into characters.
  # Not a computed separator: only a literal is known to be neither of those.
  def split_separator(n, args)
    sep = args.first
    ok = args.one? && sep.is_a?(Ast::StringNode) && sep.valid_text? && !n.block && !n.safe_navigation?
    fail_at(n, "expected split with one literal separator") unless ok
    fail_at(sep, "expected a separator that is not empty or a single space") if sep.unescaped.empty? || sep.unescaped == " "
  end

  STRING_BLOCKS = %i[select filter find_all reject count all? any? none? map collect].freeze

  # Not the Int block path: the parameter is a String, and `map` takes its result type from the body.
  def string_block(n, list, env)
    args = n.arguments&.arguments || []
    fail_at(n, "expected select, reject, count, all?, any?, none? or map on an array of strings") unless STRING_BLOCKS.include?(n.name) && args.empty?
    param = counted_param(n.block)
    fail_at(n.block, "expected one explicit block parameter") unless param
    body = n.block.body
    fail_at(n.block, "expected a single block expression") unless body.is_a?(Ast::StatementsNode) && body.body.size == 1
    inner = env.merge(param => STRING)
    fun = lambda do |code|
      "(fun (#{local(param)} : String) => #{code})"
    end
    if %i[map collect].include?(n.name)
      code, type = forgetting([param]) { expression(body.body.first, inner) }
      type = resolved(type)
      if @constraints && type.is_a?(Array)
        # Not a string for an element read from an open list: that stays open, and an integer unless a use says otherwise.
        return list_of_open("block:#{empty_key(n.block)}", [[body.body.first, type]]) if @elements.any? { |e| e.equal?(type) }

        # Not a guess: an unannotated helper's result is a variable, and a string is the usual one.
        constrain(n, [type], [[STRING]])
        type = STRING
      end

      fail_at(n, "expected a String or Integer block result") unless [STRING, INT].include?(type)
      return ["(#{list}.map #{fun.call(code)})", list_of(type)]
    end
    test = forgetting([param]) { expect(body.body.first, inner, BOOL) }
    test = "(!#{test})" if n.name == :reject
    kept = "(#{list}.filter #{fun.call(test)})"
    case n.name
    when :count then ["(Int.ofNat (List.length #{kept}))", INT]
    when :all? then ["(#{list}.all #{fun.call(test)})", BOOL]
    when :any? then ["(#{list}.any #{fun.call(test)})", BOOL]
    when :none? then ["(!(#{list}.any #{fun.call(test)}))", BOOL]
    else [kept, STRINGS]
    end
  end

  # Not a general pair: a block over an array of pairs takes `|p|` or `|a, b|` and returns an integer or Boolean.
  def pair_block(n, list, names, env, spec, pair)
    op, expected, result = spec
    first = names.first.name
    left, right = pair_parts(pair)
    if names.one?
      scope = env.merge(first => pair)
      bind = ""
    else
      scope = env.merge(first => left, names.last.name => right)
      bind = "let #{local(first)} : #{left} := pair.1; let #{local(names.last.name)} : #{right} := pair.2; "
    end
    extreme = %i[min_by max_by].include?(n.name)
    # Not Int only for a key: String order is Lean's lexicographic one, which equals Ruby's byte order on UTF-8.
    key = extreme ? extreme_key(n.block.body.body.first, scope, bind_names: names.map(&:name)) : nil
    body = key ? key[0] : forgetting(names.map(&:name)) { expect(n.block.body.body.first, scope, expected) }
    param = names.one? ? local(first) : "pair"
    # Not List.partition: reject is filter with the predicate negated.
    body = "(!#{body})" if n.name == :reject
    return extreme_pairs(n, list, "(fun (#{param} : #{pair}) => #{bind}#{body})", pair, key[1]) if extreme
    term = "(#{list}.#{op} (fun (#{param} : #{pair}) => #{bind}#{body}))"
    term = "(!#{term})" if n.name == :none?
    term = "(Int.ofNat (List.length #{term}))" if n.name == :count
    term = "(List.sum #{term})" if n.name == :sum
    [term, result]
  end

  # Not a user's own each_with_index method: only a plain receiver call is the Array iterator.
  def indexing_source?(node)
    node.is_a?(Ast::CallNode) && node.name == :each_with_index && own_receiver?(node) && !node.arguments && !node.block && !node.safe_navigation?
  end

  # Not other indexed iterators: only map, whose result is an Array.
  # Not a computed offset: only a literal keeps the start provably an integer.
  def indexed_map(n, args, env, first = :map)
    source = n.receiver
    ok = source.is_a?(Ast::CallNode) && source.name == first && source.receiver && !source.arguments && !source.block &&
         !source.safe_navigation? && n.block.is_a?(Ast::BlockNode) && args.size <= 1
    fail_at(n, "expected map.with_index with a block") unless ok
    offset = args.empty? ? 0 : literal_value(args.first)
    fail_at(n, "expected an integer literal offset") unless offset
    list = expect(source.receiver, env, INTS)
    block = n.block
    params = block.parameters
    if params.is_a?(Ast::BlockParametersNode) && params.locals.empty?
      list_params = params.parameters
      item, index = list_params&.requireds
    end
    unless item.is_a?(Ast::RequiredParameterNode) && index.is_a?(Ast::RequiredParameterNode) &&
           list_params.children == [item, index] && item.name != index.name
      fail_at(block, "expected two distinct explicit block parameters")
    end
    unless block.body.is_a?(Ast::StatementsNode) && block.body.body.size == 1
      fail_at(block, "expected a single block expression")
    end
    scope = env.merge(item.name => INT, index.name => INT)
    builds = pair_builder?(:map, block)
    body = forgetting([item.name, index.name]) { expect(block.body.body.first, scope, builds ? PAIR : INT) }
    ["(List.mapIdx (fun (position : Nat) (#{local(item.name)} : Int) => let #{local(index.name)} : Int := Int.ofNat position + (#{offset} : Int); #{body}) #{list})", builds ? PAIRS : INTS]
  end

  # Not reduce without an initial value: an empty array gives nil there. Not symbols: blocks only.
  # Not facts about the accumulator: it changes on every step.
  def array_fold(n, initial, env)
    list = expect(n.receiver, env, INTS)
    block = n.block
    params = block.parameters
    if params.is_a?(Ast::BlockParametersNode) && params.locals.empty?
      args = params.parameters
      acc, item = args&.requireds
    end
    unless acc.is_a?(Ast::RequiredParameterNode) && item.is_a?(Ast::RequiredParameterNode) &&
           args.children == [acc, item] && acc.name != item.name
      fail_at(block, "expected two distinct explicit block parameters")
    end
    unless block.body.is_a?(Ast::StatementsNode) && block.body.body.size == 1
      fail_at(block, "expected a single block expression")
    end
    start = expect(initial, env, INT)
    scope = env.merge(acc.name => INT, item.name => INT)
    body = forgetting([acc.name, item.name]) { expect(block.body.body.first, scope, INT) }
    ["(List.foldl (fun (#{local(acc.name)} : Int) (#{local(item.name)} : Int) => #{body}) #{start} #{list})", INT]
  end

  # Not a guard error: Ruby's nil maps to none. Not getD alone: it would hide the nil.
  def list_end(n, left)
    first = n.name == :first
    return ["(#{first ? "List.head?" : "List.getLast?"} #{left})", OPTION] unless proved_nonempty?(n.receiver, option: true)
    ["(#{first ? "List.headD" : "List.getLastD"} #{left} 0)", INT]
  end

  # Not narrowed at the nil? receiver: the test needs the Option itself.
  # Not a loop test for nullable locals: it would turn their Option into an Int where main keeps the Option.
  def read_local(n, env, narrow: true)
    type = env.fetch(n.name) { fail_at(n, "unbound #{n.name}") }
    return [local(n.name), type] unless narrow && (type == OPTION || type == STRING_OPTION || pair_option?(type) || record_option?(type)) && @facts.include?([:nonnull, n.name]) && !@loop_held&.include?([:nonnull, n.name])
    return ["(Option.getD #{local(n.name)} #{pair_default(pair_of_option(type))})", pair_of_option(type)] if pair_option?(type)
    return ["(Option.getD #{local(n.name)} #{record_default(record_option_of(type))})", record_option_of(type)] if record_option?(type)
    return ["(Option.getD #{local(n.name)} \"\")", STRING] if type == STRING_OPTION
    ["(Option.getD #{local(n.name)} 0)", INT]
  end

  # Not getD alone: its default would hide Ruby's nil. The guard makes it unreachable.
  # Not negative indexes: Ruby counts them from the end, but toNat clamps them to 0.
  def list_index(n, left, index, env, element = INT)
    list = n.receiver
    ok = if index.is_a?(Ast::IntegerNode)
           index.value.zero? && proved_nonempty?(list)
         else
           index.is_a?(Ast::LocalVariableReadNode) && list.is_a?(Ast::LocalVariableReadNode) &&
             @facts.include?([:nonnegative, index.name]) && @facts.include?([:below, index.name, list.name])
         end
    fail_at(n, "expected an index a guard has shown to be within the list") unless ok
    ["(List.getD #{left} (#{expect(index, env, INT)}).toNat #{ELEMENT_DEFAULTS[element] || pair_default(element)})", element]
  end

  def string_end(n, left)
    # Not a guard error: Ruby's nil maps to none, as for integers.
    # Not option: true: a loop guard still proves a string array nonempty, as it did before String? existed.
    return ["(#{n.name == :first ? "List.head?" : "List.getLast?"} #{left})", STRING_OPTION] unless proved_nonempty?(n.receiver)
    ["(#{n.name == :first ? "List.headD" : "List.getLastD"} #{left} \"\")", STRING]
  end

  # Not an Option pair: nil has no pair type here, so the guard must prove the array nonempty.
  def pair_end(n, left, pair)
    fail_at(n, "expected an array a guard has shown to be nonempty") unless proved_nonempty?(n.receiver)
    ["(#{n.name == :first ? "List.headD" : "List.getLastD"} #{left} #{pair_default(pair)})", pair]
  end

  # Not only IntegerNode: parentheses and unary minus fold into a literal in Ruby too.
  def literal_value(node)
    case node
    when Ast::IntegerNode then node.value
    when Ast::ParenthesesNode
      node.body.is_a?(Ast::StatementsNode) && node.body.body.one? ? literal_value(node.body.body.first) : nil
    when Ast::CallNode
      inner = node.name == :-@ && !node.arguments && !node.block && node.receiver ? literal_value(node.receiver) : nil
      inner && -inner
    end
  end

  # Not a guard: `fetch(i, default)` gives the default for any out-of-range index, and a negative index counts from the end.
  # Not a RangeError: an index outside signed 64-bit raises in Ruby, but this total definition returns a value.
  def list_fetch(left, index, fallback, type = INT)
    ["(let list := #{left}; let wanted := #{index}; let fallback := #{fallback}; let slot := if wanted < 0 then wanted + Int.ofNat (List.length list) else wanted; if slot < 0 then fallback else List.getD list slot.toNat fallback)", type]
  end

  # Not Ordering: Ruby's <=> is the Integer -1, 0 or 1.
  def spaceship(left, right)
    ["(let left := #{left}; let right := #{right}; if left < right then (-1 : Int) else if left == right then 0 else 1)", INT]
  end

  # Not an arbitrary comparator: Ruby's result is unspecified when it is inconsistent,
  # so only `a <=> b` and `b <=> a` over the two parameters are accepted.
  def sort_block(n, env)
    list = expect(n.receiver, env, INTS)
    params = n.block.parameters
    names = params.is_a?(Ast::BlockParametersNode) && params.locals.empty? ? params.parameters&.requireds : nil
    unless names&.size == 2 && names.all?(Ast::RequiredParameterNode) && params.parameters.children == names && names.map(&:name).uniq.size == 2
      fail_at(n.block, "expected two distinct explicit block parameters")
    end
    body = n.block.body
    cmp = body.is_a?(Ast::StatementsNode) && body.body.size == 1 ? body.body.first : nil
    ok = cmp.is_a?(Ast::CallNode) && cmp.name == :<=> && !cmp.block && cmp.arguments&.arguments&.size == 1 &&
         cmp.receiver.is_a?(Ast::LocalVariableReadNode) && cmp.arguments.arguments.first.is_a?(Ast::LocalVariableReadNode)
    first, second = names.map(&:name)
    pair = ok ? [cmp.receiver.name, cmp.arguments.arguments.first.name] : []
    fail_at(n.block, "expected `a <=> b` or `b <=> a` over the block parameters") unless [[first, second], [second, first]].include?(pair)
    order = pair == [first, second] ? "<=" : ">="
    ["(List.mergeSort #{list} (fun a b => decide (a #{order} b)))", INTS]
  end

  # Not a runtime check: Ruby raises ArgumentError for a negative count, and
  # toNat would clamp it to 0. A guard must rule that out. Not an upper bound for
  # locals: Ruby also raises RangeError from 2**63, and no guard here proves less.
  RESULT_LIMIT = 2**31

  # Not replicate alone: Ruby returns an empty receiver's repeat at once, however large the count.
  def repeated_list(left, count)
    ["(let list := #{left}; if list.isEmpty then [] else List.flatten (List.replicate #{count} list))", INTS]
  end

  def repeated_text(left, count)
    ["(let text := #{left}; if text.isEmpty then \"\" else String.join (List.replicate #{count} text))", STRING]
  end

  # Not 2**63 for results: Ruby raises ArgumentError once a repeated or collected array is too big.
  def list_count(arg, env, limit: 2**63)
    return arg.value.to_s if arg.is_a?(Ast::IntegerNode) && arg.value >= 0 && arg.value < limit
    # Not the guard error first: the count's own error is more specific, and an accepted count compiles the same.
    expect(arg, env, INT) unless arg.is_a?(Ast::LocalVariableReadNode)
    # Not a loop test: it proves a read in bounds, and a count would size the output.
    unless arg.is_a?(Ast::LocalVariableReadNode) && @facts.include?([:nonnegative, arg.name]) && !@loop_held&.include?([:nonnegative, arg.name])
      fail_at(arg, "expected a count proved nonnegative by a guard")
    end
    "(#{expect(arg, env, INT)}).toNat"
  end

  # Not List.min?: Lydite's pinned fixtures cover only a head-seeded foldl.
  def list_extreme(n, left)
    op = "#{n.name.capitalize}.#{n.name}"
    ["(match #{left} with | [] => (none : Option Int) | v_head :: v_rest => some (List.foldl #{op} v_head v_rest))", OPTION]
  end

  # Not one sort order: `min(n)` needs ascending and `max(n)` descending before taking.
  def list_extremes(n, left, count)
    order = n.name == :min ? "<=" : ">="
    ["(List.take #{count} (List.mergeSort #{left} (fun a b => decide (a #{order} b))))", INTS]
  end

  # Not nil, Bool or Array parts: only Integer and String have a verified toString match.
  def interpolation(n, env)
    parts = n.parts.map do |part|
      next expression(part, env).first if part.is_a?(Ast::StringNode)
      fail_at(part, "unsupported interpolated part") unless part.is_a?(Ast::EmbeddedStatementsNode)
      body = part.statements&.body
      fail_at(part, "expected one expression in the interpolation") unless body&.size == 1
      embedded(part, expression(body.first, env))
    end
    [parts.empty? ? '""' : "(#{parts.join(" ++ ")})", STRING]
  end

  def embedded(part, (code, type))
    if @constraints
      constrain(part, [type], [[INT], [STRING]])
      return ""
    end
    return "(toString #{code})" if type == INT
    return code if type == STRING
    fail_at(part, "expected an Integer or String in the interpolation")
  end

  # Not Std.HashMap: the kernel cannot reduce it, so `decide` proofs fail. List.lookup computes.
  # Not a public Hash type: a table stays inside one method, so Lydite needs no Hash.
  def hash_table(h, env)
    pairs = h.elements.map do |pair|
      fail_at(pair, "unsupported Hash element: expected an integer literal key => value") unless pair.is_a?(Ast::AssocNode) && pair.key.is_a?(Ast::IntegerNode)
      [pair.key.value, expect(pair.value, env, INT)]
    end
    # Not duplicate keys: Ruby keeps the last, List.lookup keeps the first.
    fail_at(h, "duplicate hash key") unless pairs.map(&:first).uniq.size == pairs.size
    "([#{pairs.map { |k, v| "((#{k} : Int), #{v})" }.join(", ")}] : List (Int × Int))"
  end

  def table_local?(node, env) = node.is_a?(Ast::LocalVariableReadNode) && Array(env[node.name]) == [TABLE]

  # Not []: a Ruby Hash with a default returns it, but Lydite copies only the entries, so Lean would see nil.
  # Not iteration or ==: Lean's order differs from Ruby's.
  def hash_read(n, left, type, args, env)
    fail_at(n, "unsupported Hash operation #{n.name}") if n.block
    key, value = HASH_PARTS.fetch(type)
    case n.name
    when :fetch
      return ["(#{left}.getD #{expect(args[0], env, key)} #{expect(args[1], env, value)})", value] if args.size == 2
    when :key?, :has_key?, :include?, :member?
      return ["(#{left}.contains #{expect(args.first, env, key)})", BOOL] if args.size == 1
    when :size, :length
      return ["(Int.ofNat #{left}.size)", INT] if args.empty?
    when :empty?
      return ["(#{left}.isEmpty)", BOOL] if args.empty?
    end
    fail_at(n, "unsupported Hash operation #{n.name}")
  end

  def hash_lookup(n, args, env)
    table = n.receiver.is_a?(Ast::HashNode) ? hash_table(n.receiver, env) : local(n.receiver.name)
    case n.name
    when :[]
      return ["(List.lookup #{expect(args.first, env, INT)} #{table})", OPTION] if args.size == 1
    when :fetch
      return ["((List.lookup #{expect(args.first, env, INT)} #{table}).getD #{expect(args[1], env, INT)})", INT] if args.size == 2
    when :key?
      return ["((List.lookup #{expect(args.first, env, INT)} #{table}).isSome)", BOOL] if args.size == 1
    end
    fail_at(n, "unsupported Hash operation #{n.name}")
  end

  # Not a negative exponent: Ruby returns a Rational. Not above 64: huge powers differ or fail in Ruby.
  def power(n, left, exponent)
    unless exponent.is_a?(Ast::IntegerNode) && exponent.value.between?(0, 64)
      fail_at(n, "expected an integer literal exponent from 0 to 64")
    end
    ["(#{left} ^ #{exponent.value})", INT]
  end

  # Not variable bounds in clamp: Ruby raises when the lower bound exceeds the upper one.
  def int_range(n, left, args, env)
    if n.name == :clamp
      lo, hi = args.map { |a| a.is_a?(Ast::IntegerNode) ? a.value : fail_at(a, "expected an integer literal bound") }
      fail_at(n, "expected a lower bound not above the upper bound") if lo > hi
      return ["(Min.min (Max.max #{left} (#{lo} : Int)) (#{hi} : Int))", INT]
    end
    lo, hi = args.map { |a| expect(a, env, INT) }
    ["(let value := #{left}; decide (#{lo} <= value) && decide (value <= #{hi}))", BOOL]
  end

  # Not List.partition: Lydite's pinned fixtures cover filter. The list is bound once.
  def partition_term(list, param, body)
    # Not the predicate twice: each filter would copy it, so nested partitions double at every level.
    test = "(fun (#{param} : Int) => #{body})"
    "(let list := #{list}; let m_test := #{test}; (List.filter m_test list, List.filter (fun (m_item : Int) => !(m_test m_item)) list))"
  end

  # Not List.min?: Lydite's pinned fixtures cover only a head-seeded foldl.
  # Not v_ names for the fold binders: the key may read a user local with that name.
  # Not <= or >=: a tie must keep the earlier element, as Ruby does.
  def extreme_by(n, list, param, body)
    # Not the key twice: the step would copy it per use, so nested min_by doubles at every level.
    extreme_fold(n, list, INT, "(fun (#{param} : Int) => #{body})")[0]
  end

  # Not a key recomputed for the best so far: the fold carries it, so each element's key is computed once.
  def extreme_fold(n, list, element, key, key_type = INT)
    cmp = n.name == :min_by ? "<" : ">"
    step = "(fun (m_best : (#{element}) × #{key_type}) (m_item : #{element}) => let m_next := m_key m_item; if (decide (m_next #{cmp} m_best.2)) then (m_item, m_next) else m_best)"
    option = if element == INT
               "Option Int"
             else
               (PAIR_INFO.key?(element) ? option_of(element) : "Option #{element}")
             end
    none = "(none : #{option})"
    ["(let m_key := #{key}; match #{list} with | [] => #{none} | m_head :: m_rest => some (List.foldl #{step} (m_head, m_key m_head) m_rest).1)", option]
  end

  # Not <= or >=: a tie keeps the earlier pair, as Ruby does.
  def extreme_pairs(n, list, key, pair, key_type)
    extreme_fold(n, list, pair, key, key_type)
  end

  # A min_by/max_by key is an Int or a String; the type decides the comparison.
  def extreme_key(item, scope, bind_names:)
    code, type = forgetting(bind_names) { expression(item, scope, want: INT) }
    return [code, STRING] if resolved(type) == STRING

    [coerce(item, [code, type], INT), INT]
  end

  # Not List.diff or Array.inter: element order and duplicates must match Ruby (first occurrences, left order).
  def list_set_operation(n, left, right)
    term = case n.name
           when :- then "(List.filter (fun (m_item : Int) => !(List.contains #{right} m_item)) #{left})"
           when :& then "(List.eraseDups (List.filter (fun (m_item : Int) => List.contains #{right} m_item) #{left}))"
           else "(List.eraseDups (#{left} ++ #{right}))"
           end
    [term, INTS]
  end

  # Not a loop test for first/last: it would turn their Option into an Int where main keeps the Option.
  def proved_nonempty?(list, option: false)
    facts = option && @loop_held ? @facts - @loop_held : @facts
    # sort, uniq, and reverse keep a list nonempty. A sort block is checked when the call compiles.
    if list.is_a?(Ast::CallNode) && %i[sort uniq reverse].include?(list.name) && !list.arguments &&
       (!list.block || list.name == :sort)
      return proved_nonempty?(list.receiver, option: option)
    end
    list.is_a?(Ast::LocalVariableReadNode) &&
      (facts.include?([:nonempty, list.name]) ||
       facts.any? { |kind, i, owner| kind == :below && owner == list.name && facts.include?([:nonnegative, i]) })
  end

  def division(n, left, divisor, env)
    op = n.name == :div ? "/" : n.name.to_s
    y, divisor_type = divisor.is_a?(Ast::LocalVariableReadNode) ? read_local(divisor, env) : [nil, nil]
    if y && @facts.include?([:nonzero, divisor.name]) && divisor_type == INT
      # Not x / y alone: Lean's division is Euclidean. A negative divisor needs both signs flipped.
      # Not left twice: each use would copy the dividend, so a chain of divisions doubles at every step.
      flipped = "((-dividend) #{op} (-#{y}))"
      flipped = "(-#{flipped})" if op == "%"
      return ["(let dividend := #{left}; if (#{y} > 0) then (dividend #{op} #{y}) else #{flipped})", INT]
    end
    unless divisor.is_a?(Ast::IntegerNode) && !divisor.value.zero?
      fail_at(divisor, "expected a nonzero integer literal, or a variable a guard has shown to be nonzero")
    end
    # Ruby rounds down. Lean's Euclidean division agrees for a positive divisor.
    # Negate both operands for a negative divisor, then restore the remainder sign.
    negative = divisor.value.negative?
    numerator = negative ? "(-#{left})" : left
    result = "(#{numerator} #{op} (#{divisor.value.abs} : Int))"
    result = "(-#{result})" if negative && op == "%"
    [result, INT]
  end

  # A fact is something an enclosing guard proved about locals, so Ruby cannot
  # raise ZeroDivisionError or return nil. Not path-sensitive beyond this: any
  # assignment to a name forgets every fact that mentions it.
  def assuming(condition, truth)
    saved = @facts
    saved_held = @loop_held
    gained = facts_of(condition, truth)
    @facts = saved | gained
    @loop_held = saved_held - gained if saved_held
    yield
  ensure
    @facts = saved
    @loop_held = saved_held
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
    when Ast::ParenthesesNode
      body = c.body
      body.is_a?(Ast::StatementsNode) && body.body.one? ? facts_of(body.body.first, truth) : Set.new
    when Ast::AndNode then truth ? facts_of(c.left, true) | facts_of(c.right, true) : Set.new
    when Ast::OrNode then truth ? Set.new : facts_of(c.left, false) | facts_of(c.right, false)
    when Ast::CallNode then call_facts(c, truth)
    else Set.new
    end
  end

  def call_facts(c, truth)
    return facts_of(c.receiver, !truth) if c.name == :! && c.receiver
    args = c.arguments&.arguments || []
    if c.receiver.is_a?(Ast::LocalVariableReadNode) && args.empty? && !c.block && truth == (c.name == :any?) && %i[any? empty?].include?(c.name)
      return Set[[:nonempty, c.receiver.name]]
    end
    if c.name == :nil? && c.receiver.is_a?(Ast::LocalVariableReadNode) && args.empty? && !truth
      return Set[[:nonnull, c.receiver.name]]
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
    when Ast::IntegerNode then [:lit, node.value]
    when Ast::LocalVariableReadNode then [:var, node.name]
    when Ast::CallNode
      [:size, node.receiver.name] if %i[size length].include?(node.name) && !node.arguments && !node.block &&
                                     node.receiver.is_a?(Ast::LocalVariableReadNode)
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
      facts << [:same_size, *[name, right.last].sort] if kind == :size && op == :==
    end
    facts
  end

  def call(n, env)
    args = n.arguments&.arguments || []
    fail_at(n, "unsupported safe navigation") if n.safe_navigation?
    return record_new(n, args, env) if n.name == :new && n.receiver.is_a?(Ast::ConstantReadNode) && @record_decls.key?(n.receiver.name.to_s)
    # Not after the built-in checks: a field may be named zip or split.
    receiver_record = record_receiver(n.receiver, env)
    if receiver_record
      # Not the guessed record: a conditional with nil in one branch is an Option, and a field is read only from a record.
      left, built = expression(n.receiver, env)
      record = built.is_a?(String) ? @records[built] : nil
      fail_at(n, "unsupported #{built} operation #{n.name}") unless record
      return record_field(n, left, record, args, env)
    end
    if n.block && FOLDS.include?(n.name)
      fail_at(n, "expected one initial value and a block") unless n.receiver && n.block.is_a?(Ast::BlockNode) && args.one?
      return array_fold(n, args.first, env)
    end
    return indexed_map(n, args, env) if n.block && n.name == :with_index
    return indexed_map(n, args, env, :each_with_index) if n.name == :map && args.empty? && n.block.is_a?(Ast::BlockNode) && indexing_source?(n.receiver)
    fail_at(n, "each_cons(2) must be followed by a block call or to_a") if n.name == :each_cons && own_receiver?(n)
    fail_at(n, "zip must be followed by a block call or to_a") if n.name == :zip && own_receiver?(n)
    if !n.block && args.empty? && %i[to_a sum].include?(n.name) && range_call?(n.receiver)
      term = range_list(n.receiver, env)
      return n.name == :sum ? ["(List.sum #{term})", INT] : [term, INTS]
    end
    return pair_source(n.receiver, env) if n.name == :to_a && args.empty? && !n.block && pair_source?(n.receiver)
    if n.block
      return sort_block(n, env) if n.name == :sort && n.receiver && n.block.is_a?(Ast::BlockNode) && args.empty?
      unless n.receiver && n.block.is_a?(Ast::BlockNode) && args.empty? && ARRAY_BLOCKS.key?(n.name)
        fail_at(n, "unsupported block call")
      end
      return array_block(n, env)
    end
    if !n.receiver || (@module_name && n.receiver.is_a?(Ast::SelfNode))
      f = n.name == @current ? @self_function : compile_method(n.name)
      fail_at(n, "unknown or recursive method: #{n.name}") unless f
      fail_at(n, "wrong arity: #{n.name}") unless args.size == f.env.size
      values = args.zip(f.env.values).map { |a, t| expect(a, env, t) }
      return ["(#{(["#{namespace}.«#{n.name}»"] + values).join(" ")})", f.type]
    end
    if n.receiver.is_a?(Ast::ArrayNode) && %i[min max].include?(n.name) && n.receiver.elements.size == 2 && args.empty?
      items = n.receiver.elements
      a, b = items.map { |item| expect(item, env, INT) }
      return ["(#{n.name.capitalize}.#{n.name} #{a} #{b})", INT]
    end
    return hash_lookup(n, args, env) if n.receiver.is_a?(Ast::HashNode) || table_local?(n.receiver, env)
    split_separator(n, args) if n.name == :split
    nil_test = n.name == :nil? && n.receiver.is_a?(Ast::LocalVariableReadNode)
    left, type = nil_test ? read_local(n.receiver, env, narrow: false) : expression(n.receiver, env)
    record = type.is_a?(String) ? @records[type] : nil
    return record_field(n, left, record, args, env) if record
    return hash_read(n, left, type, args, env) if hash_type?(type)
    return record_list_call(n, left, type, args, env) if record_list?(type)
    # Not infer_operation: its rows know only integer pairs, so a name and a number would fail beside an unannotated helper.
    return infer_operation(n, type, args, env) if @constraints && !named_pair_type?(type)
    return pair_element(n, left, args, type) if pair_parts(type) && n.name == :[]
    if type == STRING
      case n.name
      when :size, :length
        return ["(Int.ofNat (String.length #{left}))", INT] if args.empty?
      when :chars
        return ["(List.map String.singleton (String.toList #{left}))", STRINGS] if args.empty?
      when :split
        return ["(List.reverse (List.dropWhile String.isEmpty (List.reverse (String.splitOn #{left} #{expect(args.first, env, STRING)}))))", STRINGS]
      when :empty?
        return ["(String.isEmpty #{left})", BOOL] if args.empty?
      when :reverse
        return ["(String.ofList (List.reverse (String.toList #{left})))", type] if args.empty?
      when :+
        return ["(#{left} ++ #{expect(args.first, env, type)})", type] if args.size == 1
      when :*
        return repeated_text(left, list_count(args.first, env, limit: RESULT_LIMIT)) if args.size == 1
      when :<, :>, :<=, :>=
        return ["(decide (#{left} #{n.name} #{expect(args.first, env, type)}))", BOOL] if args.size == 1
      when :<=>
        return spaceship(left, expect(args.first, env, type)) if args.size == 1
      when :start_with?, :end_with?, :include?
        op = { start_with?: "startsWith", end_with?: "endsWith", include?: "contains" }.fetch(n.name)
        return ["(String.#{op} #{left} #{expect(args.first, env, type)})", BOOL] if args.size == 1
      end
    end
    return int_range(n, left, args, env) if type == INT && %i[clamp between?].include?(n.name) && args.size == 2
    if type == STRINGS
      case n.name
      # Not an Option String: nil has no string type here, so a guard must prove the array nonempty.
      when :first, :last
        return string_end(n, left) if args.empty?
        # Not List.takeLast: Lydite's pinned fixtures cover take, drop and length.
        if args.size == 1
          count = list_count(args.first, env)
          return ["(List.take #{count} #{left})", type] if n.name == :first
          return ["(let list := #{left}; List.drop ((List.length list) - #{count}) list)", type]
        end
        fail_at(n, "#{n.name} takes zero or one argument")
      when :fetch
        if args.size == 2
          index = args.first
          value = literal_value(index)
          fail_at(index, "expected an index within 64 bits") if value && (value >= 2**63 || value < -(2**63))
          return list_fetch(left, expect(index, env, INT), expect(args[1], env, STRING), STRING)
        end
      when :[] then return list_index(n, left, args.first, env, STRING) if args.size == 1
      when :size, :length then return ["(Int.ofNat (List.length #{left}))", INT] if args.empty?
      when :empty? then return ["(List.isEmpty #{left})", BOOL] if args.empty?
      when :any? then return ["(!(List.isEmpty #{left}))", BOOL] if args.empty?
      when :reverse then return ["(List.reverse #{left})", type] if args.empty?
      when :include? then return ["(List.contains #{left} #{expect(args.first, env, STRING)})", BOOL] if args.size == 1
      when :count then return ["(Int.ofNat (List.count #{expect(args.first, env, STRING)} #{left}))", INT] if args.size == 1
      when :index, :find_index then return list_index_of(left, expect(args.first, env, STRING)) if args.size == 1
      when :take, :drop then return ["(List.#{n.name} #{list_count(args.first, env)} #{left})", type] if args.size == 1
      # Not a stable-sort concern: equal strings are identical, so any order of ties gives the same array.
      when :sort then return ["(List.mergeSort #{left} (fun (a : String) (b : String) => decide (a <= b)))", type] if args.empty?
      when :uniq then return ["(List.eraseDups #{left})", type] if args.empty?
      # Not Array#<<: it mutates, and mutation is unsupported.
      when :+ then return ["(#{left} ++ #{expect(args.first, env, STRINGS)})", STRINGS] if args.size == 1
      # Not to_s on elements: Ruby's join converts, but only a String separator and elements are modelled.
      when :join
        return ["(String.join #{left})", STRING] if args.empty?
        return ["(String.intercalate #{expect(args.first, env, STRING)} #{left})", STRING] if args.size == 1
      end
    end
    if pair_list?(type)
      case n.name
      when :size, :length then return ["(Int.ofNat (List.length #{left}))", INT] if args.empty?
      when :empty? then return ["(List.isEmpty #{left})", BOOL] if args.empty?
      when :any? then return ["(!(List.isEmpty #{left}))", BOOL] if args.empty?
      when :reverse then return ["(List.reverse #{left})", type] if args.empty?
      when :first, :last then return pair_end(n, left, element_type(type)) if args.empty?
      when :[] then return list_index(n, left, args.first, env, element_type(type)) if args.size == 1
      end
    end
    if type == INTS
      case n.name
      when :size, :length
        return ["(Int.ofNat (List.length #{left}))", INT] if args.empty?
      when :empty?
        return ["(List.isEmpty #{left})", BOOL] if args.empty?
      when :sum
        return ["(List.sum #{left})", INT] if args.empty?
        return ["(#{expect(args.first, env, INT)} + (List.sum #{left}))", INT] if args.size == 1
      when :reverse
        return ["(List.reverse #{left})", type] if args.empty?
      when :include?
        return ["(List.contains #{left} #{expect(args.first, env, INT)})", BOOL] if args.size == 1
      when :count
        return ["(Int.ofNat (List.count #{expect(args.first, env, INT)} #{left}))", INT] if args.size == 1
      when :index, :find_index
        return list_index_of(left, expect(args.first, env, INT)) if args.size == 1
      when :any?
        return ["(!(List.isEmpty #{left}))", BOOL] if args.empty?
      when :sort
        return ["(List.mergeSort #{left} (fun a b => decide (a <= b)))", type] if args.empty?
      when :uniq
        return ["(List.eraseDups #{left})", type] if args.empty?
      when :min, :max
        return list_extreme(n, left) if args.empty?
        return list_extremes(n, left, list_count(args.first, env, limit: RESULT_LIMIT)) if args.size == 1
      when :take, :drop
        return ["(List.#{n.name} #{list_count(args.first, env)} #{left})", type] if args.size == 1
      when :rotate
        return ["(List.rotateLeft #{left} #{args.empty? ? 1 : list_count(args.first, env)})", type] if args.size <= 1
      when :first, :last
        return list_end(n, left) if args.empty?
        # Not List.takeLast: Lydite's pinned fixtures cover take, drop and length.
        if args.size == 1
          count = list_count(args.first, env)
          return ["(List.take #{count} #{left})", type] if n.name == :first
          return ["(let list := #{left}; List.drop ((List.length list) - #{count}) list)", type]
        end
        fail_at(n, "#{n.name} takes zero or one argument")
      when :fetch
        if args.size == 2
          # Not an index past 64 bits: Ruby raises RangeError there, but the Lean total function would not.
          index = args.first
          value = literal_value(index)
          fail_at(index, "expected an index within 64 bits") if value && (value >= 2**63 || value < -(2**63))
          return list_fetch(left, expect(index, env, INT), expect(args[1], env, INT))
        end
      when :[]
        return list_index(n, left, args.first, env) if args.size == 1
      when :+
        return ["(#{left} ++ #{expect(args.first, env, type)})", type] if args.size == 1
      when :*
        return repeated_list(left, list_count(args.first, env, limit: RESULT_LIMIT)) if args.size == 1
      when :-, :&, :|
        return list_set_operation(n, left, expect(args.first, env, type)) if args.size == 1
      end
    end
    if args.empty?
      if type == INT
        case n.name
        when :even? then return ["((#{left} % 2) == 0)", BOOL]
        when :odd? then return ["((#{left} % 2) == 1)", BOOL]
        when :to_s then return ["(toString #{left})", STRING]
        when :succ then return ["(#{left} + 1)", INT]
        when :pred then return ["(#{left} - 1)", INT]
        when :abs then return ["(let value := #{left}; if value < 0 then -value else value)", INT]
        when :zero? then return ["(#{left} == 0)", BOOL]
        when :positive? then return ["(decide (#{left} > 0))", BOOL]
        when :negative? then return ["(decide (#{left} < 0))", BOOL]
        end
      end
      return ["(Option.isNone #{left})", BOOL] if n.name == :nil? && (type == OPTION || type == STRING_OPTION || pair_option?(type) || record_option?(type))
      return ["(!#{left})", BOOL] if n.name == :! && type == BOOL
      return ["(-#{left})", INT] if n.name == :-@ && type == INT
    elsif args.size == 1
      return division(n, left, args.first, env) if type == INT && %i[/ div %].include?(n.name)
      return divmod_pair(n, left, args.first, env) if type == INT && n.name == :divmod
      op = n.name.to_s
      if %w[== !=].include?(op)
        # Not ==: Ruby ignores Hash order, lists do not.
        fail_at(n, "unsupported Hash comparison") if type == TABLE
        right, right_type = expression(args.first, env, want: type == STRINGS ? STRINGS : nil)
        fail_at(n, "unsupported nullable pair comparison") if pair_option?(type) || pair_option?(right_type)
        if NULLABLE.include?(type) || NULLABLE.include?(right_type) || [type, right_type].include?(STRING_OPTION) || record_option?(type) || record_option?(right_type)
          want = option_for([type, right_type])
          return ["(#{coerce(n, [left, type], want)} #{op} #{coerce(n, [right, right_type], want)})", BOOL]
        end
        return ["(#{left} #{op} #{coerce(n, [right, right_type], type)})", BOOL]
      end
      return power(n, left, args.first) if type == INT && n.name == :**
      if type == INT && %i[gcd lcm].include?(n.name)
        return ["(Int.ofNat (Int.#{n.name} #{left} #{expect(args.first, env, type)}))", INT]
      end
      right = expect(args.first, env, type)
      if type == INT
        return ["(#{left} #{op} #{right})", INT] if %w[+ - *].include?(op)
        return ["(decide (#{left} #{op} #{right}))", BOOL] if %w[< <= > >=].include?(op)
        return spaceship(left, right) if op == "<=>"
      end
    end
    fail_at(n, "unsupported #{type} operation #{n.name}")
  end
end
