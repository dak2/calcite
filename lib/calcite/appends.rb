class Calcite
  # `names << x` becomes `names = names + [x]`. Not Array#<< in general: it mutates in place,
  # so it is accepted only on a local that nothing else can see.
  module Appends
    # Not every call: these always return a new array, so the result cannot alias another local.
    FRESH_CALLS = %i[+ reverse select filter reject map collect take drop sort uniq first last chars split].freeze
    ALIAS_SAFE_OPERANDS = %i[+ == !=].freeze

    private

    def rewrite_appends(method)
      names = []
      append_statements(method.body, names)
      params = (method.parameters&.requireds || []).map(&:name)
      names.uniq.each do |name|
        fail_at(method, "expected << on a local array built in this method, not a parameter") if params.include?(name)
        check_unaliased(method.body, name, true)
      end
    end

    def append_statements(node, names)
      if node.is_a?(Ast::StatementsNode)
        list = node.body
        list.each_index do |i|
          next unless append_call?(list[i])

          names << list[i].receiver.name
          list[i] = append_write(list[i])
        end
      end
      node.children.each { |child| append_statements(child, names) }
    end

    def append_call?(node)
      node.is_a?(Ast::CallNode) && node.name == :<< && node.receiver.is_a?(Ast::LocalVariableReadNode) &&
        node.block.nil? && !node.safe_navigation? && node.arguments&.arguments&.size == 1
    end

    def append_write(node)
      name = node.receiver.name
      build = ->(kind, fields) { Ast.build(kind, node.line, node.column, fields) }
      list = build.call("ArrayNode", { "elements" => node.arguments.arguments })
      plus = build.call("CallNode", { "name" => :+, "receiver" => build.call("LocalVariableReadNode", { "name" => name }),
                                      "arguments" => build.call("ArgumentsNode", { "arguments" => [list] }) })
      build.call("LocalVariableWriteNode", { "name" => name, "value" => plus, "appended" => true })
    end

    # Not a flow analysis: every write must build a new array, and every bare read must be a receiver, a `+`/`==`/`!=` operand or a return.
    def check_unaliased(node, name, safe)
      case node
      when Ast::LocalVariableReadNode
        fail_at(node, "expected an appended array not to be copied or passed on") if node.name == name && !safe
      when Ast::LocalVariableTargetNode
        fail_at(node, "expected an appended array to be assigned by a plain write") if node.name == name
      when Ast::LocalVariableWriteNode
        fresh = node.value.is_a?(Ast::ArrayNode) || (node.value.is_a?(Ast::CallNode) && node.value.receiver && FRESH_CALLS.include?(node.value.name))
        fail_at(node, "expected an appended array to be built by a literal or a new array") if node.name == name && !fresh
      when Ast::CallNode
        check_unaliased(node.receiver, name, true) if node.receiver
        (node.arguments&.arguments || []).each { |arg| check_unaliased(arg, name, ALIAS_SAFE_OPERANDS.include?(node.name)) }
        check_unaliased(node.block, name, false) if node.block
        return
      when Ast::ReturnNode
        node.children.each { |child| check_unaliased(child, name, true) }
        return
      when Ast::StatementsNode
        node.children.each { |child| check_unaliased(child, name, safe) }
        return
      end
      node.children.each { |child| check_unaliased(child, name, false) }
    end
  end
end
