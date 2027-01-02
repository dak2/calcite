class Calcite
  # Not a Struct: the RBS file must type each field.
  module Records
    Record = Data.define(:name, :fields)
    # Not allowed as record names: a structure of this name would capture the type or module Calcite writes unqualified.
    # Not allowed as names: ENTRYPOINTS and Lydite are constants Lydite generates itself.
    RESERVED = %w[Array Before Bool Char Data Decidable ENTRYPOINTS Except Fin Float Hash Id Int Integer List Lydite Max Min Nat Option
                  Prod Prop Rules Sort Std String Type Unit].freeze
    # Not allowed as fields: Lean generates `mk` and `rec`, CRuby rejects `initialize`, and Lydite refuses Ruby keywords and the
    # Data methods a reader would replace (it checks the same lists).
    FIELD_RESERVED = %w[mk rec alias and begin break case class def do else elsif end ensure false for if in module next nil not or
                        redo rescue retry return self super then true undef unless until when while yield
                        clone deconstruct deconstruct_keys display dup freeze hash initialize inspect instance_variables itself
                        members method object_id public_send send tap to_h to_s with].freeze
    FIELD_TYPES = [INT, BOOL, STRING].freeze

    private

    def record_definition?(node)
      node.is_a?(Ast::CallNode) && node.name == :define && node.receiver.is_a?(Ast::ConstantReadNode) && node.receiver.name == :Data
    end

    def read_record_decl(node)
      name = node.name.to_s
      fail_at(node, "expected a CamelCase record name") unless name.match?(/\A[A-Z][A-Za-z0-9]*\z/) && !RESERVED.include?(name)
      fail_at(node, "duplicate constant") if @record_decls.key?(name)
      call = node.value
      args = call.arguments&.arguments || []
      fail_at(call, "expected Data.define with symbol fields and no block") if args.empty? || call.block
      fields = args.map do |arg|
        fail_at(arg, "expected a symbol field") unless arg.type == "symbol_node" && arg.unescaped.match?(/\A[a-z][a-z0-9]*(?:_[a-z0-9]+)*\z/) && !FIELD_RESERVED.include?(arg.unescaped)
        arg.unescaped
      end
      fail_at(call, "duplicate field") unless fields.uniq.size == fields.size
      @record_decls[name] = fields
    end

    def add_record(member)
      loc = member["loc"]
      name = member["name"]
      fields = @record_decls[name]
      raise Error, "#{loc}: unknown record #{name}" unless fields
      raise Error, "#{loc}: duplicate record #{name}" if @records.key?(record_type(name))
      raise Error, "#{loc}: expected class #{name} < Data" unless member["super"] == "Data" && !member["generic"]
      attrs = member["attrs"]
      unless member["other"].zero? && attrs.map(&:first) == fields
        raise Error, "#{loc}: expected only attr_reader #{fields.join(", ")}, in order"
      end
      typed = {}
      attrs.each do |field, type, type_loc|
        lean = TYPES[type]
        raise Error, "#{type_loc}: unsupported record field type #{type}" unless FIELD_TYPES.include?(lean)
        typed[field] = lean
      end
      @records[record_type(name)] = Record.new(name, typed)
    end

    def check_records
      @record_decls.each_key do |name|
        raise Error, "record #{name} needs `class #{name} < Data` in the RBS file" unless @records.key?(record_type(name))
      end
    end

    def record_type(name) = "#{namespace}.#{name}"

    # Not a prefix strip: `::User` is another top-level class, so only these three spellings name the record.
    def record_name(type)
      @record_decls.each_key do |name|
        return name if [name, "#{@module_name}::#{name}", "::#{@module_name}::#{name}"].include?(type)
      end
      nil
    end

    # Not the type of the built receiver: the checks for built-in calls run before it is built, so this reads the receiver's form.
    def record_receiver(node, env)
      case node
      when Ast::LocalVariableReadNode
        type = env[node.name]
        type.is_a?(String) ? @records[type] : nil
      when Ast::ParenthesesNode
        node.body.is_a?(Ast::StatementsNode) && node.body.body.size == 1 ? record_receiver(node.body.body.first, env) : nil
      when Ast::IfNode, Ast::UnlessNode
        last = node.statements&.body&.last
        last ? record_receiver(last, env) : nil
      when Ast::CaseNode
        last = node.else_clause&.statements&.body&.last
        last ? record_receiver(last, env) : nil
      when Ast::CallNode
        return record_receiver(node.receiver, env) if node.name == :with && node.receiver
        return @records[record_type(node.receiver.name.to_s)] if node.name == :new && node.receiver.is_a?(Ast::ConstantReadNode)
        return nil unless !node.receiver || (@module_name && node.receiver.is_a?(Ast::SelfNode))
        result = @annotations[node.name]&.last
        result.is_a?(String) ? @records[result] : nil
      end
    end

    def record_field(n, left, record, args, env)
      return record_with(n, left, record, args, env) if n.name == :with
      return record_equality(n, left, record, args, env) if %i[== !=].include?(n.name)
      field = n.name.to_s
      fail_at(n, "unsupported record operation #{n.name}") unless args.empty? && !n.block && record.fields.key?(field)
      ["(#{left}.«#{field}»)", record.fields[field]]
    end

    # Not both forms at once: Ruby's Data accepts positional or keyword arguments, never a mix.
    def record_new(n, args, env)
      name = n.receiver.name.to_s
      record = @records.fetch(record_type(name)) { fail_at(n, "record #{name} needs `class #{name} < Data` in the RBS file") }
      fail_at(n, "unsupported block") if n.block
      keywords = args.size == 1 && args.first.type == "keyword_hash_node"
      fail_at(n, "expected positional or keyword arguments, not both") if !keywords && args.any? { |a| a.type == "keyword_hash_node" }
      values = keywords ? keyword_values(args.first, record) : args
      fail_at(n, "expected #{record.fields.size} arguments for #{name}") unless values.size == record.fields.size
      codes = []
      values.zip(record.fields.values) { |value, type| codes << expect(value, env, type) }
      ["(#{record_type(name)}.mk #{codes.join(" ")})", record_type(name)]
    end

    # Not Ruby's `with` without arguments or with positional ones: it returns self or raises.
    def record_with(n, left, record, args, env)
      fail_at(n, "with takes keyword arguments") unless args.size == 1 && args.first.type == "keyword_hash_node" && !n.block
      given = keyword_pairs(args.first, record)
      updates = []
      record.fields.each { |field, type| updates << "«#{field}» := #{expect(given[field], env, type)}" if given.key?(field) }
      fail_at(n, "with needs at least one field") if updates.empty?
      ["({ #{left} with #{updates.join(", ")} })", record_type(record.name)]
    end

    # Not Data#eql? or equal?: only `==`, which compares the fields.
    def record_equality(n, left, record, args, env)
      fail_at(n, "unsupported record operation #{n.name}") unless args.size == 1 && !n.block
      right = expression(args.first, env)
      # Not a type error: nil or a record? beside a record is Option equality, the same both ways round.
      if right.last == NIL || record_option?(right.last)
        want = "Option #{record_type(record.name)}"
        return ["(#{coerce(n, [left, record_type(record.name)], want)} #{n.name} #{coerce(n, right, want)})", BOOL]
      end
      same = "(decide (#{left} = #{coerce(args.first, right, record_type(record.name))}))"
      [n.name == :== ? same : "(!#{same})", BOOL]
    end

    def keyword_values(hash, record)
      given = keyword_pairs(hash, record)
      missing = record.fields.keys.reject { |field| given.key?(field) }
      fail_at(hash, "missing field #{missing.first}") unless missing.empty?
      # Not in written order: the result follows the declared field order, and every value is pure.
      record.fields.keys.map { |field| given[field] }
    end

    def keyword_pairs(hash, record)
      given = {}
      hash.elements.each do |pair|
        fail_at(pair, "expected a field: value pair") unless pair.is_a?(Ast::AssocNode) && pair.key.type == "symbol_node"
        field = pair.key.unescaped
        fail_at(pair, "unknown field #{field}") unless record.fields.key?(field)
        fail_at(pair, "duplicate field #{field}") if given.key?(field)
        given[field] = pair.value
      end
      given
    end

    RECORD_BLOCKS = %i[sum map collect select filter find_all reject count all? any? none? find detect min_by max_by].freeze

    # Not a list of options: only `Record?` is nullable, and the text must name a declared record.
    def record_option_of(type)
      return nil unless type.is_a?(String) && type.start_with?("Option ")
      inner = type.delete_prefix("Option ")
      @records.key?(inner) ? inner : nil
    end

    def record_option?(type) = !record_option_of(type).nil?

    # Not in EQUATABLE: a record is declared by the program, so its types are known only per compile.
    def record_types = @records.keys.flat_map { |name| [name, "Option #{name}", "List #{name}"] }

    # Not Inhabited: a record has no default, so a narrowed read builds one from zero, empty and false fields.
    # It is never read: the nil check has shown the value present.
    def record_default(type)
      parts = @records.fetch(type).fields.values.map { |field| { INT => "(0 : Int)", STRING => '""', BOOL => "false" }.fetch(field) }
      "(#{type}.mk #{parts.join(" ")})"
    end

    # Not a general list: only a list whose element is a declared record, so the text must name one.
    def record_list_element(type)
      return nil unless type.is_a?(String) && type.start_with?("List ")
      element = type.delete_prefix("List ")
      @records.key?(element) ? element : nil
    end

    def record_list?(type) = !record_list_element(type).nil?

    # Not a pair-style second parameter: a record is read by its fields, so the block takes one parameter.
    def record_block(n, list, type, env)
      fail_at(n, "expected sum, map, select, reject, count, all?, any?, none?, find, detect, min_by or max_by on an array of records") unless RECORD_BLOCKS.include?(n.name)
      fail_at(n, "expected no arguments") unless (n.arguments&.arguments || []).empty?
      element = record_list_element(type)
      param = counted_param(n.block)
      fail_at(n.block, "expected one explicit block parameter") unless param
      body = n.block.body
      fail_at(n.block, "expected a single block expression") unless body.is_a?(Ast::StatementsNode) && body.body.size == 1
      item = body.body.first
      scope = env.merge(param => element)
      fun = ->(code) { "(fun (#{local(param)} : #{element}) => #{code})" }
      return record_map(n, list, item, scope, fun, param) if %i[map collect].include?(n.name)
      if %i[min_by max_by].include?(n.name)
        key, key_type = extreme_key(item, scope, bind_names: [param])
        return extreme_fold(n, list, element, fun.call(key), key_type)
      end
      if n.name == :sum
        return ["(List.sum (#{list}.map #{fun.call(forgetting([param]) { expect(item, scope, INT) })}))", INT]
      end
      test = forgetting([param]) { expect(item, scope, BOOL) }
      kept = "(#{list}.filter #{fun.call(n.name == :reject ? "(!#{test})" : test)})"
      case n.name
      when :count then ["(Int.ofNat (List.length #{kept}))", INT]
      when :find, :detect then ["(#{list}.find? #{fun.call(test)})", "Option #{element}"]
      when :all? then ["(#{list}.all #{fun.call(test)})", BOOL]
      when :any? then ["(#{list}.any #{fun.call(test)})", BOOL]
      when :none? then ["(!(#{list}.any #{fun.call(test)}))", BOOL]
      else [kept, type]
      end
    end

    # Not a pair or a nested list: a map block yields integers, strings or records.
    def record_map(n, list, item, scope, fun, param)
      code, result = forgetting([param]) { expression(item, scope) }
      result = resolved(result)
      fail_at(n, "expected an Integer, String or record block result") unless [INT, STRING].include?(result) || @records.key?(result)
      mapped = result == STRING ? STRINGS : "List #{result}"
      mapped = INTS if result == INT
      ["(#{list}.map #{fun.call(code)})", mapped]
    end

    # Not []: an index needs the guards of integer arrays, which a record list does not take yet.
    def record_list_call(n, left, type, args, env)
      case n.name
      when :first, :last
        return record_end(n, left, record_list_element(type)) if args.empty?
      when :size, :length then return ["(Int.ofNat (List.length #{left}))", INT] if args.empty?
      when :empty? then return ["(List.isEmpty #{left})", BOOL] if args.empty?
      when :any? then return ["(!(List.isEmpty #{left}))", BOOL] if args.empty?
      when :==, :!=
        if args.one?
          same = "(decide (#{left} = #{expect(args.first, env, type)}))"
          return [n.name == :== ? same : "(!#{same})", BOOL]
        end
      end
      fail_at(n, "unsupported array of records operation #{n.name}")
    end

    # Not a guard error: Ruby's nil maps to none, as for integers. A proved-nonempty list reads the element itself.
    def record_end(n, left, element)
      first = n.name == :first
      return ["(#{first ? "List.head?" : "List.getLast?"} #{left})", "Option #{element}"] unless proved_nonempty?(n.receiver)
      ["(#{first ? "List.headD" : "List.getLastD"} #{left} #{record_default(element)})", element]
    end

    def record_structure(record)
      lines = record.fields.map { |field, type| "  «#{field}» : #{type}" }
      "structure #{record.name} where\n#{lines.join("\n")}\nderiving DecidableEq"
    end
  end
end
