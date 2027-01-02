class Calcite
  module Signatures
    private

    def read_rbs(decls)
      raise Error, decls["error"] if decls.is_a?(Hash)
      decls.each do |decl|
        owner = (@module_name || :Object).to_s
        kind = @module_name ? "module" : "class"
        unless decl["kind"] == kind && decl["name"] == owner && !decl["generic"]
          raise Error, "#{decl["loc"]}: expected RBS declarations for #{owner}"
        end
      end
      # Not in one pass: a signature may name a record declared after it.
      records, methods = decls.flat_map { |decl| decl["members"] }.partition { |member| member["record"] }
      records.each { |member| add_record(member) }
      methods.each { |member| add_signature(member) }
    end

    def add_signature(member)
      kind = @module_name ? "singleton" : "instance"
      unless member["method"] && member["kind"] == kind && member["overloads"] == 1 && !member["overloading"]
        raise Error, "#{member["loc"]}: expected one #{kind} method signature"
      end
      name = member["name"].to_sym
      raise Error, "#{member["loc"]}: unknown method #{name}" unless @pending.key?(name)
      raise Error, "#{member["loc"]}: duplicate signature for #{name}" if @annotations[name]
      raise Error, "#{member["loc"]}: expected required positional parameters" unless member["simple"]

      args = member["args"].map { |type, loc| lean_type(type, loc) }
      @annotations[name] = [args, lean_type(*member["ret"])]
    end

    def lean_type(type, loc)
      # Not the raw name: RBS prints a tuple as `[ Integer, Integer ]`.
      text = type.gsub("[ ", "[").gsub(" ]", "]")
      TYPES.fetch(text) do
        # Not a nested array: only `Array[Record]` is a list of records.
        listed = text.start_with?("Array[") && text.end_with?("]")
        optional = !listed && text.end_with?("?")
        name = record_name(listed ? text[6...-1] : text.chomp("?"))
        raise Error, "#{loc}: unsupported RBS type #{type}" unless name && @records.key?(record_type(name))
        return "List #{record_type(name)}" if listed
        optional ? "Option #{record_type(name)}" : record_type(name)
      end
    end
  end
end
