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
        decl["members"].each { |member| add_signature(member) }
      end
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
      TYPES.fetch(type.gsub("[ ", "[").gsub(" ]", "]")) { raise Error, "#{loc}: unsupported RBS type #{type}" }
    end
  end
end
