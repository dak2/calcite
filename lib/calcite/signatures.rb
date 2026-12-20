class Calcite
  module Signatures
    private

    def read_rbs(source)
      require "rbs"
      _, _, declarations = RBS::Parser.parse_signature(source)
      declarations.each do |decl|
        owner = @module_name || :Object
        kind = @module_name ? RBS::AST::Declarations::Module : RBS::AST::Declarations::Class
        unless decl.is_a?(kind) && decl.name.to_s == owner.to_s && decl.type_params.empty?
          raise Error, "#{decl.location}: expected RBS declarations for #{owner}"
        end
        decl.members.each { |member| add_signature(member) }
      end
    rescue LoadError
      raise Error, "install the rbs gem to use --rbs"
    rescue RBS::ParsingError => e
      raise Error, e.message
    end

    def add_signature(member)
      kind = @module_name ? :singleton : :instance
      unless member.is_a?(RBS::AST::Members::MethodDefinition) && member.kind == kind &&
             member.overloads.size == 1 && !member.overloading?
        raise Error, "#{member.location}: expected one #{kind} method signature"
      end
      name = member.name
      raise Error, "#{member.location}: unknown method #{name}" unless @pending.key?(name)
      raise Error, "#{member.location}: duplicate signature for #{name}" if @annotations[name]

      method = member.overloads.first.method_type
      fn = method.type
      unless method.type_params.empty? && !method.block && fn.is_a?(RBS::Types::Function) &&
             fn.optional_positionals.empty? && !fn.rest_positionals &&
             fn.trailing_positionals.empty? && !fn.has_keyword?
        raise Error, "#{member.location}: expected required positional parameters"
      end
      args = fn.required_positionals.map { |param| lean_type(param.type) }
      @annotations[name] = [args, lean_type(fn.return_type)]
    end

    def lean_type(type)
      TYPES.fetch(type.to_s) { raise Error, "#{type.location}: unsupported RBS type #{type}" }
    end
  end
end
