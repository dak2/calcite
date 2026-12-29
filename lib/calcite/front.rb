require "json"
require "prism"
require_relative "ast"

class Calcite
  # Not in the core: Prism and RBS are unavailable to Spinel binaries.
  module Front
    SKIPPED = %w[location flags].freeze

    def self.input(source, rbs = nil)
      parsed = Prism.parse(source)
      error = parsed.errors.first
      nodes = []
      {
        "error" => error && { "l" => error.location.start_line, "c" => error.location.start_column, "m" => error.message },
        "comments" => parsed.comments.map { |c| [c.location.start_line, c.location.slice.strip] },
        "root" => error ? nil : node(parsed.value.statements, nodes),
        "nodes" => nodes,
        "rbs" => rbs && signatures(rbs)
      }
    end

    # Not a nested tree: JSON parsers cap nesting (100), and long `a + b + ...`
    # chains are deep. Children come first, so a reader can build in one pass.
    def self.node(n, nodes)
      fields = n.deconstruct_keys(nil).reject { |key, _| SKIPPED.include?(key.to_s) || key.to_s.end_with?("_loc") }
      fields = fields.to_h { |key, value| [key.to_s, value(value, nodes)] }
      # Not generic flags: only these are read.
      %i[begin_modifier? safe_navigation? exclude_end?].each do |flag|
        fields[flag.to_s.delete("?")] = n.public_send(flag) if n.respond_to?(flag)
      end
      fields["type"] = n.type.to_s
      if n.is_a?(Prism::StringNode)
        text = n.unescaped
        # Not raw bytes: JSON cannot carry invalid UTF-8, so the core gets a verdict.
        valid = text.ascii_only? || (text.encoding == Encoding::UTF_8 && text.valid_encoding?)
        fields["valid_text"] = valid
        fields["unescaped"] = valid ? text : ""
      end
      nodes << { "t" => n.class.name.delete_prefix("Prism::"), "l" => n.location.start_line,
                 "c" => n.location.start_column, "f" => fields }
      nodes.size - 1
    end

    def self.value(v, nodes)
      case v
      when Prism::Node then { "r" => node(v, nodes) }
      when Array then v.map { |item| value(item, nodes) }
      when Symbol then v.to_s
      when String, Integer, true, false, nil then v
      else v.to_s
      end
    end

    def self.signatures(source)
      require "rbs"
      _, directives, declarations = RBS::Parser.parse_signature(source)
      return { "error" => "RBS `use` directives are unsupported" } unless directives.empty?
      declarations.map { |decl| declaration(decl) }
    rescue LoadError
      { "error" => "install the rbs gem to use --rbs" }
    rescue RBS::ParsingError => e
      { "error" => e.message }
    end

    def self.declaration(decl)
      named = decl.is_a?(RBS::AST::Declarations::Class) || decl.is_a?(RBS::AST::Declarations::Module)
      {
        "loc" => decl.location.to_s,
        "kind" => if decl.is_a?(RBS::AST::Declarations::Module)
                    "module"
                  else
                    (named ? "class" : "other")
                  end,
        "name" => named ? decl.name.to_s : "",
        "generic" => named && !decl.type_params.empty?,
        "members" => named ? decl.members.map { |member| member(member) } : []
      }
    end

    def self.member(member)
      return record(member) if member.is_a?(RBS::AST::Declarations::Class)
      return { "loc" => member.location.to_s, "method" => false } unless member.is_a?(RBS::AST::Members::MethodDefinition)
      record = { "loc" => member.location.to_s, "method" => true, "kind" => member.kind.to_s,
                 "name" => member.name.to_s, "overloads" => member.overloads.size, "overloading" => member.overloading? }
      method = member.overloads.first&.method_type
      fn = method&.type
      simple = method && method.type_params.empty? && !method.block && fn.is_a?(RBS::Types::Function) &&
               fn.optional_positionals.empty? && !fn.rest_positionals &&
               fn.trailing_positionals.empty? && !fn.has_keyword?
      record["simple"] = simple ? true : false
      if simple
        record["args"] = fn.required_positionals.map { |p| [p.type.to_s, p.type.location.to_s] }
        record["ret"] = [fn.return_type.to_s, fn.return_type.location.to_s]
      end
      record
    end

    def self.record(decl)
      # Not every reader: `attr_reader self.age` is a class method.
      attrs = decl.members.grep(RBS::AST::Members::AttrReader).select { |a| a.kind == :instance && [nil, :public].include?(a.visibility) }
      { "record" => true, "loc" => decl.location.to_s, "name" => decl.name.to_s, "generic" => !decl.type_params.empty?,
        "super" => decl.super_class && decl.super_class.args.empty? ? decl.super_class.name.to_s : "", "other" => decl.members.size - attrs.size,
        "attrs" => attrs.map { |a| [a.name.to_s, a.type.to_s, a.type.location.to_s] } }
    end

    def self.load(source, rbs: nil) = Ast.decode_input(JSON.parse(JSON.generate(input(source, rbs), max_nesting: false), max_nesting: false))
  end

  def self.from_source(source, rbs: nil) = new(Front.load(source, rbs: rbs))
end
