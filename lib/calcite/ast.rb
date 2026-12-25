class Calcite
  # Not Prism nodes: a Spinel binary cannot load Prism.
  module Ast
    SYMBOL_FIELDS = %w[name binary_operator].freeze

    class Node
      attr_reader :line, :column, :fields

      def initialize(_kind, line, column, fields)
        @line = line
        @column = column
        @fields = fields
      end

      def type = @fields["type"]
      def name = @fields["name"]
      def receiver = @fields["receiver"]
      def arguments = @fields["arguments"]
      def block = @fields["block"]
      def body = @fields["body"]
      def statements = @fields["statements"]
      def predicate = @fields["predicate"]
      def subsequent = @fields["subsequent"]
      def else_clause = @fields["else_clause"]
      def value = @fields["value"]
      def key = @fields["key"]
      def left = @fields["left"]
      def right = @fields["right"]
      def conditions = @fields["conditions"]
      def elements = @fields["elements"]
      def lefts = @fields["lefts"]
      def rights = @fields["rights"]
      def rest = @fields["rest"]
      def parts = @fields["parts"]
      def parameters = @fields["parameters"]
      def requireds = @fields["requireds"]
      def locals = @fields["locals"]
      def constant_path = @fields["constant_path"]
      def unescaped = @fields["unescaped"]
      def binary_operator = @fields["binary_operator"]
      def begin_modifier? = @fields["begin_modifier"] == true
      def valid_text? = @fields["valid_text"] == true
      def exclude_end? = @fields["exclude_end"] == true
      def safe_navigation? = @fields["safe_navigation"] == true

      def children
        found = []
        @fields.each_value do |v|
          if v.is_a?(Node)
            found << v
          elsif v.is_a?(Array)
            v.each { |item| found << item if item.is_a?(Node) }
          end
        end
        found
      end
    end

    class DefNode < Node; end
    class SelfNode < Node; end
    class ModuleNode < Node; end
    class ConstantReadNode < Node; end
    class ConstantWriteNode < Node; end
    class StatementsNode < Node; end
    class IntegerNode < Node; end
    class StringNode < Node; end
    class InterpolatedStringNode < Node; end
    class EmbeddedStatementsNode < Node; end
    class ArrayNode < Node; end
    class HashNode < Node; end
    class AssocNode < Node; end
    class NilNode < Node; end
    class TrueNode < Node; end
    class FalseNode < Node; end
    class RequiredParameterNode < Node; end
    class BlockParametersNode < Node; end
    class BlockNode < Node; end
    class CallNode < Node; end
    class WhileNode < Node; end
    class LocalVariableReadNode < Node; end
    class LocalVariableWriteNode < Node; end
    class LocalVariableOperatorWriteNode < Node; end
    class LocalVariableTargetNode < Node; end
    class MultiWriteNode < Node; end
    class ReturnNode < Node; end
    class IfNode < Node; end
    class UnlessNode < Node; end
    class ElseNode < Node; end
    class AndNode < Node; end
    class OrNode < Node; end
    class ParenthesesNode < Node; end
    class CaseNode < Node; end
    class RangeNode < Node; end

    # Not const_get: Spinel resolves classes at compile time.
    def self.build(type, line, column, fields)
      case type
      when "DefNode" then DefNode.new(type, line, column, fields)
      when "SelfNode" then SelfNode.new(type, line, column, fields)
      when "ModuleNode" then ModuleNode.new(type, line, column, fields)
      when "ConstantReadNode" then ConstantReadNode.new(type, line, column, fields)
      when "ConstantWriteNode" then ConstantWriteNode.new(type, line, column, fields)
      when "StatementsNode" then StatementsNode.new(type, line, column, fields)
      when "IntegerNode" then IntegerNode.new(type, line, column, fields)
      when "StringNode" then StringNode.new(type, line, column, fields)
      when "InterpolatedStringNode" then InterpolatedStringNode.new(type, line, column, fields)
      when "EmbeddedStatementsNode" then EmbeddedStatementsNode.new(type, line, column, fields)
      when "ArrayNode" then ArrayNode.new(type, line, column, fields)
      when "HashNode" then HashNode.new(type, line, column, fields)
      when "AssocNode" then AssocNode.new(type, line, column, fields)
      when "NilNode" then NilNode.new(type, line, column, fields)
      when "TrueNode" then TrueNode.new(type, line, column, fields)
      when "FalseNode" then FalseNode.new(type, line, column, fields)
      when "RequiredParameterNode" then RequiredParameterNode.new(type, line, column, fields)
      when "BlockParametersNode" then BlockParametersNode.new(type, line, column, fields)
      when "BlockNode" then BlockNode.new(type, line, column, fields)
      when "CallNode" then CallNode.new(type, line, column, fields)
      when "WhileNode" then WhileNode.new(type, line, column, fields)
      when "LocalVariableReadNode" then LocalVariableReadNode.new(type, line, column, fields)
      when "LocalVariableWriteNode" then LocalVariableWriteNode.new(type, line, column, fields)
      when "LocalVariableOperatorWriteNode" then LocalVariableOperatorWriteNode.new(type, line, column, fields)
      when "LocalVariableTargetNode" then LocalVariableTargetNode.new(type, line, column, fields)
      when "MultiWriteNode" then MultiWriteNode.new(type, line, column, fields)
      when "ReturnNode" then ReturnNode.new(type, line, column, fields)
      when "IfNode" then IfNode.new(type, line, column, fields)
      when "UnlessNode" then UnlessNode.new(type, line, column, fields)
      when "ElseNode" then ElseNode.new(type, line, column, fields)
      when "AndNode" then AndNode.new(type, line, column, fields)
      when "OrNode" then OrNode.new(type, line, column, fields)
      when "ParenthesesNode" then ParenthesesNode.new(type, line, column, fields)
      when "CaseNode" then CaseNode.new(type, line, column, fields)
      when "RangeNode" then RangeNode.new(type, line, column, fields)
      else Node.new(type, line, column, fields)
      end
    end

    Input = Struct.new(:error, :comments, :tree, :rbs)

    def self.decode_input(data)
      built = []
      data["nodes"].each do |raw|
        fields = {}
        raw["f"].each do |key, value|
          fields[key] = SYMBOL_FIELDS.include?(key) && value.is_a?(String) ? value.to_sym : resolve(value, built)
        end
        built << build(raw["t"], raw["l"], raw["c"], fields)
      end
      root = data["root"]
      Input.new(data["error"], data["comments"], root && built[root], data["rbs"])
    end

    def self.resolve(value, built)
      if value.is_a?(Hash)
        built[value["r"]]
      elsif value.is_a?(Array)
        value.map { |item| resolve(item, built) }
      else
        value
      end
    end
  end
end
