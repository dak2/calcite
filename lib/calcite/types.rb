class Calcite
  # A type is its Lean text. Not a class: Spinel compiles this core, and a string compares and prints as it is.
  INT = "Int".freeze
  BOOL = "Bool".freeze
  STRING = "String".freeze
  INTS = "List #{INT}".freeze
  OPTION = "Option #{INT}".freeze
  # Not in TYPES: a table cannot be a parameter or a result.
  # Not a Lean string: a table is not an Array, though Lean prints both alike. See lean_text.
  TABLE = "Table".freeze
  # Not in DOMAIN: inference never guesses a pair. A signature must say so.
  PAIR = "#{INT} × #{INT}".freeze # Not pair_of: the helpers live in Types, below.
  # Not in DOMAIN: inference never guesses it. A signature, or a map block that builds pairs, says so.
  PAIRS = "List (#{PAIR})".freeze
  # Not a stored value: a local or result is rejected, so it is only consumed or compared in place.
  PARTITION = "#{INTS} × #{INTS}".freeze
  # Not in DOMAIN: inference never guesses an array of strings. A signature or a string literal says so.
  STRINGS = "List #{STRING}".freeze
  NIL = "Nil".freeze
  NULLABLE = [OPTION, NIL].freeze
  # Not in NULLABLE: an integer and a pair meet nil as different Options.
  PAIR_OPTION = "Option (#{PAIR})".freeze
  TYPES = { "Integer" => INT, "bool" => BOOL, "String" => STRING, "Array[Integer]" => INTS,
            "Integer?" => OPTION, "[Integer, Integer]" => PAIR, "Array[[Integer, Integer]]" => PAIRS,
            "[Integer, Integer]?" => PAIR_OPTION, "Array[String]" => STRINGS }.freeze
  # Not OPTION: inference never guesses a nullable type. A signature must say so.
  DOMAIN = TYPES.values - [OPTION, PAIR, PAIRS, PAIR_OPTION, STRINGS]
  # Not only TYPES: a partition or a table has no signature type but still joins its own kind.
  EQUATABLE = (TYPES.values + [PARTITION, TABLE]).freeze
  # Not a lookup by prefix: only these arrays have elements the compiler can read back.
  ELEMENTS = { INTS => INT, STRINGS => STRING, PAIRS => PAIR }.freeze
  # Not a default that shows: a guard has proved the index within the list, so these are never read.
  ELEMENT_DEFAULTS = { INT => "0", PAIR => "(0, 0)", STRING => '""' }.freeze
  LISTS = { INT => INTS, STRING => STRINGS, PAIR => PAIRS }.freeze

  module Types
    private

    # Not a parser: a pair is exactly `Int` or `String` twice, so partitions and nested lists never match.
    def pair_parts(type)
      return nil unless type.is_a?(String) && type.include?(" × ")

      parts = type.split(" × ", 2)
      parts if parts.all? { |part| [INT, STRING].include?(part) }
    end

    def pair_of(left, right) = "#{left} × #{right}"

    def pairs_of(pair) = "List (#{pair})"

    def option_of(pair) = "Option (#{pair})"

    def pair_list?(type) = type.is_a?(String) && type.start_with?("List (") && type.end_with?(")") && !pair_parts(type[6..-2]).nil?

    def pair_default(pair) = "(#{pair_parts(pair).map { |part| ELEMENT_DEFAULTS.fetch(part) }.join(", ")})"

    def element_type(list) = ELEMENTS[list] || (pair_list?(list) ? list[6..-2] : nil)

    def list_of(element) = LISTS[element] || (pair_parts(element) ? pairs_of(element) : nil)

    # Not the tag itself: only a table has a tag that is not its Lean type.
    def lean_text(type) = type == TABLE ? PAIRS : type

    def empty_list(list) = "([] : #{list})"

    def list_literal(items, list) = "([#{items.join(", ")}] : #{list})"
  end
end
