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
  PAIR = "#{INT} × #{INT}".freeze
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
  # Not TYPES minus the rest: a new signature type would widen what inference may guess.
  DOMAIN = [INT, BOOL, STRING, INTS].freeze
  # Not only TYPES: a partition or a table has no signature type but still joins its own kind.
  EQUATABLE = (TYPES.values + [PARTITION, TABLE]).freeze
  # Not a lookup by prefix: only these arrays have elements the compiler can read back.
  ELEMENTS = { INTS => INT, STRINGS => STRING, PAIRS => PAIR }.freeze
  # Not a default that shows: a guard has proved the index within the list, so these are never read.
  ELEMENT_DEFAULTS = { INT => "0", PAIR => "(0, 0)", STRING => '""' }.freeze
  LISTS = { INT => INTS, STRING => STRINGS, PAIR => PAIRS }.freeze

  # Not parsed from text: the pairs are listed once, and a lookup of anything else, such as a partition or a nested list, is nil.
  STRING_INT_PAIR = "#{STRING} × #{INT}".freeze
  STRING_PAIR = "#{STRING} × #{STRING}".freeze
  PAIR_PARTS = { PAIR => [INT, INT].freeze, STRING_INT_PAIR => [STRING, INT].freeze, STRING_PAIR => [STRING, STRING].freeze }.freeze
  PAIR_LISTS = { PAIR => PAIRS, STRING_INT_PAIR => "List (#{STRING_INT_PAIR})".freeze, STRING_PAIR => "List (#{STRING_PAIR})".freeze }.freeze
  PAIR_ELEMENTS = { PAIRS => PAIR, PAIR_LISTS[STRING_INT_PAIR] => STRING_INT_PAIR, PAIR_LISTS[STRING_PAIR] => STRING_PAIR }.freeze

  module Types
    private

    def pair_parts(type) = PAIR_PARTS[type]

    def option_of(pair) = "Option (#{pair})"

    def pair_list?(type) = PAIR_ELEMENTS.key?(type)

    def pair_default(pair) = "(#{pair_parts(pair).map { |part| ELEMENT_DEFAULTS.fetch(part) }.join(", ")})"

    def element_type(list) = ELEMENTS[list] || PAIR_ELEMENTS[list]

    def list_of(element) = LISTS[element] || PAIR_LISTS[element]

    # Not the tag itself: only a table has a tag that is not its Lean type.
    def lean_text(type) = type == TABLE ? PAIRS : type

    def empty_list(list) = "([] : #{list})"

    def list_literal(items, list) = "([#{items.join(", ")}] : #{list})"
  end
end
