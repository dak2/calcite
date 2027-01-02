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
  # Not in NULLABLE: a String and nil meet as Option String, an integer and nil as Option Int.
  STRING_OPTION = "Option #{STRING}".freeze
  NULLABLE = [OPTION, NIL].freeze
  # Not in NULLABLE: an integer and a pair meet nil as different Options.
  PAIR_OPTION = "Option (#{PAIR})".freeze
  # Not an Int × String: only a name with a number, or two strings, are signature types besides the integer pair.
  STRING_INT_PAIR = "#{STRING} × #{INT}".freeze
  STRING_INT_PAIRS = "List (#{STRING_INT_PAIR})".freeze
  STRING_INT_OPTION = "Option (#{STRING_INT_PAIR})".freeze
  STRING_PAIR = "#{STRING} × #{STRING}".freeze
  STRING_PAIRS = "List (#{STRING_PAIR})".freeze
  STRING_PAIR_OPTION = "Option (#{STRING_PAIR})".freeze
  # Not in DOMAIN: inference never guesses a Hash. Only a signature says so, and it is only read, so Lean's iteration order never shows.
  HASH = "Std.HashMap #{INT} #{INT}".freeze
  # Not a Hash of any key and value: a key is an Integer or a String, whose Lean equality is Ruby's eql?, and so is a value.
  STRING_HASH = "Std.HashMap #{STRING} #{INT}".freeze
  NAME_HASH = "Std.HashMap #{STRING} #{STRING}".freeze
  NUMBER_NAME_HASH = "Std.HashMap #{INT} #{STRING}".freeze
  HASH_PARTS = { HASH => [INT, INT].freeze, STRING_HASH => [STRING, INT].freeze, NAME_HASH => [STRING, STRING].freeze,
                 NUMBER_NAME_HASH => [INT, STRING].freeze }.freeze
  TYPES = { "Integer" => INT, "Hash[Integer, Integer]" => HASH, "Hash[String, Integer]" => STRING_HASH, "Hash[String, String]" => NAME_HASH,
            "Hash[Integer, String]" => NUMBER_NAME_HASH, "bool" => BOOL, "String" => STRING, "Array[Integer]" => INTS,
            "Integer?" => OPTION, "String?" => STRING_OPTION, "[Integer, Integer]" => PAIR, "Array[[Integer, Integer]]" => PAIRS,
            "[Integer, Integer]?" => PAIR_OPTION, "Array[String]" => STRINGS,
            "[String, Integer]" => STRING_INT_PAIR, "Array[[String, Integer]]" => STRING_INT_PAIRS,
            "[String, Integer]?" => STRING_INT_OPTION,
            "[String, String]" => STRING_PAIR, "Array[[String, String]]" => STRING_PAIRS, "[String, String]?" => STRING_PAIR_OPTION }.freeze
  # Not STRING_OPTION: inference never guesses a nullable type.
  # Not OPTION: inference never guesses a nullable type. A signature must say so.
  # Not TYPES minus the rest: a new signature type would widen what inference may guess.
  DOMAIN = [INT, BOOL, STRING, INTS].freeze
  # Not only TYPES: a partition or a table has no signature type but still joins its own kind.
  EQUATABLE = (TYPES.values + [PARTITION, TABLE]).freeze
  # Not a lookup by prefix: only these arrays have elements the compiler can read back.
  ELEMENTS = { INTS => INT, STRINGS => STRING, PAIRS => PAIR }.freeze
  # Not a default that shows: a guard has proved the index within the list, so these are never read.
  ELEMENT_DEFAULTS = { INT => "0".freeze, PAIR => "(0, 0)".freeze, STRING => '""'.freeze }.freeze
  LISTS = { INT => INTS, STRING => STRINGS, PAIR => PAIRS }.freeze

  # Not parsed from text: the pairs are listed once, here. pair_parts answers nil and pair_list? false for anything else, such as a partition or a nested list; option_of and pair_default raise on an unknown pair.
  # Not Int × String yet: no operation needs it.
  PairInfo = Data.define(:parts, :list, :option, :default)
  PAIR_INFO = {
    PAIR => PairInfo.new([INT, INT].freeze, PAIRS, PAIR_OPTION, "(0, 0)".freeze),
    STRING_INT_PAIR => PairInfo.new([STRING, INT].freeze, STRING_INT_PAIRS, STRING_INT_OPTION, '("", 0)'.freeze),
    STRING_PAIR => PairInfo.new([STRING, STRING].freeze, STRING_PAIRS, STRING_PAIR_OPTION, '("", "")'.freeze)
  }.freeze

  module Types
    private

    def pair_parts(type) = PAIR_INFO[type]&.parts

    # Not a prefix test: only the listed hashes are types, and the key and value come from the one table.
    def hash_type?(type) = HASH_PARTS.key?(type)

    def option_of(pair) = PAIR_INFO.fetch(pair).option

    def pair_default(pair) = PAIR_INFO.fetch(pair).default

    # Not a second table: the pair of an option type is found in the one registry too.
    def pair_of_option(option) = PAIR_INFO.keys.find { |pair| PAIR_INFO[pair].option == option }

    def pair_option?(type) = !pair_of_option(type).nil?

    # Not a second table: the pair of a list type is found in the one registry.
    def pair_of_list(list) = PAIR_INFO.keys.find { |pair| PAIR_INFO[pair].list == list }

    def pair_list?(type) = !pair_of_list(type).nil?

    def element_type(list) = ELEMENTS[list] || pair_of_list(list)

    def list_of(element) = LISTS[element] || PAIR_INFO[element]&.list

    # Not the tag itself: only a table has a tag that is not its Lean type.
    def lean_text(type) = type == TABLE ? PAIRS : type

    def empty_list(list) = "([] : #{list})"

    def list_literal(items, list) = "([#{items.join(", ")}] : #{list})"
  end
end
