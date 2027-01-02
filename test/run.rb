require "tmpdir"
require "open3"
require_relative "../lib/calcite"
require_relative "../lib/calcite/front"
require_relative "invalid_inputs"
require_relative "signatures"
require_relative "records"
require_relative "hashes"

Dir.chdir(File.expand_path("..", __dir__))
def check(value, message)
  raise message unless value
end

inferred = Calcite.from_source(<<~RUBY).definitions
  # A helper can constrain its caller, or a caller can constrain its helper.
  def add(x, y)
    x + y
  end
  def total(items)
    add(items.sum, 10)
  end
  def greet(person)
    "Hello " + person
  end
RUBY

# Not parsed text: the pair registry lists exactly these pairs, and anything else is not a pair.
types = Calcite.allocate
pair_rows = { "Int × Int" => [%w[Int Int], "List (Int × Int)", "Option (Int × Int)", "(0, 0)"],
              "String × Int" => [%w[String Int], "List (String × Int)", "Option (String × Int)", '("", 0)'],
              "String × String" => [%w[String String], "List (String × String)", "Option (String × String)", '("", "")'] }
check(Calcite::PAIR_INFO.keys == pair_rows.keys, Calcite::PAIR_INFO.keys.inspect)
pair_rows.each do |pair, (parts, list, option, default)|
  check(types.send(:pair_parts, pair) == parts, pair)
  check(types.send(:list_of, pair) == list && types.send(:element_type, list) == pair, list)
  check(types.send(:pair_list?, list) && !types.send(:pair_list?, pair), list)
  check(types.send(:option_of, pair) == option && types.send(:pair_default, pair) == default, pair)
  check(default == "(#{parts.map { |part| Calcite::ELEMENT_DEFAULTS.fetch(part) }.join(", ")})", pair)
end
["Int × String", Calcite::PARTITION, Calcite::TABLE, "List (Int × Int)", "List Int", "Option (Int × Int)", " Int × Int", "Int × Int × Int", nil].each do |type|
  check(types.send(:pair_parts, type).nil?, type.inspect)
end
["List (Int × String)", "List (List Int × List Int)", "List (Int × Int) ", Calcite::TABLE, Calcite::PARTITION].each do |type|
  check(!types.send(:pair_list?, type) && types.send(:element_type, type).nil?, type)
end
check(Calcite::DOMAIN == ["Int", "Bool", "String", "List Int"], Calcite::DOMAIN.inspect)
check(Calcite::PAIR_INFO.frozen? && Calcite::PAIR_INFO.values.all? { |row| row.parts.frozen? && row.default.frozen? && row.list.frozen? }, "registry is frozen")
check(Calcite::ELEMENT_DEFAULTS.values.all?(&:frozen?), "element defaults are frozen")
check(Calcite::PAIR_INFO.values.all? { |row| row.option.frozen? }, "registry options are frozen")
check(Calcite::PAIR_INFO.keys.sort == pair_rows.keys.sort, "registry keys")
# Not an unseen default: the emitted guard default is the pair's own, as the proof of a guarded first and last needs.
{ ["Integer, Integer", "first", 0] => "List.headD v_ps (0, 0)", ["Integer, Integer", "last", 1] => "List.getLastD v_ps (0, 0)",
  ["String, Integer", "first", 1] => 'List.headD v_ps ("", 0)', ["String, Integer", "last", 1] => 'List.getLastD v_ps ("", 0)' }.each do |(pair, end_name, index), text|
  lean = Calcite.from_source("#: (Array[[#{pair}]]) -> Integer\ndef f(ps); ps.empty? ? 0 : ps.#{end_name}[#{index}]; end").definitions
  check(lean.include?(text), "#{pair} #{end_name}: #{lean}")
end
# Not a wider signature: a pair is an integer pair, a name with a number, or two strings, so an Int × String is rejected until an operation needs it.
["[Integer, String]", "Array[[Integer, String]]", "[Integer, String]?"].each do |type|
  Calcite.from_source("#: (#{type}) -> Integer\ndef f(p); 0; end")
  check(false, "#{type} was accepted")
rescue Calcite::Error => e
  check(e.message == "2:1: unknown argument type", "#{type}: #{e.message}")
end
named = "#: ([String, Integer]?) -> Integer\ndef f(p); p.nil? ? 0 : p[1]; end"
narrowed = Calcite.from_source(named).definitions
check(narrowed.include?("(if (Option.isNone v_p) then (0 : Int) else ((Option.getD v_p (\"\", 0))).2)"), narrowed)
# Not a new semantics: `<<` and `+=` on a string array are the rebinding `names = names + x`, so the Lean text is identical.
append_forms = ["r << x", "r += [x]", "r = r + [x]"].map do |stmt|
  Calcite.from_source("#: (Array[String], String) -> Array[String]\ndef f(a, x)\n  r = a + []\n  #{stmt}\n  r\nend\n").definitions
end
check(append_forms.uniq.size == 1 && append_forms.first.include?("(let v_r := (v_r ++ ([v_x] : List String)); v_r)"), append_forms.first)
joined_forms = ["r += a", "r = r + a"].map do |stmt|
  Calcite.from_source("#: (Array[String]) -> Array[String]\ndef f(a)\n  r = [\"s\"]\n  #{stmt}\n  r\nend\n").definitions
end
check(joined_forms.uniq.size == 1 && joined_forms.first.include?("(v_r ++ v_a)"), joined_forms.first)
looped = ["r << x", "r = r + [x]"].map do |stmt|
  Calcite.from_source("#: (String, Integer) -> Array[String]\ndef f(x, n)\n  r = []\n  n.times { #{stmt} }\n  r\nend\n").definitions
end
check(looped.uniq.size == 1, looped.first)
empty_plus = Calcite.from_source("#: (String) -> Array[String]\ndef f(x)\n  r = []\n  r += [x]\n  r\nend\n").definitions
check(empty_plus.include?("(v_r ++ ([v_x] : List String))"), empty_plus)
fresh_copy = Calcite.from_source("#: (Array[String], String) -> Array[String]\ndef f(a, x)\n  r = a.first(1)\n  r << x\n  r\nend\n").definitions
check(fresh_copy.include?("(v_r ++ ([v_x] : List String))"), fresh_copy)
int_forms = ["r << x", "r += [x]", "r = r + [x]"].map do |stmt|
  Calcite.from_source("#: (Array[Integer], Integer) -> Array[Integer]\ndef f(a, x)\n  r = a + []\n  #{stmt}\n  r\nend\n").definitions
end
check(int_forms.uniq.size == 1 && int_forms.first.include?("(let v_r := (v_r ++ ([v_x] : List Int)); v_r)"), int_forms.first)
open_ints = Calcite.from_source("def f(n)\n  r = []\n  r << n\n  r.sum\nend\n").definitions
check(open_ints.include?("(v_r ++ ([v_n] : List Int))"), open_ints)
begin
  Calcite.from_source("def f(n)\n  r = [n]\n  r << true\n  r\nend\n")
  check(false, "mixed element appended")
rescue Calcite::Error => e
  check(e.message.include?("expected Int, got Bool"), e.message)
end
open_form = Calcite.from_source("def f(n)\n  r = []\n  r << \"a\"\n  r.size + n\nend\n").definitions
check(open_form.include?("(v_r ++ ([\"a\"] : List String))"), open_form)
# Not a partial guard: every pair block, alias included, over either named zip needs the size guard, and compiles with it.
zip_kinds = { "names and numbers" => ["(Array[String], Array[Integer])", "ns.zip(xs)", "a", "a > 0", "a", "p[1]"],
              "two strings" => ["(Array[String], Array[String])", "ns.zip(xs)", "n.size + a.size", "n == a", "n.size", "p[1].size"] }
zip_kinds.each do |kind, (args, zip, number, test, key, projection)|
  zip_calls = { sum: "#{zip}.sum { |n, a| #{number} }", map: "#{zip}.map { |n, a| #{number} }.size", collect: "#{zip}.collect { |n, a| #{number} }.size",
                count: "#{zip}.count { |n, a| #{test} }", all: "#{zip}.all? { |n, a| #{test} } ? 1 : 0", any: "#{zip}.any? { |n, a| #{test} } ? 1 : 0",
                none: "#{zip}.none? { |n, a| #{test} } ? 1 : 0", select: "#{zip}.select { |n, a| #{test} }.size", filter: "#{zip}.filter { |n, a| #{test} }.size",
                find_all: "#{zip}.find_all { |n, a| #{test} }.size", reject: "#{zip}.reject { |n, a| #{test} }.size",
                find: "#{zip}.find { |n, a| #{test} }.nil? ? 0 : 1", detect: "#{zip}.detect { |n, a| #{test} }.nil? ? 0 : 1",
                min_by: "#{zip}.min_by { |n, a| #{key} }.nil? ? 0 : 1", max_by: "#{zip}.max_by { |n, a| #{key} }.nil? ? 0 : 1",
                projection: "#{zip}.sum { |p| #{projection} }", to_a: "#{zip}.to_a.size" }
  zip_calls.each do |name, call|
    head = "#: #{args} -> Integer\ndef f(ns, xs)\n"
    Calcite.from_source("#{head}  ns.size == xs.size ? #{call} : 0\nend\n")
    begin
      Calcite.from_source("#{head}  #{call}\nend\n")
      check(false, "#{kind} #{name} was accepted without its guard")
    rescue Calcite::Error => e
      check(e.message.include?("zip needs two array locals guarded"), "#{kind} #{name}: #{e.message}")
    end
  end
end
# Not a reordered or inverted block: each zipped block keeps its own operation, order, projection and tie rule.
zipped = "(List.zip v_ns v_xs)"
pair_fn = ->(body) { "(fun (pair : String × Int) => let v_n : String := pair.1; let v_a : Int := pair.2; #{body})" }
positive = "(decide (v_a > (0 : Int)))"
{ "ns.zip(xs).select { |n, a| a > 0 }.size" => "(Int.ofNat (List.length (#{zipped}.filter #{pair_fn.call(positive)})))",
  "ns.zip(xs).reject { |n, a| a > 0 }.size" => "(Int.ofNat (List.length (#{zipped}.filter #{pair_fn.call("(!#{positive})")})))",
  "ns.zip(xs).find { |n, a| a > 0 }.nil? ? 0 : 1" => "(if (Option.isNone (#{zipped}.find? #{pair_fn.call(positive)})) then (0 : Int) else (1 : Int))",
  "ns.zip(xs).detect { |n, a| a > 0 }.nil? ? 0 : 1" => "(if (Option.isNone (#{zipped}.find? #{pair_fn.call(positive)})) then (0 : Int) else (1 : Int))",
  "ns.zip(xs).map { |n, a| a + 1 }.sum" => "(List.sum (#{zipped}.map #{pair_fn.call("(v_a + (1 : Int))")}))",
  "ns.zip(xs).sum { |p| p[1] }" => "(List.sum (#{zipped}.map (fun (v_p : String × Int) => (v_p).2)))",
  "ns.zip(xs).count { |p| p[0].empty? }" => "(Int.ofNat (List.length (#{zipped}.filter (fun (v_p : String × Int) => (String.isEmpty (v_p).1)))))" }.each do |call, term|
  lean = Calcite.from_source("#: (Array[String], Array[Integer]) -> Integer\ndef f(ns, xs)\n  ns.size == xs.size ? #{call} : 0\nend\n").definitions
  check(lean.include?(" then #{term} else (0 : Int))"), "#{call}: #{lean}")
end
{ "min_by" => "<", "max_by" => ">" }.each do |call, compare|
  lean = Calcite.from_source("#: (Array[String], Array[Integer]) -> Integer\ndef f(ns, xs)\n  ns.size == xs.size ? ns.zip(xs).#{call} { |n, a| a }.nil? ? 0 : 1 : 0\nend\n").definitions
  check(lean.include?("then (m_item, m_next) else m_best") && lean.include?("(decide (m_next #{compare} m_best.2))") && lean.include?("match #{zipped} with"), lean)
  # Not an Int key only: a String key compares as Lean's String order, with the pair kept whole.
  lean = Calcite.from_source("#: (Array[String], Array[Integer]) -> Integer\ndef f(ns, xs)\n  ns.size == xs.size ? ns.zip(xs).#{call} { |n, a| n }.nil? ? 0 : 1 : 0\nend\n").definitions
  check(lean.include?("(m_best : (String × Int) × String)") && lean.include?("(decide (m_next #{compare} m_best.2))"), lean)
end
# Not option: true for a string guard: a loop test still proves the array nonempty, so first and last stay Strings there.
%w[first last].each do |end_call|
  lean = Calcite.from_source("#: (Array[String]) -> String\ndef f(xs)\n  n = 0\n  r = \"\"\n  while !xs.empty? && n < 1\n    r = xs.#{end_call}\n    n += 1\n  end\n  r\nend\n").definitions
  check(lean.include?("List.#{end_call == "first" ? "headD" : "getLastD"}") && !lean.include?("Option String"), lean)
end
# Not Option Int for a helper beside nil: a String? result makes the open helper result a string.
open_helper = Calcite.from_source("def identity(x)\n  x\nend\n\ndef f(x, b)\n  b ? identity(x) : nil\nend\n", rbs: "class Object\n  def f: (String, bool) -> String?\nend\n").definitions
check(open_helper.include?("(some (Rules.«identity» v_x))"), open_helper)
# Not an accident: a map block over names and numbers may build integer pairs, as a map over integers does, but never name and number pairs.
built = Calcite.from_source("def f(ns, xs)\n  ns.size == xs.size ? ns.zip(xs).map { |n, a| [a, a + 1] } : []\nend\n", rbs: "class Object\n  def f: (Array[String], Array[Integer]) -> Array[[Integer, Integer]]\nend\n").definitions
check(built.include?("(v_a, (v_a + (1 : Int)))") && built.include?("List (Int × Int)"), built)
begin
  Calcite.from_source("def f(ns, xs)\n  ns.size == xs.size ? ns.zip(xs).map { |n, a| [n, a] } : []\nend\n", rbs: "class Object\n  def f: (Array[String], Array[Integer]) -> Array[[String, Integer]]\nend\n")
  check(false, "a name and number pair was built")
rescue Calcite::Error => e
  check(e.message.include?("expected Int, got String"), e.message)
end
# Not Int × String: two strings zip into a String × String list, and its guarded ends default to two empty strings.
strings_zip = Calcite.from_source("#: (Array[String], Array[String]) -> Array[[String, String]]\ndef f(ns, ms)\n  ns.size == ms.size ? ns.zip(ms).to_a : []\nend\n").definitions
check(strings_zip.include?("(List.zip v_ns v_ms)") && strings_zip.include?("List (String × String)"), strings_zip)
string_ends = Calcite.from_source("#: (Array[[String, String]]) -> String\ndef f(ps)\n  ps.empty? ? \"\" : ps.last[1]\nend\n").definitions
check(string_ends.include?('List.getLastD v_ps ("", "")') && string_ends.include?(").2"), string_ends)
mixed_zip = Calcite.from_source("#: (Array[String], Array[String]) -> Integer\ndef f(ns, ms)\n  ns.size == ms.size ? ns.zip(ms).count { |a, b| a.size > b.size } : 0\nend\n").definitions
check(mixed_zip.include?("(fun (pair : String × String) => let v_a : String := pair.1; let v_b : String := pair.2;"), mixed_zip)
# Not only names and numbers: two strings keep the same defaults, projections, indexes, options and loop state.
two = "#: (Array[[String, String]]) -> String\ndef f(ps)\n  ps.empty? ? \"\" : ps.%s[%d]\nend\n"
[["first", 0, 'List.headD v_ps ("", "")', ").1"], ["first", 1, 'List.headD v_ps ("", "")', ").2"], ["last", 0, 'List.getLastD v_ps ("", "")', ").1"], ["last", 1, 'List.getLastD v_ps ("", "")', ").2"]].each do |end_name, index, default, projection|
  lean = Calcite.from_source(format(two, end_name, index)).definitions
  check(lean.include?(default) && lean.include?(projection), lean)
end
two_at = Calcite.from_source("#: (Array[[String, String]], Integer) -> String\ndef f(ps, i)\n  i >= 0 && i < ps.size ? ps[i][1] : \"?\"\nend\n").definitions
check(two_at.include?('List.getD v_ps (v_i).toNat ("", "")') && two_at.include?(").2"), two_at)
two_pair = Calcite.from_source("#: ([String, String]) -> String\ndef f(p)\n  p[0] + p[1]\nend\n").definitions
check(two_pair.include?("((v_p).1 ++ (v_p).2)") || (two_pair.include?("(v_p).1") && two_pair.include?("(v_p).2")), two_pair)
two_option = "#: ([String, String]?) -> String\ndef f(p)\n  p.nil? ? \"\" : p[1]\nend\n"
check(Calcite.from_source(two_option).definitions.match?(/then "" else \(\(Option\.getD v_p \("", ""\)\)\)\.2\)/), two_option)
two_join = Calcite.from_source("def f(a, b)\n  a == b ? [a, b] : nil\nend\n", rbs: "class Object\n  def f: (String, String) -> [String, String]?\nend\n").definitions
check(two_join.include?("then (some (v_a, v_b)) else (none : Option (String \u00D7 String))"), two_join)
two_flipped = Calcite.from_source("def f(a, b)\n  a == b ? nil : [a, b]\nend\n", rbs: "class Object\n  def f: (String, String) -> [String, String]?\nend\n").definitions
check(two_flipped.include?("then (none : Option (String \u00D7 String)) else (some (v_a, v_b))"), two_flipped)
two_loop = Calcite.from_source("#: ([String, String], Integer) -> [String, String]\ndef f(p, n)\n  while n > 0\n    p = p\n    n -= 1\n  end\n  p\nend\n").definitions
check(two_loop.include?("(String × String) × Int"), two_loop)
# Not an integer-only inference: a name and a number read the same beside an unannotated helper, before or after it.
helper = "def h(x); x + 1; end\n"
{ "#: ([String, Integer]) -> String\ndef f(p); p[0]; end\n" => "(v_p : String × Int) : String",
  "#: ([String, Integer]) -> Integer\ndef f(p); p[1]; end\n" => "(v_p : String × Int) : Int",
  "#: (Array[[String, Integer]]) -> Integer\ndef f(ps); ps.size; end\n" => "(v_ps : List (String × Int)) : Int",
  "#: (Array[[String, Integer]]) -> bool\ndef f(ps); ps.empty?; end\n" => "(v_ps : List (String × Int)) : Bool",
  "#: (Array[[String, Integer]]) -> bool\ndef f(ps); ps.any?; end\n" => "(v_ps : List (String × Int)) : Bool",
  "#: (Array[[String, Integer]]) -> Array[[String, Integer]]\ndef f(ps); ps.reverse; end\n" => "(v_ps : List (String × Int)) : List (String × Int)",
  "#: (Array[[String, Integer]]) -> String\ndef f(ps); ps.empty? ? \"\" : ps.first[0]; end\n" => "(v_ps : List (String × Int)) : String",
  "#: (Array[[String, Integer]]) -> Integer\ndef f(ps); ps.sum { |p| p[1] }; end\n" => "(v_ps : List (String × Int)) : Int",
  "#: ([String, Integer], [String, Integer]) -> bool\ndef f(p, q); p == q; end\n" => "(v_p : String × Int) (v_q : String × Int) : Bool" }.each do |source, signature|
  [source, helper + source, source + helper].each { |text| check(Calcite.from_source(text).definitions.include?(signature), text) }
end
# Not a bare pair in a loop state: `×` is right-associative, so a name and a number in a multi-variable state is parenthesised.
looped = Calcite.from_source("#: ([String, Integer], Integer) -> [String, Integer]\ndef f(p, n)\n  while n > 0\n    p = p\n    n -= 1\n  end\n  p\nend\n").definitions
check(looped.include?("(String × Int) × Int"), looped)
# Not an integer key or a later tie: the extreme of name and number pairs compares the number, and a tie keeps the first.
# Not a recomputed best key: the key function is applied once per element and once to the head.
keyed = Calcite.from_source("def f(xs)\n  xs.min_by { |x| x * x }\nend\n", rbs: "class Object\n  def f: (Array[Integer]) -> Integer?\nend\n").definitions
check(keyed.scan("m_key m_").size == 2 && keyed.include?("(m_head, m_key m_head)") && keyed.include?("m_best.2"), keyed)
extremes = { min_by: "m_next < m_best.2", max_by: "m_next > m_best.2" }
extremes.each do |call, compare|
  lean = Calcite.from_source("def f(ps)\n  ps.#{call} { |n, a| a }\nend\n", rbs: "class Object\n  def f: (Array[[String, Integer]]) -> [String, Integer]?\nend\n").definitions
  check(lean.match?(/v_a : Int := pair\.2; v_a\)/) && lean.include?(compare) && lean.include?("| [] => (none : Option (String × Int))"), lean)
end
# Not a bare some or none: a branch that gives a pair or nil joins as an option of that pair.
joined = Calcite.from_source("def f(n)\n  n > 0 ? [\"a\", n] : nil\nend\n", rbs: "class Object\n  def f: (Integer) -> [String, Integer]?\nend\n").definitions
check(joined.include?('then (some ("a", v_n)) else (none : Option (String × Int))'), joined)
flipped = Calcite.from_source("def f(n)\n  n > 0 ? nil : [\"a\", n]\nend\n", rbs: "class Object\n  def f: (Integer) -> [String, Integer]?\nend\n").definitions
check(flipped.include?('then (none : Option (String × Int)) else (some ("a", v_n))'), flipped)
# Not a bare pair or a stray bracket in a loop state: every pair in a state of several variables is bracketed, and a non-pair never is.
state = Calcite.from_source("#: ([String, Integer], Integer, Integer) -> [String, Integer]\ndef f(p, n, m)\n  while n > 0\n    p = p\n    n -= 1\n    m += 1\n  end\n  p\nend\n").definitions
check(state.include?("(String × Int) × Int × Int"), state)
plain = Calcite.from_source("#: (Array[Integer], Integer) -> Integer\ndef f(xs, n)\n  while n > 0\n    xs = xs\n    n -= 1\n  end\n  n\nend\n").definitions
check(plain.include?("List Int × Int") && !plain.include?("(List Int)"), plain)
# Not a pair of lists: a partition and a table are never named pairs for the inference dispatch.
dispatch = Calcite.allocate
[Calcite::PARTITION, Calcite::TABLE, Calcite::PAIR, Calcite::PAIRS, Calcite::STRINGS, "Option (Int × Int)", nil].each do |type|
  check(!dispatch.send(:named_pair_type?, type), type.inspect)
end
[Calcite::STRING_INT_PAIR, Calcite::STRING_INT_PAIRS].each { |type| check(dispatch.send(:named_pair_type?, type), type) }
[["#: ([String, Integer]) -> [String, Integer]\ndef f(p); [1, 2]; end", "2:12: expected String, got Int"],
 ["#: ([String, Integer]?, [String, Integer]?) -> bool\ndef f(p, q); p == q; end", "2:14: unsupported nullable pair comparison"],
 ["#: ([String, Integer]) -> Integer\ndef f(p); p[2]; end", "2:11: expected the index 0 or 1 on a pair"]].each do |source, message|
  Calcite.from_source(source)
  check(false, "#{source} was accepted")
rescue Calcite::Error => e
  check(e.message == message, "#{source}: #{e.message}")
end
check(inferred.include?("«add» (v_x : Int) (v_y : Int) : Int"), inferred)
check(inferred.include?("«greet» (v_person : String) : String"), inferred)

# An annotated method that joins two partitions or two tables beside an inferred one.
mixed = Calcite.from_source(<<~RUBY).definitions
  #: (Array[Integer]) -> Integer
  def split(xs)
    a, b = xs.empty? ? xs.partition { |x| x > 0 } : xs.partition { |x| x < 0 }
    a.sum
  end
  #: (Integer) -> Integer
  def pick(n)
    t = n > 0 ? {1 => 5} : {1 => 7}
    t.fetch(1, 0)
  end
  def bump(n)
    n + 1
  end
RUBY
check(mixed.include?("«bump» (v_n : Int) : Int"), mixed)

# Not a clash: an open list beside a string array is its weights, with or without an unrelated helper.
zipped = "#: (Array[String]) -> Integer\ndef f(names); ages = []; names.size == ages.size ? names.zip(ages).sum { |n, a| a } : 0; end\n"
[zipped, "#{zipped}def bump(n); n + 1; end\n", "def bump(n); n + 1; end\n#{zipped}"].each { |src| Calcite.from_source(src) }
twice = "#: (Array[String]) -> Integer\ndef f(x); y = []; return 0 unless x.size == y.size; x.zip(y).sum { |a, b| b } + x.zip(y).sum { |a, b| b }; end\n"
[twice, "#{twice}def bump(n); n + 1; end\n", "def bump(n); n + 1; end\n#{twice}"].each { |src| Calcite.from_source(src) }
# Not an unseen caller: a parameter that only a caller shows to be integers still weighs the names.
param = "def f(y); x = [\"a\"]; return 0 unless x.size == y.size; x.zip(y).sum { |a, b| b }; end\n"
["#{param}def g; f([1]); end\n", "def g; f([1]); end\n#{param}"].each { |src| check(Calcite.from_source(src).definitions.include?("(v_y : List Int)"), src) }
begin
  Calcite.from_source("#{param}def g; f([\"b\"]); end\n")
  check(false, "string weights were accepted")
rescue Calcite::Error => e
  check(e.message == "2:10: incompatible types", e.message)
end
# Not swapped or inverted: each zipped block binds the name first and the number second, and keeps its own operation.
zip_fn = ->(body) { "(fun (pair : String × Int) => let v_n : String := pair.1; let v_a : Int := pair.2; #{body})" }
zip_pairs = "(List.zip v_ns v_as)"
positive = "(decide (v_a > (0 : Int)))"
choose = ->(test) { "(if #{test} then (1 : Int) else (0 : Int))" }
{ "sum { |n, a| a }" => "(List.sum (#{zip_pairs}.map #{zip_fn.call("v_a")}))",
  "sum { |n, a| a + 1 }" => "(List.sum (#{zip_pairs}.map #{zip_fn.call("(v_a + (1 : Int))")}))",
  "count { |n, a| a > 0 }" => "(Int.ofNat (List.length (#{zip_pairs}.filter #{zip_fn.call(positive)})))",
  "all? { |n, a| a > 0 } ? 1 : 0" => choose.call("(#{zip_pairs}.all #{zip_fn.call(positive)})"),
  "any? { |n, a| a > 0 } ? 1 : 0" => choose.call("(#{zip_pairs}.any #{zip_fn.call(positive)})"),
  "none? { |n, a| a > 0 } ? 1 : 0" => choose.call("(!(#{zip_pairs}.any #{zip_fn.call(positive)}))") }.each do |call, term|
  source = "#: (Array[String], Array[Integer]) -> Integer\ndef f(ns, as)\n  ns.size == as.size ? ns.zip(as).#{call} : 0\nend\n"
  lean = Calcite.from_source(source).definitions
  check(lean.include?(" then #{term} else (0 : Int))"), "#{call}: #{lean}")
end
# Not a string-only path: an integer zip with no annotation stays an integer zip.
ints = Calcite.from_source("def f(x, y); return 0 unless x.size == y.size; x.zip(y).sum { |a, b| a * b }; end\n").definitions
check(ints.include?("(fun (pair : Int × Int) =>"), ints)
# Not the Array iterator: a user's own each_with_index method keeps compiling, and a bad call keeps its message and position.
own_index = Calcite.from_source("def each_with_index(xs); xs; end\ndef f(xs); each_with_index(xs).map { |x| x + 1 }; end").definitions
check(own_index.include?("«each_with_index»"), own_index)
own_self_index = Calcite.from_source("module M\n  def self.each_with_index\n    [5, 6, 7]\n  end\n\n  def self.f\n    self.each_with_index.map { |x| x + 1 }\n  end\nend").definitions
check(own_self_index.include?("(Rules.«each_with_index»).map"), own_self_index)
[["def f(xs); xs.each_with_index.with_index { |x, i| x * i }; end", "expected map.with_index with a block"],
 ["def f(xs); xs.each_with_index.map(1) { |x, i| x * i }; end", "unsupported block call"],
 ["def f(xs); xs.each_with_index.map { |x| x }; end", "expected two distinct explicit block parameters"],
 ["def f(xs); each_with_index(1).map { |x, i| x * i }; end", "2:12: unknown or recursive method: each_with_index"]].each do |src, text|
  err = begin
    Calcite.from_source("#: (Array[Integer]) -> Array[Integer]\n#{src}")
    nil
  rescue Calcite::Error => e
    e.message
  end
  check(err&.include?(text), "#{src}: #{err.inspect}")
end
# Not a later error: a count's own error comes first.
begin
  Calcite.from_source("#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.take(1 / 0); end")
  check(false, "take(1 / 0) was accepted")
rescue Calcite::Error => e
  check(e.message.include?("2:24: expected a nonzero integer literal"), e.message)
end

# Not a text match: `[]` takes the expected string array type in branches, returns, loops, cases and arguments.
empty_array_cases = [
  "def f(ws, n); n > 0 ? [] : ws; end",
  "def f(ws, n); n > 0 ? ws : []; end",
  "def f(ws, n); n > 0 ? [] : [\"x\"]; end",
  "def f(ws, n); n > 0 ? [\"x\"] : []; end",
  "def f(ws, n); n > 0 ? [] : (n < -3 ? [\"a\"] : []); end",
  "def f(ws, n)\n  return [] if n > 5\n  ws\nend",
  "def f(ws, n)\n  return ws if n > 5\n  []\nend",
  "def f(ws, n)\n  return [] if n > 5\n  [\"x\"]\nend",
  "def f(ws, n)\n  x = []\n  x = ws\n  x\nend",
  "def f(ws, n)\n  i = 0\n  while i < n\n    ws = ws.reject { |s| s.empty? }\n    i += 1\n  end\n  ws\nend",
  "def f(ws, n)\n  case n\n  when 0 then []\n  else ws\n  end\nend",
  "def f(ws, n)\n  case n\n  when 0 then ws\n  when 1 then []\n  else [\"z\"]\n  end\nend",
  "def f(ws, n)\n  r = case n\n      when 0 then []\n      else ws\n      end\n  r\nend",
  "def f(ws, n); g([], n); end\n#: (Array[String], Integer) -> Array[String]\ndef g(a, n); a; end",
  "def f(ws, n); g(n > 0 ? [] : ws, n); end\n#: (Array[String], Integer) -> Array[String]\ndef g(a, n); a; end",
  "def f(ws, n); ws.select { |s| s.size > n }; end",
  "def f(ws, n); ws.size > n ? ws.reject { |s| s.empty? } : []; end",
  "def f(ws, n); n == 0 ? [] : ws.map { |s| s + \"!\" }; end",
  "def f(ws, n); [] ; end",
  "def f(ws, n); ws == [] ? [\"empty\"] : ws; end",
  "def f(ws, n); ws != [] ? ws : []; end",
  "def f(ws, n); (ws == [] || n > 0) ? [] : ws; end",
  "def f(ws, n)\n  if n > 0\n    []\n  else\n    ws\n  end\nend",
  "def f(ws, n)\n  if n > 0\n    x = ws\n    x\n  else\n    []\n  end\nend",
  "def f(ws, n)\n  unless n > 0\n    []\n  else\n    ws\n  end\nend",
  "def f(ws, n); ws.empty? ? [] : [ws.join(\"-\")]; end",
  "def f(n); (n > 0 ? [] : [\"0\"]) == [n.to_s]; end",
  "def f(n, a); (n > 0 ? [] : [\"0\"]) == [a]; end",
  "def f(n); (n > 0 ? [] : [\"0\"]) != [n.to_s]; end",
  "def f(n); x = n > 0 ? [] : [\"0\"]; x == [n.to_s]; end",
  "def f(xs, a); xs.map { |x| a + x.to_s }.size; end",
  "def f(xs, a); xs.map { |x| x.odd? ? a : \"b\" }.size; end",
  "def f(x); [x + \"!\"].join(\",\"); end"
]
empty_array_cases.each do |body|
  source = body.start_with?("def f(ws, n)") ? "#: (Array[String], Integer) -> Array[String]\n#{body}" : body
  [source, "#{source}\n\ndef bump(n)\n  n + 1\nend\n"].each do |text|
    Calcite.from_source(text).definitions
  rescue Calcite::Error => e
    raise "rejected #{text}: #{e.message}"
  end
end
puts "#{empty_array_cases.size} empty array cases accepted"

# Not a guess per `[]`: each one is a type variable solved from its uses, so the generated Lean never depends
# on a hint or on neighbouring methods. An unconstrained `[]` stays an integer array.
solved = {
  "#: (Array[String]) -> Integer\ndef f(ws); ws = [1]; ws.sum; end" => "(let v_ws := ([(1 : Int)] : List Int);",
  "#: (Array[String]) -> Array[String]\ndef f(ws); ws = [\"a\"]; ws; end" => "(let v_ws := ([\"a\"] : List String); v_ws)",
  "def f(n); x = [\"a\"]; x = [n]; x; end" => "(v_n : Int) : List Int :=",
  "#: (Array[String]) -> Array[String]\ndef f(ws); ws = []; ws; end" => "(let v_ws := ([] : List String); v_ws)",
  "#: (Array[String]) -> Integer\ndef f(ws); ws = []; ws.size; end" => "(let v_ws := ([] : List Int);",
  "#: (Array[String]) -> Integer\ndef f(ws); ws = ([]); ws.sum; end" => "(let v_ws := ([] : List Int);",
  "#: (Array[String]) -> Array[String]\ndef f(ws); x = ws; x = []; x; end" => "(let v_x := ([] : List String); v_x)",
  "#: (Array[String]) -> Array[String]\ndef f(ws); i = 0; while i < 3; ws = []; i += 1; end; ws; end" => "(let v_ws := ([] : List String);",
  "#: (String) -> Array[String]\ndef f(t); ws = t.chars; ws = ([]); ws; end" => "(let v_ws := ([] : List String); v_ws)",
  "#: (Array[String]) -> bool\ndef f(xs); [] == xs; end" => "(([] : List String) == v_xs)",
  "#: (Array[String]) -> Integer\ndef f(xs); x = []; x.size; end" => "(let v_x := ([] : List Int);",
  "#: (Array[String], Integer) -> Array[String]\ndef f(ws, n)\n  x = ws\n  n.times do |i|\n    x = n > 1 ? [] : x\n  end\n  x\nend" => "([] : List String)",
  "#: (Array[String], Integer) -> String\ndef f(ws, n)\n  x = ws\n  1.upto(n) do |i|\n    x = i > 0 ? [] : x\n  end\n  x.join\nend" => "([] : List String)",
  "def f(n); x = []; x.size + n; end" => "(let v_x := ([] : List Int);"
}
solved.each do |source, expected|
  lean = Calcite.from_source(source).definitions.to_s
  check(lean.include?(expected), "#{source}\n#{lean}")
end
# Not decided early: a result or an element still open when its method is read is solved with the later methods.
open_f = "def f(x)\n  [h(x)].join\nend"
open_g = "def g\n  h(\"s\")\nend"
open_h = "def h(a)\n  a\nend"
open_m = "def f(xs, y)\n  xs.map { |i| h(y) }.join(\",\")\nend"
[[open_f, open_g, open_h], [open_g, open_f, open_h], [open_h, open_f, open_g], [open_f, open_h, open_g]].each do |files|
  lean = Calcite.from_source(files.join("\n\n")).definitions
  check(lean.include?("«f» (v_x : String) : String"), lean)
end
[[open_m, open_g, open_h], [open_g, open_m, open_h], [open_h, open_m, open_g]].each do |files|
  check(Calcite.from_source(files.join("\n\n")).definitions.include?("«f» (v_xs : List Int) (v_y : String) : String"), files.join)
end
# Not a string: an element read from an open list stays an integer, as before, unless a use says otherwise.
read_in_map = "def f(x)\n  z = [x]\n  return [] if z.empty?\n  [\"s\"].map { |i| z.first }\nend"
check(Calcite.from_source(read_in_map).definitions.include?("«f» (v_x : Int) : List Int"), "string result forced")
check(Calcite.from_source("#{read_in_map}\n\ndef g\n  f(1)\nend").definitions.include?("«g»  : List Int"), "string result forced next to a caller")
# Not decided later: a string block fixes an undecided result at once, so a chained block sees strings.
chained = {
  "def f(x); [\"s\"].map { |i| x }.map { |j| j }; end" => "«f» (v_x : String) : List String",
  "def f(x); [\"s\"].map { |i| x }.map { |j| j }.join; end" => "«f» (v_x : String) : String",
  "def f(x); [\"s\"].map { |i| x * 2 }; end" => "«f» (v_x : String) : List String"
}
chained.each { |source, expected| check(Calcite.from_source(source).definitions.include?(expected), source) }
begin
  Calcite.from_source("def f; a = [nil]; :b; end")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.start_with?("1:13: expected Int, got Nil"), e.message)
end
# Not defaulted early: either side of `+` may still be open when the other is a string array.
["def f(x); [x] + x.chars; end", "def f(x); [\"a\"] + [x]; end", "def f(x); x.chars + [x]; end"].each do |source|
  check(Calcite.from_source(source).definitions.include?("«f» (v_x : String) : List String"), source)
end
# Not forced to String: a block result the body already made an Int stays an Int.
[["def f(x)\n  [\"s\"].map { |i| x + 1 }\nend", "«f» (v_x : Int) : List Int"],
 ["def f(x)\n  w = [x].map { |j| x }.map { |k| k.to_s }\n  w2 = [\"s\"].map { |i| x }\n  x\nend", "«f» (v_x : Int) : Int"]].each do |source, expected|
  check(Calcite.from_source(source).definitions.include?(expected), source)
end
# Not the later error: a nil next to an open element is still the first error.
["def f; a = [nil, []]; :b; end", "def f(x); a = [nil, x]; :b; end"].each do |source|
  Calcite.from_source(source)
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.include?("expected Int, got Nil"), e.message)
end
# Not one variable: a literal and the `map` called on it start at the same position.
check(Calcite.from_source("def f(n, y)\n  [n].map { |i| y }.join\nend").definitions.include?("«f» (v_n : Int) (v_y : String)"), "literal and map share a type")
# Not an integer first: a guarded read from a `[]` that a later assignment makes strings is a string.
open_reads = [
  "#: (Integer) -> String\ndef f(n)\n  ws = []\n  x = ws.empty? ? \"a\" : ws.first\n  ws = [\"b\"]\n  x\nend",
  "#: (Integer) -> String\ndef f(n)\n  ws = []\n  y = n >= 0 && n < ws.size ? ws[n] : \"?\"\n  ws = [\"q\"]\n  y\nend",
  "#: (Integer) -> String\ndef f(n)\n  ws = []\n  i = 0\n  x = \"\"\n  while i < n\n    x = ws.empty? ? \"a\" : ws.first\n    ws = [\"b\"]\n    i += 1\n  end\n  x\nend"
]
open_reads.each { |source| check(Calcite.from_source(source).definitions.include?("([] : List String)"), source) }
# Not order-dependent: independent methods give the same result in either order.
order = [
  "#: (Integer) -> bool\ndef f(n)\n  (n > 0 ? [] : [\"0\"]) == [n.to_s]\nend",
  "#: (Integer) -> String\ndef g(n)\n  x = [].map { |i| i }\n  (true ? [] : [\"a\"]).join\nend"
]
[order, order.reverse].each { |files| Calcite.from_source(files.join("\n\n")).definitions }
neighbours = [
  "def other(n)\n  n + 1\nend",
  "#: (Array[String]) -> Array[String]\ndef other(ws)\n  n = ws.size\n  n > 0 ? [] : ws\nend",
  "#: (Array[String]) -> Integer\ndef other(ws)\n  x = []\n  ws = []\n  x.size + ws.size\nend",
  "#: (Array[String]) -> Array[String]\ndef other(ws)\n  ws\nend"
]
solved.each_key do |source|
  lean = Calcite.from_source(source).definitions.to_s
  neighbours.each do |extra|
    together = Calcite.from_source("#{source}\n\n#{extra}").definitions.to_s
    check(together.include?(lean[/def «f».*?:=\n.*?\n/m]), "#{source} next to #{extra}\n#{together}")
    # Not a second entry point: --compare and calcite-core build with Calcite.new, so they must agree.
    input = Calcite::Front.load("#{source}\n\n#{extra}")
    check(Calcite.new(input).definitions == together, "Calcite.new differs for #{source}")
  end
end
puts "#{solved.size} empty arrays solved from their uses and unchanged by neighbours"

# Not a second compile of a branch: the retry for `[]` must not leave an unused loop helper.
branch_loop = "def f(s, n)\n  if n > 0\n    i = 0\n    while i < n\n      i += 1\n    end\n    s.split(\",\")\n  else\n    []\n  end\nend"
lean = Calcite.from_source(branch_loop).definitions
check(lean.scan(/^def «/).size == 2 && lean.include?("«f» (v_s : String) (v_n : Int) : List String :="), lean)
check(lean.include?("def «f__loop1»") && !lean.include?("f__loop2") && lean[/def «f» .*/m].include?("f__loop1"), lean)

# Not else first: errors come in source order within a branch.
{
  "#: (Array[String], Integer) -> Array[String]\ndef f(ws, n)\n  if n > 0\n    a = 1 + false\n    ws\n  else\n    b = 2 + true\n    ws\n  end\nend" => "4:13: expected Int, got Bool",
  "#: (Array[String], Array[Integer]) -> bool\ndef f(a, b)\n  x = []\n  a == x && b == x\nend" => "4:13: expected List Int, got List String"
}.each do |source, message|
  error = begin
    Calcite.from_source(source).definitions
    nil
  rescue Calcite::Error => e
    e.message
  end
  check(error&.start_with?(message), "#{source}\n=> #{error.inspect}")
end
# Not the failed result candidates' helpers: a recursive method without a signature tries each type.
recursive_loops = [
  "def f(n)\n  if n <= 0\n    i = 0\n    while i < 2\n      i += 1\n    end\n    i\n  else\n    f(n - 1) + 1\n  end\nend",
  "def f(n)\n  if n > 0\n    f(n - 1) + 1\n  else\n    i = 0\n    while i < 2\n      i += 1\n    end\n    i\n  end\nend",
  # Not only a loop in the last branch: a failed result candidate also compiles a loop before the recursive call.
  "def f(n)\n  i = 0\n  while i < 2\n    i += 1\n  end\n  if n > 0\n    f(n - 1) + i\n  else\n    i\n  end\nend",
  "def f(n)\n  if n > 0\n    i = 0\n    while i < 2\n      i += 1\n    end\n    f(n - 1) + i\n  else\n    0\n  end\nend",
  "def f(n)\n  i = 0\n  while i < 2\n    i += 1\n  end\n  n > 0 ? (f(n - 1) && i > 0) : true\nend"
]
recursive_loops.each do |source|
  lean = Calcite.from_source(source).definitions
  check(lean.scan(/^def «/) == ["def «", "def «"] && lean.include?("def «f__loop1»") && lean[/def «f» .*/m].include?("f__loop1"), lean)
end
# Not leftovers in other shapes: nested, unless, counted and called loops keep exactly their own helpers.
helper_programs = {
  "def f(s, n)\n  if n > 0\n    if n > 5\n      i = 0\n      while i < n\n        i += 1\n      end\n      s.split(\",\")\n    else\n      []\n    end\n  else\n    []\n  end\nend" => 1,
  "def f(s, n)\n  unless n > 0\n    []\n  else\n    i = 0\n    while i < n\n      i += 1\n    end\n    s.split(\",\")\n  end\nend" => 1,
  "def f(s, n)\n  if n > 0\n    total = 0\n    n.times { |i| total += i }\n    s.split(\",\")\n  else\n    []\n  end\nend" => 1,
  "def g(n)\n  i = 0\n  while i < n\n    i += 1\n  end\n  i\nend\n\ndef f(s, n)\n  if n > 0\n    k = g(n)\n    [s, k.to_s]\n  else\n    []\n  end\nend" => 1,
  "def f(s, n)\n  if n > 0\n    k = g(n)\n    [s, k.to_s]\n  else\n    []\n  end\nend\n\ndef g(n)\n  i = 0\n  while i < n\n    i += 1\n  end\n  i\nend" => 1
}
helper_programs.each do |source, count|
  lean = Calcite.from_source(source).definitions
  names = lean.scan(/^def «(\w+__loop\d+)»/).flatten
  # Not a count of mentions: a recursive helper names itself, so look inside the method that owns it.
  owned = names.all? do |name|
    owner = lean[/^def «#{name[/\A\w+?(?=__loop)/]}» .*?(?=^def «|^end )/m]
    owner&.include?("«#{name}»")
  end
  check(names.size == count && owned, "#{source}\n#{lean}")
  # Not only the helper's own body: the caller must still reach `g`, whose loop result is what `f` returns.
  check(!source.include?("def g") || lean[/^def «f» .*?(?=^def «|^end )/m].include?("«g»"), "#{source}\n#{lean}")
end
# Not the valid comparison: the error is the later addition.
begin
  Calcite.from_source("def f(n); x = (n > 0 ? [] : [\"0\"]) == [n.to_s]; n + \"x\"; end")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.start_with?("1:49:"), e.message)
end
# Not skipped: a narrowed variable requeues the constraints that share it, and a failure rolls back its narrowing.
check(Calcite.from_source("def f(x)=[0,x]+[\"\"].map{|i|x}").definitions.include?("«f» (v_x : Int) : List Int"), "requeue")
begin
  Calcite.from_source("def f(x)=[0+x,x+\"\"]")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.start_with?("1:15:"), e.message)
end
# Not a pass over every constraint per use: inference time grows linearly with the number of open literals.
many = (0...1600).map { |i| "def f#{i}(x)\n  ws = [x]\n  ws.empty? ? x : ws.first\nend" }.join("\n\n")
started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
Calcite.from_source(many).definitions
check(Process.clock_gettime(Process::CLOCK_MONOTONIC) - started < 8, "inference is quadratic again")
# Not reported late: when inferring, the first clash in source order is still the error.
[["def f(n); [1, n.to_s, nil].size; end", "1:12:"],
 ["#: (Integer) -> Integer\ndef f(n); [1, n.to_s, nil].size; end\ndef g(n); n + 1; end", "2:12:"]].each do |source, position|
  Calcite.from_source(source)
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.start_with?(position), e.message)
end
# Not the whole receiver: a guarded first, last or [0] inside `(...).first.nil?` is still proved.
["([ys[0]] + ws).first.nil?", "(ws + [ys.first]).last.nil?"].each do |expr|
  source = "#: (Array[Integer], Array[Integer]) -> bool\ndef f(ws, ys)\n  if !ys.empty?\n    #{expr}\n  else\n    false\n  end\nend"
  check(Calcite.from_source(source).definitions.include?("Option.isNone"), source)
end
# Not leaked: a user helper named first/last, in either order, and non-integer arrays keep main's behaviour.
helper = "def first; ys = [4]; ys.empty? ? nil : ys[0]; end"
["def f; first().nil?; end\n#{helper}", "#{helper}\ndef f; first().nil?; end"].each do |source|
  Calcite.from_source(source)
rescue Calcite::Error => e
  raise "rejected #{source}: #{e.message}"
end
check(Calcite.from_source("#: (Array[Integer]) -> bool\ndef f(ws)\n  i = 0\n  x = true\n  while i >= 0 && i < ws.size\n    x = (ws.last).nil?\n    i += 1\n  end\n  x\nend").definitions.include?("Option.isNone"), "parenthesized last.nil?")
begin
  Calcite.from_source("#: (Array[String]) -> bool\ndef f(ws)\n  ws.empty? ? true : ws.first.nil?\nend")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.include?("unsupported String operation nil?"), e.message)
end
# Not signature-only: an unannotated method keeps `xs.last.nil?` on the Option inside a guarded loop.
Calcite.from_source("def d(ws)\n  i = 1\n  x = 0\n  r = ws.last.nil?\n  while i < 3 && !ws.empty?\n    r = ws.last.nil?\n    i += 1\n  end\n  x\nend")
# Not narrowed by the loop test: conditional and nullable-local receivers of nil? keep their Option.
["(i == 0 ? ws.first : ws.last).nil?", "(case i when 0 then ws.first else ws.last end).nil?"].each do |expr|
  source = "#: (Array[Integer]) -> bool\ndef f(ws)\n  i = 0\n  x = true\n  while i >= 0 && i < ws.size\n    x = #{expr}\n    i += 1\n  end\n  x\nend"
  check(Calcite.from_source(source).definitions.include?("Option.isNone"), source)
end
source = "#: (Array[Integer]) -> bool\ndef f(ws)\n  x = ws.first\n  i = 0\n  b = true\n  while i < 2 && !x.nil?\n    b = (x).nil?\n    i += 1\n  end\n  b\nend"
check(Calcite.from_source(source).definitions.include?("Option.isNone"), source)
# Not more than bounds: a loop test proves reads in bounds, not divisors or counts, so output cannot multiply.
["ws[i]#{"/i" * 19}", "ws.take(i).size", "ws.last(i).size"].each do |expr|
  Calcite.from_source("#: (Array[Integer]) -> Integer\ndef f(ws)\n  i = 1\n  x = 0\n  while i >= 0 && i < ws.size\n    x = #{expr}\n    i += 1\n  end\n  x\nend")
  raise "accepted #{expr}"
rescue Calcite::Error => e
  check(e.message.match?(/nonzero|nonnegative/), "#{expr}: #{e.message}")
end
# Not only the last local of a fact: assigning the index drops `i < ws.size` although the list is named after it.
begin
  Calcite.from_source("#: (Array[String]) -> String\ndef f(ws)\n  i = 0\n  x = \"\"\n  while i >= 0 && i < ws.size\n    i += 1\n    x = i >= 0 ? ws[i] : x\n  end\n  x\nend")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.include?("a guard has shown to be within the list"), e.message)
end
# Not a fact kept across the loop: `xs` is reassigned in the body, so the guard before the loop cannot cover a later pass.
begin
  Calcite.from_source("#: (Array[Integer]) -> Integer\ndef f(xs)\n  return 0 if xs.empty?\n  i = 0\n  s = 0\n  while i < 2\n    s += xs[0]\n    xs = []\n    i += 1\n  end\n  s\nend")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.include?("a guard has shown to be within the list"), e.message)
end
# Not every fact dropped by an assignment: only facts naming the assigned local go, so an unrelated guard from before the loop and one from its test still cover the reads.
survivors = Calcite.from_source("#: (Array[Integer], Array[Integer], Integer) -> Integer\ndef f(ys, ws, j)\n  return 0 if ys.empty?\n  i = 0\n  s = 0\n  while i < 3 && j >= 0 && j < ws.size\n    i += 1\n    s += ys[0] + ws[j]\n  end\n  s\nend").definitions
check(survivors.include?("List.getD v_ys ((0 : Int)).toNat 0") && survivors.include?("List.getD v_ws (v_j).toNat 0"), survivors)
# Not kept past what changed it: each loop body below stops proving its read in bounds, whatever fact or order came before.
head = "#: (Array[Integer], Array[Integer], Integer, Integer, Integer) -> Integer\ndef f(ws, other, i, j, n)\n  x = 0\n"
[
  "  while !ws.empty? && n < 1\n    ws = other\n    x += ws[0]\n    n += 1\n  end\n  x\nend",
  "  while i >= 0 && i < ws.size && n < 1\n    i -= 2\n    x += (i < ws.size ? ws[i] : x)\n    n += 1\n  end\n  x\nend",
  "  while !ws.empty? && j < ws.size && i >= 0 && i < ws.size && n < 1\n    ws = other\n    x += ws[i]\n    n += 1\n  end\n  x\nend",
  "  return x if j < 0\n  while i >= 0 && i < ws.size && n < 1\n    i += 1\n    x += ws[i]\n    n += 1\n  end\n  x\nend",
  "  while i >= 0 && i < ws.size && n < 1\n    x += [1].sum { |i| ws[i].size }\n    n += 1\n  end\n  x\nend"
].each do |body|
  Calcite.from_source((body.include?("size }") ? head.gsub("Integer]", "String]") : head) + body)
  raise "accepted #{body}"
rescue Calcite::Error => e
  check(e.message.include?("a guard has shown to be within the list"), "#{body}: #{e.message}")
end
# Not quadratic: 50 more loop facts may not cost much more than the same loop with two. A ratio, not a clock, so a slow runner passes.
loop_source = lambda do |extra|
  locals = (0...extra).map { |k| "j#{k}" }
  guard = (["i >= 0", "i < ws.size"] + locals.map { |l| "#{l} >= 0" }).join(" && ")
  "#: (Array[Integer]) -> Integer\ndef f(ws)\n  i = 1\n  x = 0\n#{locals.map { |l| "  #{l} = 1\n" }.join}  while #{guard}\n#{(0...4000).map { "    x += 1\n" }.join}    i += 1\n  end\n  x\nend"
end
timed = lambda do |source|
  (0...3).map do
    started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    Calcite.from_source(source)
    Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
  end.min
end
check(timed.call(loop_source.call(200)) < 4 * timed.call(loop_source.call(0)), "loop facts compile quadratically")
# Not any rejection: a bound that stopped holding in the body is reported as a bounds error.
[["ws, other", "ws = other\n    x = x + ws[i]\n    i += 1"], ["ws", "i += 1\n    j += 1\n    x = x + ws[i]"]].each do |params, body|
  names = params.split(", ").map { "Array[String]" }.join(", ")
  source = "#: (#{names}) -> String\ndef f(#{params})\n  i = 0\n  j = 0\n  x = \"\"\n  while i >= 0 && i < ws.size\n    #{body}\n  end\n  x\nend"
  Calcite.from_source(source)
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.include?("a guard has shown to be within the list"), "#{source}: #{e.message}")
end
# Not narrowed to Int inside a loop: `first.nil?` and `last.nil?` still ask about the Option.
%w[first last].each do |end_name|
  source = "#: (Array[Integer]) -> bool\ndef f(ws)\n  i = 0\n  x = true\n  while i >= 0 && i < ws.size\n    x = ws.#{end_name}.nil?\n    i += 1\n  end\n  x\nend"
  check(Calcite.from_source(source).definitions.include?("Option.isNone"), source)
end
# Not a copy of the receiver per call: chained counts stay linear in size.
chain = "#: (Array[String]) -> Array[String]\ndef f(a)\n  a#{".last(1)" * 18}\nend"
check(Calcite.from_source(chain).definitions.bytesize < 5000, "chained last(1) doubles its text")
int_chain = "#: (Array[Integer]) -> Array[Integer]\ndef f(a)\n  a#{".last(1)" * 18}\nend"
check(Calcite.from_source(int_chain).definitions.bytesize < 5000, "chained integer last(1) doubles its text")
%w[String Integer].product(%w[first last]).each do |element, name|
  Calcite.from_source("#: (Array[#{element}]) -> Array[#{element}]\ndef f(a)\n  a.#{name}(1, 2)\nend")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.include?("#{name} takes zero or one argument"), e.message)
end
# Not hidden by a later method: an open element before a nil reports the nil, whatever follows it.
[["def f(x); [x,nil].size; end\ndef g; :b; end", "1:14:"],
 ["def f(x); [x,nil].map{|i|:b}; end", "1:14:"],
 ["def f(x); [[x,nil]].size; end\ndef g; :b; end", "1:15:"],
 ["def f(x); [nil,x].size; end\ndef g; :b; end", "1:12:"],
 ["def g; :b; end\ndef f(x); [x,nil].size; end", "1:8:"]].each do |source, position|
  Calcite.from_source(source)
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.start_with?(position), "#{source}: #{e.message}")
end
# Not the receiver twice: `between?` writes its value once, so a long value cannot double.
check(Calcite.from_source("#: (Integer) -> bool\ndef f(x)\n  (x * 977).between?(0, 5)\nend").definitions.scan("977").size == 1, "between? copies its value")
# Not a block copied per use: partition, min_by and max_by write their block once, so nesting cannot double it.
{ "#: (Array[Integer]) -> Integer\ndef f(xs)\n  a, b = xs.partition { |x| x * 977 > 3 }\n  a.size\nend" => "partition",
  "#: (Array[Integer]) -> Integer\ndef f(xs)\n  m = xs.min_by { |x| x * 977 }\n  m.nil? ? 0 : m\nend" => "min_by",
  "#: (Array[Integer]) -> Integer\ndef f(xs)\n  m = xs.max_by { |x| x * 977 }\n  m.nil? ? 0 : m\nend" => "max_by",
  "#: (Array[[Integer, Integer]]) -> Integer\ndef f(xs)\n  m = xs.min_by { |p, q| p * 977 + q }\n  m.nil? ? 0 : m[0]\nend" => "pair min_by" }.each do |source, name|
  check(Calcite.from_source(source).definitions.scan("977").size == 1, "#{name} copies its block")
end
# Not a copy of the operand per use: chained guarded division and remainder stay linear in size.
%w[/ %].each do |op|
  source = "#: (Integer, Integer) -> Integer\ndef f(a, i)\n  if i > 0\n    a#{"#{op}i" * 16}\n  else\n    0\n  end\nend"
  check(Calcite.from_source(source).definitions.bytesize < 5000, "chained #{op} doubles its text")
end
# Not a new row for unknown receivers: only a known string array gets include?, count, index, take and drop.
{ "def f(a); a.include?(\"x\"); end" => "«f» (v_a : String) : Bool",
  "def f(a); a.include?(1); end" => "«f» (v_a : List Int) : Bool",
  "def f(a); a.take(2); end" => "«f» (v_a : List Int) : List Int",
  "def f(a); a.count(1); end" => "«f» (v_a : List Int) : Int",
  "def f; [\"a\"].include?(\"a\"); end" => "«f»  : Bool",
  "def f(i); [\"a\", \"b\"].take(2).size + i; end" => "«f» (v_i : Int) : Int" }.each do |source, signature|
end
# Not kept through a reassignment: sort and uniq keep a proved list nonempty only until the list is assigned, then first is an Option String.
%w[sort uniq].each do |op|
  source = "#: (Array[String], Array[String]) -> String\ndef f(xs, other)\n  n = 0\n  r = \"\"\n  while !xs.empty? && n < 1\n    xs = other\n    r = xs.#{op}.first\n    n += 1\n  end\n  r\nend"
  Calcite.from_source(source)
  raise "accepted #{op}"
rescue Calcite::Error => e
  check(e.message.include?("expected String, got Option String"), "#{op}: #{e.message}")
end
# Not a variable default: only a string literal makes an open `[]` receiver of fetch a string array.
{ "def f; [].fetch(0, \"d\"); end" => "«f»  : String",
  "def f(i); [].fetch(i, \"d\").size; end" => "«f» (v_i : Int) : Int",
  "#: (Integer) -> String\ndef f(i)\n  ws = []\n  ws.fetch(i, \"d\")\nend" => "«f» (v_i : Int) : String",
  "def f(x); [\"a\"].map { |s| [].fetch(0, x) }.sum; end" => "«f» (v_x : Int) : Int",
  "def f(x); x + [].fetch(0, x); end" => "«f» (v_x : Int) : Int",
  "def f(x); [x].fetch(0, \"d\"); end" => "«f» (v_x : String) : String" }.each do |source, signature|
  check(Calcite.from_source(source).definitions.include?(signature), source)
end
# Not the later error: the first bad element in source order is the one reported.
begin
  Calcite.from_source("def f(n)\n  [nil, :a].size\nend")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.start_with?("2:4: expected Int, got Nil"), e.message)
end
begin
  Calcite.from_source("#: (Integer) -> Integer\ndef f(n)\n  [nil, :a].size\nend")
  raise "accepted"
rescue Calcite::Error => e
  check(e.message.start_with?("3:4: expected Int, got Nil"), e.message)
end
puts "branch loop helper and error positions checked"

invalid = INVALID_INPUTS
invalid.each do |source, rbs|
  Calcite.from_source(source, rbs: rbs).definitions
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.match?(/\d+:/), e.message)
end
puts "#{invalid.size} invalid inputs rejected"

# Not only a position: a table in case/when must fail like `==` on a table.
{ "def f(n); t = {1 => 1}; case t\n  when {1 => 1} then n\n  else 0\n  end\nend" => "2:8: unsupported Hash operation ==",
  "def f(n); t = {1 => 1}; u = {1 => 1}; t == u ? n : 0; end" => "1:39: unsupported Hash operation ==" }.each do |source, message|
  Calcite.from_source(source).definitions
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.end_with?(message), e.message)
end

Dir.mktmpdir do |dir|
  cli = File.expand_path("bin/calcite")
  # Ruby dispatches [x, 0].max to Array even when the file defines its own max.
  shadow = "#{dir}/shadow"
  check(system(cli, "--roundtrip", "--proofs", "test/fixtures/shadow.lean",
               "test/fixtures/shadow.rb", shadow), "shadowed extrema")
  load "#{shadow}/out/rules.rb"
  [-10, 0, 42, 100, 101].each do |x|
    check(Rules.clamp_score(x) == x.clamp(0, 100), "incorrect clamp for #{x}")
  end

  bad = "#{dir}/bad.rb"
  File.write(bad, "def same(result); result + 0; end")
  false_proof = "#{dir}/False.lean"
  File.write(false_proof, "import Rules\ntheorem wrong : Rules.same 1 = 2 := by decide\n")
  log, status = Open3.capture2e(cli, "--roundtrip", "--proofs", false_proof, bad, "#{dir}/bad")
  check(!status.success? && log.include?("Proofs.lean:") && !File.exist?("#{dir}/bad/out"), log)
  puts "False theorem stopped generation of Ruby"

  unfinished = "#{dir}/unfinished"
  File.write(false_proof, <<~LEAN)
    import Rules
    set_option warn.sorry false
    private theorem missing : False := by sorry
    theorem wrong : Rules.same 1 = 2 := missing.elim
  LEAN
  log, status = Open3.capture2e(cli, "--roundtrip", "--proofs", false_proof, bad, unfinished)
  check(!status.success? && log.include?("depends on sorry") && !File.exist?("#{unfinished}/out"), log)
  log, status = Open3.capture2e("sh", "compile.sh", chdir: unfinished)
  check(!status.success? && log.include?("depends on sorry") && !File.exist?("#{unfinished}/out"), log)
  puts "Incomplete proofs stopped both the CLI and the rebuild script"

  log, status = Open3.capture2e(cli, "--roundtrip", bad, "#{dir}/plain")
  check(status.success? && log.include?("definitions only") && File.exist?("#{dir}/plain/out/rules.rb"), log)
  %w[pricing logic integers branches cases arrays blocks division strings helpers invoice recursion loops guarded_division guarded_arrays nullable nullable_strings tables pairs hashes string_hashes].each do |fixture|
    dest = "#{dir}/#{fixture}"
    src = "examples/#{fixture}.rb"
    proofs = fixture == "pricing" ? "Proofs.lean" : "examples/proofs/#{fixture}.lean"
    rbs = "examples/#{fixture}.rbs"
    options = File.exist?(rbs) ? ["--rbs", rbs] : []
    check(system(cli, "--roundtrip", *options, "--proofs", proofs, src, dest), fixture)
    if fixture == "pricing"
      %w[Rules.lean Proofs.lean out/rules.rb out/rules.rbs].each do |file|
        check(File.read(file) == File.read("#{dest}/#{file}"), "stale #{file}")
      end
    end
    # Only execute these trusted test fixtures, never arbitrary compiler inputs.
    original = Module.new
    original.module_eval(File.read(src), src)
    obj = fixture == "invoice" ? original.const_get(:Invoice) : Object.new.extend(original)
    Object.send(:remove_const, :Rules) if defined?(Rules)
    load "#{dest}/out/rules.rb"
    ints = [-(2**100), -5000, -1, 0, 1, 4999, 5000, 5001, 2**100]
    bools = [true, false]
    lists = [[], [0], [-1], [1, 1, -3], ints, [2**100, 2**100]]
    cases = case fixture
            when "pricing"
              { discounted: ints.product(ints), shipping: ints.product(bools),
                checkout: ints.product(ints, bools) }
            when "integers"
              { net: ints.product(ints), cap: ints.product(ints), distance: ints.product,
                sign: ints.product, common_step: ints.product(ints), shared_cycle: ints.product(ints), square: ints.product, next_after: ints.product,
                compound: ints.product, bounded: ints.product, swing: ints.product, in_band: ints.product(ints, ints), ordering: ints.product(ints) }
            when "branches"
              { adjust: ints.product(bools), scaled: ints.product }
            when "cases"
              { tier: (ints + [2, 3, 4, 5, 6, 7]).product, priority: ints.product(bools) }
            when "blocks"
              { offset: lists.product(ints), subtotal: lists.product(ints),
                valid: lists.product, overdue: lists.product,
                first_eligible: lists.product(ints), first_overdue: lists.product,
                discount_for: lists.product(ints), weighted_total: lists.product(ints),
                smallest_or_zero: lists.product, largest_or_zero: lists.product, range_width: lists.product,
                lowest: lists.product, highest: lists.product, occurrences: lists.product(ints), position: lists.product(ints), kept: lists.product(ints), kept_all: lists.product(ints), doubled: lists.product, ascending_prices: lists.product, descending_prices: lists.product, first_big: lists.product(ints), first_at: lists.product(ints), position_of: lists.product(ints),
                leading_small: lists.product(ints), after_small: lists.product(ints), closest_to: lists.product(ints), priciest_after_tax: lists.product(ints),
                qualifying: lists.product(ints), accumulate: lists.product(ints),
                adjusted_total: lists.product(ints), scaled_sum: lists.product(ints),
                affordable: lists.product(ints), settled: lists.product }
            when "arrays"
              { with_item: lists.product(ints), countdown_list: (-3..8).to_a.product, total: lists.product, append: lists.product(ints), backwards: lists.product,
                contains: lists.product(ints), count: lists.product, blank: lists.product,
                excluding: lists.product(lists), excluding_zero: lists.product, extended_without: lists.product, without_extended: lists.product, minus_item: lists.product(ints),
                shared: lists.product(lists), indexed_products: lists.product, indexed_gaps: lists.product, indexed_total: lists.product, combined: lists.product(lists), total_with: lists.product(ints), doubled_pair_list: ints.product, lowest_edge: lists.product, differences: lists.product, ascending?: lists.product, rises: lists.product, dot: lists.product(lists), pairwise_sums: lists.product(lists), dominates?: lists.product(lists), gap: lists.product(lists), products: lists.product(lists), agreements: lists.product(lists), triangle: (-3..8).to_a.product, repeated_steps: (-3..8).to_a.product, square_sum: (-3..12).to_a.product, instalments: (-3..12).to_a.product((-3..12).to_a), even_steps: (-3..12).to_a.product, total_between: (-3..12).to_a.product((-3..12).to_a), below: (-3..12).to_a.product, even_count: (-3..12).to_a.product((-3..12).to_a), mirrored: lists.product, doubled_items: lists.product, products_with_all: lists.product, zipped_count: lists.product(lists), spread: lists.product, kept_total: lists.product, split_counts: lists.product(ints), weighted: lists.product, numbered_total: lists.product,
                element_or: lists.product((-5..5).to_a, ints) }
            when "division"
              numbers = (ints + (-7..7).to_a).uniq.product
              { quotient: numbers, remainder: numbers, negative_quotient: numbers,
                negative_remainder: numbers, parity: numbers }
            when "strings"
              texts = ["", "a", "ab", "cab", "café", "é", "e\u0301", "🔷", "a\0b", "\"\\\n"]
              pairs = texts.product(texts)
              stexts = texts + [",", ",,", "a,b", "a,,b,,", ",a", "a b", "aab", "aaab", "ababab", "xabaabx", "a--b---c", "--", "café é é", "e\u0301,x", "🔷,🔷", "\n,a\n", "aabaab", "abaab"]
              wlists = [[], [""], ["a"], ["a", "", "bc"], ["bob", ""], ["café", "e\u0301"], ["x", "x"], ["hi", "there"], ["🔷", "cab", ""], ["b", "a", "b", "A"], ["é", "z", "e", "Z", "é"], ["ab", "a", "abc", ""], ["a\u0000b", "a", "a\u0000", "a\u0000b"], ["\u00e9", "e\u0301", "\u00e9", "e\u0301"]]
              ilists = [[], [0], [1, 2], [-3, 10, 7], [12, 100]]
              { join_label: pairs, display_label: texts.product, matching_edge: pairs,
                dashed: wlists.product, total_chars: wlists.product, shout: wlists.product, pick: wlists.product(ints),
                glued: wlists.product, any_blank?: wlists.product, short_count: wlists.product,
                same_as_greeting?: wlists.product, bang: texts.product, banged: wlists.product, listed?: wlists.product, unlisted?: wlists.product,
                staged: (-3..9).to_a.product, zero_or_none: (-3..3).to_a.product, assigned_names: (-3..3).to_a.product, greeting: [[]],
                parenthesised_empty?: wlists.product, branch_empty?: wlists.product(ints), single_item?: wlists.product(ints),
                has_letters?: stexts.product, has_fields?: stexts.product, no_letters?: stexts.product, some_fields?: stexts.product,
                chars_empty_paren?: stexts.product, fields_single?: stexts.product, first_name: wlists.product, last_name: wlists.product, name_at: wlists.product((-2..4).to_a), newest: wlists.product, last_field: stexts.product, first_length: wlists.product, concatenated: wlists.product, name_or_unknown: wlists.product((-6..6).to_a), top_two: wlists.product, bottom_two: wlists.product, head_names: wlists.product((-1..9).to_a), tail_names: wlists.product((-1..9).to_a), total_chars_weighted: wlists.product(ilists), name_scores: wlists.product(ilists), long_names_count: wlists.product(ilists), all_named_ages?: wlists.product(ilists), some_named_age?: wlists.product(ilists), no_named_age?: wlists.product(ilists), known_name?: wlists.product(["a", "", "x", "ab", "b", "é"]), name_count: wlists.product(["a", "", "x", "ab", "b"]), name_position: wlists.product(["a", "", "x", "ab", "cab", "b"]), name_slot: wlists.product(["a", "", "x", "ab", "cab", "b"]), after_first: wlists.product, first_three: wlists.product, take_names: wlists.product((-1..5).to_a), drop_names: wlists.product((-1..5).to_a), appended: wlists.product(texts), sorted_names: wlists.product, distinct_first: wlists.product, distinct_names: wlists.product, alphabetical_first: wlists.product, repeated: texts.product((-1..3).to_a), pushed: texts.product((-1..3).to_a), with_name: wlists.product(texts), bracketed: wlists.product, pair_joined: stexts.product(stexts), mixed_size: stexts.product((-1..2).to_a), id_list: ilists.product, labels: ilists.product, parity_names: ilists.product, countdown_text: (-1..4).map { |i| [i] }, digit_count: ilists.product, emptied_after: wlists.product((-1..4).to_a), emptied_counted: wlists.product((-1..4).to_a), cleared: wlists.product, same_chars?: stexts.product(stexts), split_bab: stexts.product, backwards: wlists.product, palindromic?: wlists.product, flipped_path: stexts.product + ["usr/local/bin", "/a/", "a//b", "/"].map { |t| [t] },
                split_commas: stexts.product, split_ab: stexts.product, split_aab: stexts.product, split_dashes: stexts.product,
                split_accent: stexts.product, letters: stexts.product, spaced: stexts.product, field_count: stexts.product, longer_than: wlists.product(ints), words_after: wlists.product,
                contains_text: pairs, quote: texts.product, characters: texts.product,
                before_m: texts.product, ordered: pairs, after_m: texts.product, at_least: pairs,
                price_label: texts.product(ints), digits: ints.product,
                receipt: texts.product(ints), backwards_text: texts.product, compare_text: pairs, plain_quote: texts.product, empty_text: [[]] }
            when "helpers"
              { delivery: ints.product(bools), free?: ints.product(bools), qualified?: ints.product, each_cons: ints.product, next_window: ints.product }
            when "invoice"
              modes = %w[pickup express standard]
              carts = lists + [[4999], [4999, 1], [5001], [2500, 2500, -1]]
              { total: carts.product(modes), tax: ints.product, shipping: ints.product(modes), each_cons: ints.product, next_window: ints.product }
            when "recursion"
              small = (-3..12).to_a
              { factorial: small.product, sum_to: small.product, even_steps?: small.product,
                power: [-2, 0, 3, 10].product(small) }
            when "loops"
              small = (-3..12).to_a
              { triangle: small.product, countdown_product: small.product,
                stride_sum: small.product, doubled_total: small.product(small).map { |a, _| [a % 8] }.uniq,
                doubled_total_loop1: small.product, first_steps: small.product, grouped_steps: small.product,
                times_total: small.product, stride_cost: small.product(small), range_sum: small.product(small),
                countdown_total: small.product, shadow_total: small.product, two_passes: small.product }
            when "pairs"
              small = (-4..4).to_a
              pairs = small.product(small)
              carts = [[], [[1, 2]], [[3, 4], [-2, 5], [0, 9]], [[7, -1], [2, 2]], [[2, 3], [3, 2], [6, 1]]]
              entries = [[], [["a", 1]], [["bob", 30], ["al", 17], ["cy", 30]], [["é", 18], ["x", 2]], [["e\u0301", 18], ["", 18]]]
              { invoice_total: carts.product, line_totals: carts.product, priced_lines: carts.product(small),
                all_stocked?: carts.product, discounted: carts.product(small), priced_positions: [[], [5], [3, -2, 8]].product,
                paired_up: [[], [5], [3, -2, 8]].product, same_lines: carts.product, discounted_total: carts.product(small), stocked_lines: carts.product, line_count: carts.product,
                any_lines?: carts.product, costly_total: carts.product(small), reversed_lines: carts.product, first_price: carts.product,
                last_total: carts.product, line_at: carts.product(small), head_price: carts.product, priciest_line: carts.product, cheapest_line: carts.product,
                first_stocked: carts.product, priciest_price: carts.product, stocked_price: carts.product, maybe_line: small.product(small), neighbours: [[], [4], [1, 2, 3], [3, -1, 3]].product, steps: [[], [4], [1, 2, 3], [3, -1, 3]].product, line_price: [[nil], [[3, 4]], [[-2, 5]]], entry_name: [[["bob", 3]], [["é", 0]]], kept_entry: [[["bob", 3], 0], [["é", 0], 2], [["", -1], 5]], longest_pair: [[[], []], [["ab", "c", "de"], ["x", "yz", "w"]], [["a", "bb", "c"], ["b", "a", "d"]], [["a", "a"], ["a", "a"]], [["é", "e\u0301"], ["é", "é"]]], same_names: [[[], []], [["a", "b"], ["a", "c"]], [["a"], []], [["ab", "c", "d"], ["x", "yz", "w"]], [["é", "e\u0301"], ["é", "é"]], [["x", "x"], ["x", "x"]], [["", ""], ["", "a"]]], longer_than_partner: [[[], []], [["a", "b"], ["a", "c"]], [["a"], []], [["ab", "c", "d"], ["x", "yz", "w"]], [["é", "e\u0301"], ["é", "é"]], [["x", "x"], ["x", "x"]], [["", ""], ["", "a"]]], paired_names: [[[], []], [["a", "b"], ["a", "c"]], [["a"], []], [["ab", "c", "d"], ["x", "yz", "w"]], [["é", "e\u0301"], ["é", "é"]], [["x", "x"], ["x", "x"]], [["", ""], ["", "a"]]], all_alike?: [[[], []], [["a", "b"], ["a", "c"]], [["a"], []], [["ab", "c", "d"], ["x", "yz", "w"]], [["é", "e\u0301"], ["é", "é"]], [["x", "x"], ["x", "x"]], [["", ""], ["", "a"]]], shortest_pair: [[[], []], [["a", "b"], ["a", "c"]], [["a"], []], [["ab", "c", "d"], ["x", "yz", "w"]], [["é", "e\u0301"], ["é", "é"]], [["x", "x"], ["x", "x"]], [["", ""], ["", "a"]]], first_other: [[[]], [[["a", "b"]]], [[["é", ""], ["x", "y"]]]], youngest_entry: [[[], []], [["a", "b"], [1, 2]], [["a"], []], [["a", "é"], [5]], [["x", "x"], [0, 0]], [["bob", "al", "cy"], [30, 17, 17]], [["é", "e\u0301", ""], [18, 18, 3]]], first_minor: [[[], []], [["a", "b"], [1, 2]], [["a"], []], [["a", "é"], [5]], [["x", "x"], [0, 0]], [["bob", "al", "cy"], [30, 17, 17]], [["é", "e\u0301", ""], [18, 18, 3]]], non_adults: [[[], []], [["a", "b"], [1, 2]], [["a"], []], [["a", "é"], [5]], [["x", "x"], [0, 0]], [["bob", "al", "cy"], [30, 17, 17]], [["é", "e\u0301", ""], [18, 18, 3]]], adult_count: [[[], []], [["a", "b"], [1, 2]], [["a"], []], [["a", "é"], [5]], [["x", "x"], [0, 0]], [["bob", "al", "cy"], [30, 17, 17]], [["é", "e\u0301", ""], [18, 18, 3]]], entry_age: [[["bob", 3]], [["", -2]]], entry_label: [[["bob", 3]], [["é", 0]], [["", -2]]], name_pair_swap: [[["a", "b"]], [["é", ""]]],
                roster: [[[], []], [["a", "b"], [1, 2]], [["a"], []], [["a", "é"], [5]], [["x", "x"], [0, 0]]],
                roster_size: [[[], []], [["a", "b"], [1, 2]], [["a"], []], [["a", "é"], [5]]],
                roster_total: entries.map { |e| [e] }, first_entry_name: entries.map { |e| [e] }, last_entry_age: entries.map { |e| [e] },
                entry_name_at: entries.product((-1..4).to_a), eldest: entries.map { |e| [e] }, eldest_name: entries.map { |e| [e] }, adults: entries.map { |e| [e] },
                swap: pairs.map { |p| [p] }, add_pairs: pairs.product(pairs), pair_total: pairs.map { |p| [p] },
                split_amount: small.product(small), share_and_rest: small.product(small), ordered: small.product(small),
                halve_pair: pairs.product(small), wrapped: small.product(small), choose: small.product(small, small),
                pick: small.product(pairs), depth: (-2..12).to_a.product, climb: (-2..12).to_a.product, chain: small.product(small) }
            when "guarded_division"
              small = (-7..7).to_a
              { average: small.product(small), share: small.product(small),
                divisible?: small.product(small), per_item: small.product(small),
                remainder_of: small.product(small), floor_div: small.product(small),
                split_time: small.product(small), floor_pair: small.product(small) }
            when "guarded_arrays"
              idx = (-3..5).to_a
              { element: lists.product(idx), head_or: lists.product(ints), last_or_zero: lists.product,
                smallest: lists.product, largest_or: lists.product(ints), distinct_count: lists.product,
                ascending: lists.product, distinct: lists.product, zeroth: lists.product,
                lookup: lists.product(idx), first_distinct: lists.product,
                head_two: lists.product, top: lists.product(idx), skip_total: lists.product(idx),
                head_n: lists.product(idx), tail_two: lists.product, tail_n: lists.product(idx),
                spin: lists.product(idx), next_in_line: lists.product, repeated: lists.product(idx),
                echoed: ["", "ab", "é"].product(idx), tripled: lists.product, cheapest: lists.product(idx), priciest: lists.product(idx),
                largest_plus_one: lists.product }
            when "nullable"
              { cheapest: lists.product, newest: lists.product, head_or: lists.product(ints),
                positive_or_nil: ints.product, label: lists.product, unwrap_or: ([nil] + ints).product(ints),
                same_head?: lists.product(lists), missing?: lists.product, absent?: ([nil] + ints).product,
                increment: lists.product, share: lists.product, rank: [1, 2, 3, -1].product,
                first_zero?: lists.product, last_index: lists.product((-1..4).to_a) }
            when "nullable_strings"
              codes = [nil, "", "a", "SAVE", "é"]
              names = [[], [""], ["a"], ["a", "b"], ["", "x"]]
              { coupon_label: codes.product, non_empty: ["", "a", "é"].product, first_name: names.product,
                last_name_or: names.product(["z", ""]), blank?: codes.product, same_code?: codes.product(codes),
                no_code?: codes.product, code_or: codes.product(codes), code_length: codes.product, known_name: names.product }
            when "tables"
              keys = (-1..5).to_a
              { rate: keys.product, known_tier?: keys.product, discount: keys.product(ints),
                surcharge: keys.product(ints), signed: keys.product, none_found: keys.product,
                banded: keys.product(ints), margin: keys.product(ints),
                tiered_total: (-1..8).to_a.product }
            when "hashes"
              rates = [{}, { 1 => 100 }, { 1 => 50, 2 => 200, -1 => 7 }, { 2**100 => 3, 0 => -4 }]
              keys = [-1, 0, 1, 2, 3, 2**100]
              { rate_for: rates.product(keys), priced: rates.product(keys, ints), table_size: rates.product,
                no_rates?: rates.product, local_rate: rates.product(keys),
                base_rates: [[]], rates_for: bools.product, same_rates: rates.product, rate_of: keys.product, fixed_rate: keys.product }
            when "string_hashes"
              fees = [{}, { "US" => 5 }, { "US" => 5, "" => 2, "é" => -3 }, { "JP" => 2**70 }]
              names = [{}, { "a" => "x" }, { "" => "empty", "é" => "accent" }]
              tiers = [{}, { 1 => "gold" }, { 2 => "", -1 => "neg" }]
              countries = ["US", "", "é", "JP", "us"]
              { fee_for: fees.product(countries), shipping: fees.product(countries, ints), country_count: fees.product,
                no_fees?: fees.product, label_for: names.product(["a", "", "é", "zz"]), known_label?: names.product(["a", "", "é", "zz"]),
                tier_name: tiers.product([1, 2, -1, 0]), same_fees: fees.product, both_fees: fees.product(fees, countries) }
            when "logic"
              { magnitude: ints.product, active: ints.product(bools) }
            end
    cases.each do |name, rows|
      rows.each do |args|
        expected = obj.public_send(name, *args)
        actual = Rules.public_send(name, *args)
        check(expected.eql?(actual), "#{name}(#{args.inspect}): #{expected} != #{actual}")
      end
      puts "#{name}: #{rows.size} matched"
    end
  end
  # Not in the loop above: the original and the compiled module each define their own User class.
  shop = "#{dir}/records"
  check(system(cli, "--roundtrip", "--rbs", "examples/records.rbs", "--proofs", "examples/proofs/records.lean",
               "examples/records.rb", shop), "records")
  original = Module.new
  original.module_eval(File.read("examples/records.rb"), "examples/records.rb")
  old = original.const_get(:Shop)
  Object.send(:remove_const, :Rules) if defined?(Rules)
  load "#{shop}/out/rules.rb"
  names = ["", "Ann", "é"]
  count = 0
  names.product([-1, 0, 17, 18, 2**70], [true, false], [-5, 0, 999, 1000]).each do |name, age, member, price|
    before = old::User.new(name: name, age: age, member: member)
    after = Rules::User.new(name: name, age: age, member: member)
    { adult?: [], discount: [price], label: [] }.each do |method, rest|
      check(old.public_send(method, before, *rest).eql?(Rules.public_send(method, after, *rest)), "#{method} #{before.inspect}")
      count += 1
    end
    check(Rules.same_user(after) == after, "same_user #{after.inspect}")
    check(old.birthday(before).to_h == Rules.birthday(after).to_h, "birthday #{before.inspect}")
    check(old.rename(before, "x#{name}").to_h == Rules.rename(after, "x#{name}").to_h, "rename #{before.inspect}")
    check(old.same_person?(before, before) == Rules.same_person?(after, after), "same_person? #{before.inspect}")
    [["#{name}x", age, member], [name, age + 1, member], [name, age, !member], [name.dup, age, member]].each do |n2, a2, m2|
      check(old.same_person?(before, old::User.new(name: n2, age: a2, member: m2)) ==
            Rules.same_person?(after, Rules::User.new(name: n2, age: a2, member: m2)), "same_person? #{before.inspect} #{n2.inspect}")
    end
    check(old.different?(before, old::User.new(name: name, age: age + 1, member: member)) ==
          Rules.different?(after, Rules::User.new(name: name, age: age + 1, member: member)), "different? #{before.inspect}")
    check(old.guest(name).to_h == Rules.guest(name).to_h, "guest #{name.inspect}")
  end
  check(Rules::User.members == old::User.members, "record fields")
  puts "records: #{count} matched"
  # Not in the loop above: each module defines its own Line class, so the lines are built twice.
  cart = "#{dir}/record_lists"
  check(system(cli, "--roundtrip", "--rbs", "examples/record_lists.rbs", "--proofs", "examples/proofs/record_lists.lean",
               "examples/record_lists.rb", cart), "record lists")
  original = Module.new
  original.module_eval(File.read("examples/record_lists.rb"), "examples/record_lists.rb")
  old = original.const_get(:Cart)
  Object.send(:remove_const, :Rules) if defined?(Rules)
  load "#{cart}/out/rules.rb"
  rows = [["", 0, 0, true], ["a", 5, 10, false], ["é", -3, 1, true], ["b", 0, 0, false], ["a", 2**70, 12, true], ["c", 7, -2, false]]
  lists = [[], [rows[0]], [rows[1]], [rows[1], rows[2]], [rows[2], rows[3], rows[4]], rows, [rows[5], rows[1]]]
  build = ->(mod, list) { list.map { |sku, price, quantity, taxable| mod::Line.new(sku: sku, price: price, quantity: quantity, taxable: taxable) } }
  flat = ->(lines) { lines.map(&:to_h) }
  matched = 0
  lists.each do |list|
    a = build.call(old, list)
    b = build.call(Rules, list)
    %i[subtotal taxable_total skus quantities bulk_count all_in_stock? any_free? none_negative? line_count empty_cart? has_lines?].each do |name|
      check(old.public_send(name, a).eql?(Rules.public_send(name, b)), "#{name} #{list.inspect}")
      matched += 1
    end
    [-5, 0, 10, 100].each do |percent|
      check(flat.call(old.discounted(a, percent)) == flat.call(Rules.discounted(b, percent)), "discounted #{percent} #{list.inspect}")
    end
    check(flat.call(old.without_empty(a)) == flat.call(Rules.without_empty(b)), "without_empty #{list.inspect}")
    %i[cheapest priciest last_line alphabetical_first].each do |name|
      check(old.public_send(name, a)&.to_h == Rules.public_send(name, b)&.to_h, "#{name} #{list.inspect}")
      matched += 1
    end
    ["a", "", "é", "zz"].each do |sku|
      check(old.find_sku(a, sku)&.to_h == Rules.find_sku(b, sku)&.to_h, "find_sku #{sku.inspect} #{list.inspect}")
      check(old.restock(a, sku)&.to_h == Rules.restock(b, sku)&.to_h, "restock #{sku.inspect} #{list.inspect}")
      check(old.price_of(a, sku) == Rules.price_of(b, sku), "price_of #{sku.inspect} #{list.inspect}")
      check(old.missing?(a, sku) == Rules.missing?(b, sku), "missing? #{sku.inspect} #{list.inspect}")
      matched += 4
    end
    check(old.first_sku(a) == Rules.first_sku(b), "first_sku #{list.inspect}")
    opts_a = [nil, a.first]
    opts_b = [nil, b.first]
    opts_a.zip(opts_b).product(opts_a.zip(opts_b)).each do |(x, y), (x2, y2)|
      check(old.same_line?(x, x2) == Rules.same_line?(y, y2), "same_line? #{list.inspect}")
    end
    opts_a.zip(opts_b).each { |x, y| check(old.no_line?(x) == Rules.no_line?(y), "no_line? #{list.inspect}") }
    lists.each do |other|
      a2 = build.call(old, other)
      b2 = build.call(Rules, other)
      check(old.same_cart?(a, a2) == Rules.same_cart?(b, b2), "same_cart? #{list.inspect} #{other.inspect}")
      check(old.changed?(a, a2) == Rules.changed?(b, b2), "changed? #{list.inspect} #{other.inspect}")
    end
  end
  puts "record lists: #{matched} matched"
end

require_relative "comparison"
