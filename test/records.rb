require "tmpdir"
require_relative "../lib/calcite"
require_relative "../lib/calcite/front"

source = File.read("examples/records.rb")
signature = File.read("examples/records.rbs")
lean = Calcite.from_source(source, rbs: signature).definitions
raise lean unless lean.include?("structure User where\n  «name» : String\n  «age» : Int\n  «member» : Bool\n")
raise lean unless lean.include?("«adult?» (v_user : Rules.User) : Bool")

shop = "module Shop\n  User = Data.define(:name, :age)\n  def self.age_of(u); u.age; end\nend"
rbs = "module Shop\n  class User < Data\n    attr_reader name: String\n    attr_reader age: Integer\n  end\n  def self.age_of: (User) -> Integer\nend"
raise "records baseline" unless Calcite.from_source(shop, rbs: rbs).definitions.include?("(v_u.«age»)")
# Not only `User`: RBS may print the name as written, qualified.
qualified = rbs.sub("(User)", "(::Shop::User)")
raise "qualified name" unless Calcite.from_source(shop, rbs: qualified).definitions.include?("Rules.User")

{
  [shop, nil] => "needs `class User < Data`",
  [shop, rbs.sub("name: String\n    attr_reader age: Integer", "age: Integer\n    attr_reader name: String")] => "in order",
  [shop, rbs.sub("age: Integer", "age: Array[Integer]")] => "unsupported record field type",
  [shop, rbs.sub("  end\n", "    def twice: () -> Integer\n  end\n")] => "in order",
  [shop, rbs.sub("class User < Data", "class User < Struct")] => "expected class User < Data",
  [shop, rbs.sub("class User", "class Other")] => "unknown record Other",
  [shop, rbs.sub("(User)", "(Other)")] => "unsupported RBS type",
  [shop.sub("u.age", "u.size"), rbs] => "unsupported record operation size",
  [shop.sub("u.age", "u.age(1)"), rbs] => "unsupported record operation age",
  [shop.sub("u.age", "case u\n when u then 1\n else 0\n end"), rbs] => "unsupported record operation ==",
  [shop.sub("  def self", "  User = 42\n  def self"), rbs] => "duplicate constant",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :mk)"), rbs.sub("age:", "mk:")] => "expected a symbol field",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :initialize)"), rbs.sub("age:", "initialize:")] => "expected a symbol field",
  [shop.gsub("User", "Type"), rbs.gsub("User", "Type")] => "expected a CamelCase record name",
  [shop.gsub("User", "Integer"), rbs.gsub("User", "Integer")] => "expected a CamelCase record name",
  [shop, rbs.sub("(User)", "(::User)")] => "unsupported RBS type",
  [shop, rbs.sub("attr_reader age", "attr_reader self.age")] => "in order",
  [shop, rbs.sub("class User < Data", "class User < Data[Integer]")] => "expected class User < Data",
  [shop.gsub("User", "Lydite"), rbs.gsub("User", "Lydite")] => "expected a CamelCase record name",
  [shop.gsub("User", "ENTRYPOINTS"), rbs.gsub("User", "ENTRYPOINTS")] => "expected a CamelCase record name",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :members)"), rbs.sub("age:", "members:")] => "expected a symbol field",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :end)"), rbs.sub("age:", "end:")] => "expected a symbol field",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :with)"), rbs.sub("age:", "with:")] => "expected a symbol field",
  [shop.sub("  User =", "  Data = 1\n  User ="), rbs] => "expected integer constant",
  [shop, "use Other::User\n#{rbs}"] => "directives",
  [shop, rbs.sub("attr_reader age", "private attr_reader age")] => "in order",
  [shop.sub("u.age", "(u).zip"), rbs] => "unsupported record operation zip",
  [shop.sub("u.age", "id(u).split"), rbs.sub("end\n", "def self.id: (User) -> User\nend\n")] => "",
  [shop.sub("u.age", "User.new(name: \"a\")").sub("-> Integer", "-> User"), rbs.sub("-> Integer", "-> User")] => "missing field age",
  [shop.sub("u.age", "User.new(name: \"a\", age: 1, size: 2)"), rbs.sub("-> Integer", "-> User")] => "unknown field size",
  [shop.sub("u.age", "User.new(name: \"a\", name: \"b\", age: 1)"), rbs.sub("-> Integer", "-> User")] => "duplicate field name",
  [shop.sub("u.age", "User.new(\"a\", age: 1)"), rbs.sub("-> Integer", "-> User")] => "not both",
  [shop.sub("u.age", "User.new(\"a\")"), rbs.sub("-> Integer", "-> User")] => "expected 2 arguments",
  [shop.sub("u.age", "User.new(\"a\", \"b\")"), rbs.sub("-> Integer", "-> User")] => "expected Int, got String",
  [shop.sub("u.age", "User.new(**u)"), rbs.sub("-> Integer", "-> User")] => "expected a field: value pair",
  [shop.sub("u.age", "User.new({ name: \"a\", age: 1 })"), rbs.sub("-> Integer", "-> User")] => "expected 2 arguments",
  [shop.sub("u.age", "User.new(*u, 1)"), rbs.sub("-> Integer", "-> User")] => "unsupported",
  [shop.sub("u.age", "User.new(name:, age:)"), rbs.sub("-> Integer", "-> User")] => "unsupported",
  [shop.sub("u.age", "User.new(\"a\", User.new(\"b\", 1))"), rbs.sub("-> Integer", "-> User")] => "expected Int, got Rules.User",
  [shop.sub("u.age", "User.new(\"a\", 1).zip"), rbs.sub("-> Integer", "-> User")] => "unsupported record operation zip",
  [shop.sub("u.age", "User.new(*u)"), rbs.sub("-> Integer", "-> User")] => "expected 2 arguments",
  [shop.sub("u.age", "User.new(\"a\", 1) { }"), rbs.sub("-> Integer", "-> User")] => "unsupported block",
  [shop.sub("u.age", "Other.new(1)"), rbs.sub("-> Integer", "-> User")] => "",
  [shop.sub("u.age", "Shop::User.new(\"a\", 1)"), rbs.sub("-> Integer", "-> User")] => "",
  [shop.sub("u.age", "User.new(\"a\", 1)"), rbs.sub("-> Integer", "-> Integer")] => "expected Int, got Rules.User",
  [shop.sub("u.age", "u.age == u"), rbs] => "expected Int, got Rules.User",
  [shop.sub("u.age", "u == 1").sub("-> Integer", "-> bool"), rbs.sub("-> Integer", "-> bool")] => "expected Rules.User, got Int",
  [shop.sub("u.age", "u.equal?(u)").sub("-> Integer", "-> bool"), rbs.sub("-> Integer", "-> bool")] => "unsupported record operation equal?",
  [shop.sub("u.age", "u.with(*u)"), rbs.sub("-> Integer", "-> User")] => "with takes keyword arguments",
  [shop.sub("u.age", "u.with(age:)"), rbs.sub("-> Integer", "-> User")] => "unsupported implicit_node",
  [shop.sub("u.age", "u.with(**u)"), rbs.sub("-> Integer", "-> User")] => "expected a field: value pair",
  [shop.sub("u.age", "u == v").sub("(u)", "(u, v)").sub("User = Data.define(:name, :age)", "User = Data.define(:name, :age)\n  Pet = Data.define(:name)"), rbs.sub("(User) -> Integer", "(User, Pet) -> bool").sub("  end\n", "  end\n  class Pet < Data\n    attr_reader name: String\n  end\n")] => "expected Rules.User, got Rules.Pet",
  [shop.sub("u.age", "u.eql?(u)").sub("-> Integer", "-> bool"), rbs.sub("-> Integer", "-> bool")] => "unsupported record operation eql?",
  [shop.sub("u.age", "u.with"), rbs.sub("-> Integer", "-> User")] => "with takes keyword arguments",
  [shop.sub("u.age", "u.with(1)"), rbs.sub("-> Integer", "-> User")] => "with takes keyword arguments",
  [shop.sub("u.age", "u.with(size: 1)"), rbs.sub("-> Integer", "-> User")] => "unknown field size",
  [shop.sub("u.age", "u.with(age: 1, age: 2)"), rbs.sub("-> Integer", "-> User")] => "duplicate field age",
  [shop.sub("u.age", "u.with(age: \"x\")"), rbs.sub("-> Integer", "-> User")] => "expected Int, got String",
  [shop.sub("u.age", "u.with(age: 1) { }"), rbs.sub("-> Integer", "-> User")] => "with takes keyword arguments",
  [shop.sub("def self.age_of(u)", "def self.age_of(u, v)"), rbs] => "expected 1 required positional parameters",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :name)"), rbs] => "duplicate field",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, \"age\")"), rbs] => "expected a symbol field",
  [shop.sub("Data.define(:name, :age)", "Data.define"), rbs] => "expected Data.define",
  [shop.sub("Data.define(:name, :age)", "Data.define(:name, :age) { }"), rbs] => "no block",
  [shop.sub("Data.define(:name, :age)", "Struct.new(:name, :age)"), rbs] => "expected integer constant",
  [shop.gsub("User", "List"), rbs.gsub("User", "List")] => "expected a CamelCase record name",
  ["User = Data.define(:name)\ndef age_of(u); 1; end", nil] => "expected a method definition",
  ["class Object\n  class User < Data\n    attr_reader name: String\n  end\nend", nil] => "expected a method definition"
}.each do |(code, signatures), message|
  Calcite.from_source(code, rbs: signatures).definitions
  raise "accepted #{code} with #{signatures}"
rescue Calcite::Error => e
  raise "#{e.message} lacks #{message}" unless e.message.include?(message)
end

# Not compared yet: Before.User and Rules.User would be different Lean types.
begin
  Calcite.from_source(shop, rbs: rbs).compare(Calcite::Front.load(shop, rbs: rbs))
  raise "compared records"
rescue Calcite::Error => e
  raise e.message unless e.message.include?("comparing records")
end
# Not an error: a field may share a name with a built-in operation.
shadow = shop.sub("Data.define(:name, :age)", "Data.define(:name, :age, :zip, :split)").sub("u.age", "u.zip + u.split")
shadow_rbs = rbs.sub("    attr_reader age: Integer\n", "    attr_reader age: Integer\n    attr_reader zip: Integer\n    attr_reader split: Integer\n")
projected = <<~RUBY
  module Shop
    User = Data.define(:name, :zip, :split)
    def self.same(u); u; end
    def self.pick(u); (u).zip + same(u).split; end
  end
RUBY
projected_rbs = <<~RBS
  module Shop
    class User < Data
      attr_reader name: String
      attr_reader zip: Integer
      attr_reader split: Integer
    end
    def self.same: (User) -> User
    def self.pick: (User) -> Integer
  end
RBS
text = Calcite.from_source(projected, rbs: projected_rbs).definitions
raise text unless text.include?("«same» v_u).«split»")
conditional = projected.sub("(u).zip + same(u).split", "(u.zip > 1 ? u : same(u)).zip + (case u.zip\n    when 1 then u\n    else u\n    end).split").sub("def self.same(u); u; end", "def self.same(u); u; end")
text = Calcite.from_source(conditional, rbs: projected_rbs.sub("-> Integer", "-> Integer")).definitions
raise text unless text.include?(".«zip»") && text.include?(".«split»")
built = Calcite.from_source(shop.sub("u.age", "User.new(age: 1, name: \"a\")"), rbs: rbs.sub("-> Integer", "-> User")).definitions
raise built unless built.include?('(Rules.User.mk "a" (1 : Int))')
fresh = Calcite.from_source(shop.sub("u.age", "User.new(name: \"a\", age: 7).age"), rbs: rbs).definitions
raise fresh unless fresh.include?("(Rules.User.mk \"a\" (7 : Int)).«age»")
with_eq = Calcite.from_source(shop.sub("u.age", "u.with(age: 1) == u").sub("-> Integer", "-> bool"), rbs: rbs.sub("-> Integer", "-> bool")).definitions
raise with_eq unless with_eq.include?("(decide (({ v_u with «age» := (1 : Int) }) = v_u))")
negated = Calcite.from_source(shop.sub("u.age", "u != u").sub("-> Integer", "-> bool"), rbs: rbs.sub("-> Integer", "-> bool")).definitions
raise negated unless negated.include?("(!(decide (v_u = v_u)))")
kept = Calcite.from_source(projected.sub("(u).zip + same(u).split", "u.with(zip: 1).zip + u.with(split: 2).split"), rbs: projected_rbs).definitions
raise kept unless kept.include?(".«zip»")
raise "field zip" unless Calcite.from_source(shadow, rbs: shadow_rbs).definitions.include?("(v_u.«zip»)")
# Not a prefix: the declarations may come in either order.
reversed = "module Shop\n  def self.age_of: (User) -> Integer\n#{rbs.sub(/\Amodule Shop\n/, "").sub(/  def self.*\n/, "")}"
raise "declaration order" unless Calcite.from_source(shop, rbs: reversed).definitions.include?("structure User")
# Not a first, last, find or min_by: a list of records has blocks and sizes only, and every other call says so.
shop_list = lambda do |body, signature|
  [shop.sub("def self.age_of(u); u.age; end", "def self.age_of(us)\n    #{body}\n  end"),
   rbs.sub("def self.age_of: (User) -> Integer", "def self.age_of: #{signature}")]
end
list_ok = shop_list.call("us.select { |u| u.age > 1 }.map { |u| u.name }.size", "(Array[User]) -> Integer")
raise "list chain" unless Calcite.from_source(list_ok.first, rbs: list_ok.last).definitions.include?(".filter (fun (v_u : Rules.User)")
nested = shop_list.call("x = 3\n    us.sum { |u| us.sum { |u| u.age } + u.age } + x", "(Array[User]) -> Integer")
raise "nested blocks" unless Calcite.from_source(nested.first, rbs: nested.last).definitions.include?("v_u.«age»")
finders = shop_list.call("u = us.min_by { |x| x.age }\n    u.nil? ? 0 : u.age", "(Array[User]) -> Integer")
found = Calcite.from_source(finders.first, rbs: finders.last).definitions
raise "narrowed finder" unless found.include?("Rules.User.mk \"\" (0 : Int)") && found.include?("m_best")
qualified_option = shop_list.call("us.first", "(Array[::Shop::User]) -> ::Shop::User?")
raise "qualified option" unless Calcite.from_source(qualified_option.first, rbs: qualified_option.last).definitions.include?("Option Rules.User")
# Not one-sided: a record and a record? compare the same both ways round, and nil beside a record too.
[["u == v", "(User, User?) -> bool", "(some v_u) == v_v"], ["v == u", "(User, User?) -> bool", "v_v == (some v_u)"],
 ["u != v", "(User, User?) -> bool", "(some v_u) != v_v"], ["u == nil", "(User) -> bool", "(some v_u) == (none : Option Rules.User)"]].each do |body, signature, term|
  args = signature.start_with?("(User, User?)") ? "u, v" : "u"
  both = shop.sub("def self.age_of(u); u.age; end", "def self.age_of(#{args}); #{body}; end")
  lean = Calcite.from_source(both, rbs: rbs.sub("def self.age_of: (User) -> Integer", "def self.age_of: #{signature}")).definitions
  raise "#{body}: #{lean}" unless lean.include?(term)
end
# Not EQUATABLE alone: a helper without a signature makes inference guess, and a declared record is a valid guess.
helper = shop.sub("def self.age_of(u); u.age; end", "def self.step(x); x + 1; end\n  def self.age_of(u, b); n = step(1); b ? u : User.new(name: \"a\", age: n); end")
helper_rbs = rbs.sub("def self.age_of: (User) -> Integer", "def self.age_of: (User, bool) -> User?")
raise "helper inference" unless Calcite.from_source(helper, rbs: helper_rbs).definitions.include?("Option Rules.User")
qualified_list = Calcite.from_source(list_ok.first, rbs: list_ok.last.sub("(Array[User])", "(Array[::Shop::User])")).definitions
raise "qualified list" unless qualified_list.include?("List Rules.User")
{
  ["us.sum(5) { |u| u.age }", "(Array[User]) -> Integer"] => "unsupported block call",
  ["us.first.age", "(Array[User]) -> Integer"] => "unsupported Option Rules.User operation age",
  ["us.find { |u| u.age > 1 }.age", "(Array[User]) -> Integer"] => "unsupported Option Rules.User operation age",
  ["us.first ? 1 : 0", "(Array[User]) -> Integer"] => "expected Bool, got Option Rules.User",
  ["us.first", "(Array[User]) -> User"] => "expected Rules.User, got Option Rules.User",
  ["us.min_by { |u| u.age > 1 }", "(Array[User]) -> User?"] => "expected Int, got Bool",
  ["us.first < us.last", "(Array[User]) -> bool"] => "unsupported Option Rules.User operation <",
  ["u = us.first\n    return 0 if u.nil?\n    u = us.last\n    u.age", "(Array[User]) -> Integer"] => "unsupported Option Rules.User operation age",
  ["0", "(Array[User??]) -> Integer"] => "Syntax error",
  ["(us.empty? ? nil : us.first).age", "(Array[User]) -> Integer"] => "unsupported Option Rules.User operation age",
  ["us[0].age", "(Array[User]) -> Integer"] => "unsupported array of records operation []",
  ["us.sort.size", "(Array[User]) -> Integer"] => "unsupported array of records operation sort",
  ["us.sum { |u| u }", "(Array[User]) -> Integer"] => "expected Int, got Rules.User",
  ["us.map { |u| u.age > 1 }.size", "(Array[User]) -> Integer"] => "expected an Integer, String or record block result",
  ["us.sum { |u, v| u.age }", "(Array[User]) -> Integer"] => "expected one explicit block parameter",
  ["us.sum { |u| u.nope }", "(Array[User]) -> Integer"] => "unsupported record operation nope",
  ["us.map { |u| u.name }", "(Array[User]) -> Array[Integer]"] => "expected List Int, got List String",
  ["0", "(Array[Array[User]]) -> Integer"] => "unsupported RBS type",
  ["0", "(Array[User?]) -> Integer"] => "unsupported RBS type"
}.each do |(body, signature), message|
  source, list_rbs = shop_list.call(body, signature)
  begin
    Calcite.from_source(source, rbs: list_rbs)
    raise "accepted #{body}"
  rescue Calcite::Error => e
    raise "#{body}: #{e.message}" unless e.message.include?(message)
  end
end
puts "Record inputs checked"
