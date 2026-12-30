require_relative "../lib/calcite"
require_relative "../lib/calcite/front"

rbs = "class Object\n  def f: (Hash[Integer, Integer], Integer) -> Integer\nend"
source = "def f(h, k); h.fetch(k, 0); end"
text = Calcite.from_source(source, rbs: rbs).definitions
raise text unless text.start_with?("import Std.Data.HashMap\n") && text.include?("(v_h : Std.HashMap Int Int)")
raise "plain files need no import" if Calcite.from_source("def g(x); x + 1; end").definitions.include?("import")

{
  [source.sub("h.fetch(k, 0)", "h[k] || 0"), rbs] => "unsupported Hash operation []",
  [source.sub("h.fetch(k, 0)", "h.fetch(k)"), rbs] => "unsupported Hash operation fetch",
  [source.sub("h.fetch(k, 0)", "h.fetch(k, 0) { 1 }"), rbs] => "unsupported block call",
  [source.sub("h.fetch(k, 0)", "h.sum { |a, b| b }"), rbs] => "expected List Int, got Std.HashMap Int Int",
  [source.sub("h.fetch(k, 0)", "h.keys.size"), rbs] => "unsupported Hash operation keys",
  [source.sub("h.fetch(k, 0)", "h == h ? 1 : 0"), rbs] => "unsupported Hash operation ==",
  [source.sub("h.fetch(k, 0)", "h.fetch(\"a\", 0)"), rbs] => "expected Int, got String",
  [source.sub("h.fetch(k, 0)", "h"), rbs.sub("-> Integer", "-> Hash[Integer, Integer]")] => "a Hash cannot be returned",
  ["def g(h); h.size; end\ndef f(h, k); g({1 => 2}) + k; end", rbs.sub("(Hash[Integer, Integer], Integer)", "(Hash[Integer, Integer], Integer)").sub("end", "  def g: (Hash[Integer, Integer]) -> Integer\nend")] => "expected Std.HashMap Int Int, got Table",
  [source, rbs.sub("Hash[Integer, Integer]", "Hash[String, Integer]")] => "unsupported RBS type",
  [source, rbs.sub("Hash[Integer, Integer]", "Hash[Integer, String]")] => "unsupported RBS type"
}.each do |(code, signatures), message|
  Calcite.from_source(code, rbs: signatures).definitions
  raise "accepted #{code}"
rescue Calcite::Error => e
  raise "#{e.message} lacks #{message}" unless e.message.include?(message)
end

# Not rejected by inference: a Hash method beside unannotated ones, branches that join two Hashes, and an empty array later in the file.
mixed = "def f(h, k); (k > 0 ? h : h).fetch(k, 0); end\ndef g(x); x + 1; end\ndef e; a = []; a.join(\",\"); end"
text = Calcite.from_source(mixed, rbs: rbs).definitions
raise text unless text.include?("«g» (v_x : Int)") && text.include?("([] : List String)")
puts "Hash methods can be compared" if Calcite.from_source(source, rbs: rbs).compare(Calcite::Front.load(source, rbs: rbs)).include?("Before.")
puts "Hash inputs checked"
