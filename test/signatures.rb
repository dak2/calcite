require_relative "../lib/calcite"
require_relative "../lib/calcite/front"

source = "module Labels; def self.join(a, b); a + b; end; end"
signature = "module Labels\n  def self.join: (String a, String b) -> String\nend"
lean = Calcite.from_source(source, rbs: signature).definitions
raise lean unless lean.include?("«join» (v_a : String) (v_b : String) : String")

[
  signature.sub("Labels", "Other"),
  signature.sub("self.", ""),
  signature.sub("join", "missing"),
  signature.sub("-> String", "-> bool"),
  signature.sub("String a", "?String a"),
  signature.gsub("String", "Float"),
  signature.sub("String b", "b: String"),
  signature.sub("String a, ", ""),
  "#{signature}\n#{signature}",
  "module Labels"
].each do |invalid|
  Calcite.from_source(source, rbs: invalid)
  raise "unexpectedly accepted #{invalid}"
rescue Calcite::Error
  next
end
puts "RBS signature checks passed"
