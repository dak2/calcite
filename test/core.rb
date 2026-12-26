require "json"
require "open3"
require "tmpdir"
require_relative "../lib/calcite"
require_relative "../lib/calcite/front"
require_relative "invalid_inputs"

root = File.expand_path("..", __dir__)
Dir.mktmpdir do |dir|
  bin = "#{dir}/calcite-core"
  raise "spinel could not compile bin/calcite-core" unless system("spinel", "#{root}/bin/calcite-core", "-o", bin)

  run = lambda do |source, rbs: nil, baseline: nil|
    request = { "input" => Calcite::Front.input(source, rbs), "baseline" => baseline && Calcite::Front.input(baseline) }
    out, status = Open3.capture2(bin, stdin_data: JSON.generate(request, max_nesting: false))
    raise "calcite-core failed: #{out}" unless status.success?
    JSON.parse(out, max_nesting: false)
  end
  expected = lambda do |source, rbs: nil, baseline: nil|
    compiler = Calcite.from_source(source, rbs: rbs)
    proofs = baseline && compiler.compare(Calcite::Front.load(baseline))
    { "rules" => compiler.definitions, "proofs" => proofs, "exports" => compiler.exports }
  rescue Calcite::Error => e
    { "error" => e.message }
  end

  cases = Dir["#{root}/examples/*.rb", "#{root}/test/fixtures/*.rb"].sort.map do |file|
    rbs = file.sub(/\.rb\z/, ".rbs")
    [file, File.read(file), File.exist?(rbs) ? File.read(rbs) : nil]
  end
  cases += INVALID_INPUTS.map { |source, rbs| ["invalid #{source}", source, rbs] }
  # Not covered by the examples: deep chains and non-UTF-8 strings.
  cases << ["deep", "def f(x); x#{" + 1" * 300}; end", nil]
  cases << ["binary", "# encoding: binary\ndef f(x); \"\\xff\"; end", nil]
  cases.each do |name, source, rbs|
    raise "#{name}: Spinel core differs" unless run.call(source, rbs: rbs) == expected.call(source, rbs: rbs)
  end
  src = File.read("#{root}/examples/pricing.rb")
  raise "compare differs" unless run.call(src, baseline: src) == expected.call(src, baseline: src)
  puts "#{cases.size + 1} cases match the Spinel core"
end
