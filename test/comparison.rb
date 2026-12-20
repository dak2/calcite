require "open3"
require "tmpdir"
require_relative "../lib/calcite"
require_relative "../lib/calcite/front"

def check_comparison
  Dir.mktmpdir do |dir|
    cli = File.expand_path("../bin/calcite", __dir__)
    old = File.expand_path("../examples/pricing.rb", __dir__)
    refactor = File.expand_path("../examples/refactored.rb", __dir__)
    log, status = Open3.capture2e(cli, "--compare", old, refactor, "#{dir}/ok")
    raise log unless status.success? && log.include?("equivalence for 3")
    proof = File.read("#{dir}/ok/Proofs.lean")
    raise proof unless proof.include?("Before.«shipping»") && proof.scan(/^theorem /).size == 3

    changed = "#{dir}/changed.rb"
    File.write(changed, File.read(refactor).sub("total < 5000", "total <= 5000"))
    log, status = Open3.capture2e(cli, "--compare", old, "--roundtrip", changed, "#{dir}/fail")
    raise log if status.success? || File.exist?("#{dir}/fail/out")
    raise log unless log.include?("Equivalence not established") && log.include?("Proofs.lean:")

    rbs = File.read(File.expand_path("../examples/arrays.rbs", __dir__))
    src = File.read(File.expand_path("../examples/arrays.rb", __dir__))
    rules = Calcite.from_source(src, rbs: rbs)
    rules.compare(Calcite::Front.load(src, rbs: rbs))

    base = "def fee(x); x * 2; end"
    ["def fee(x); !x; end", "def amount(x); x * 2; end",
     "module A; def self.fee(x); x * 2; end"].each do |other|
      Calcite.from_source(other).compare(Calcite::Front.load(base))
      raise "accepted incompatible API: #{other}"
    rescue Calcite::Error
      next
    end
  end
  puts "Equivalent refactor proved and changed shipping boundary rejected"
end

check_comparison
