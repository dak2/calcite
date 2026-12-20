require "tmpdir"
require "open3"
require_relative "../lib/calcite"
require_relative "signatures"

Dir.chdir(File.expand_path("..", __dir__))
def check(value, message)
  raise message unless value
end

inferred = Calcite.new(<<~RUBY).definitions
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
check(inferred.include?("«add» (v_x : Int) (v_y : Int) : Int"), inferred)
check(inferred.include?("«greet» (v_person : String) : String"), inferred)

invalid = [
  "def add(x, y); x + y; end",
  "def size(items); items.size; end",
  "def conflict(x); x ? x + 1 : 0; end",
  "def f(x); x; end\ndef g; f(1); end\ndef h; f(false); end",
  "module A\n#: () -> Integer\ndef f; 1; end\nend",
  "module A\n#: () -> Integer\ndef self.f; MISSING; end\nend",
  "module A; RATE = 1; RATE = 2; end",
  "module A; RATE = system('date'); end",
  "module A; module B; end; end",
  "#: (Integer) -> Integer\ndef f(x); g(x); end\n#: (Integer) -> Integer\ndef g(x); f(x); end",
  "#: (Integer) -> bool\ndef f?(x); true; end\n#: (Integer) -> bool\ndef f?(x); false; end",
  "#: (String) -> String\ndef f(x); x + 3; end",
  "#: (String) -> String\ndef f(x); x << x; end",
  "#: (String) -> String\ndef f(x); \"hello \#{x}\"; end",
  "#: () -> String\ndef f; \"\\xff\"; end",
  "#: (Integer) -> Integer\ndef f(x); x % 0; end",
  "#: (Integer) -> Integer\ndef f(x); x.div(x); end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.map { |x| x.zero? }; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.select { |x| x }; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.map { |x, y| x }; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.map { _1 }; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.map { |x| return xs }; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); y = 0; xs.map { |x| y += x }; end",
  "#: (Array[Integer]) -> Integer\ndef f(xs); xs[0]; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); i < xs.size ? xs[i] : 0; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); i >= 0 ? xs[i] : 0; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); i >= 0 && i <= xs.size ? xs[i] : 0; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); (i >= 0 && i < xs.size) ? xs[-1] : 0; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); return 0 if i < 0 || i >= xs.size; i -= 1; xs[i]; end",
  "#: (Array[Integer], Array[Integer]) -> Integer\ndef f(xs, ys); xs.empty? ? 0 : ys.first; end",
  "#: (Array[Integer]) -> Integer\ndef f(xs); xs.first; end",
  "#: (Array[Integer]) -> Integer\ndef f(xs); xs.empty? ? xs.last : 0; end",
  "#: (Array[Integer]) -> Integer\ndef f(xs); return 0 if xs.empty?; xs = []; xs.first; end",
  "#: (Array[Integer]) -> Integer\ndef f(xs); return 0 if xs.empty?; xs.map { |x| x }.first; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); return 0 if i < 0 || i >= xs.size; xs = [1]; xs[i]; end",
  "#: (Array[Integer], Integer) -> Integer\ndef f(xs, i); return 0 if i < 0 || i >= xs.size; xs.map { |i| xs[i] }.sum; end",
  "def f(xs, i); i >= 0 && i < xs.size ? xs[i] : 0; end\ndef g(xs); xs[true]; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.sort(1); end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs.uniq { |x| x }; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); xs << 1; end",
  "#: (Array[Integer]) -> bool\ndef f(xs); xs.include?(true); end",
  "#: (Array[Integer]) -> Integer\ndef f(xs); xs.sum(10); end",
  "#: () -> Array[Integer]\ndef f; [1, false]; end",
  "#: (Array[Integer]) -> Array[Integer]\ndef f(xs); [*xs]; end",
  "#: (Integer) -> Integer\ndef f(x); case x; when 1; 3; end; end",
  "#: (Integer) -> Integer\ndef f(x); case x; when 1..; 3; else 0; end; end",
  "#: (Integer) -> Integer\ndef f(x); case x; when true; 3; else 0; end; end",
  "#: (Integer) -> Integer\ndef f(x); case x; when 1; true; else 0; end; end",
  "#: (Integer) -> Integer\ndef f(x); case; when x; 3; else 0; end; end",
  "#: (Integer) -> Integer\ndef f(x); x /= 2; x; end",
  "#: (Integer) -> Integer\ndef f(x); x += true; x; end",
  "#: (Integer) -> Integer\ndef f(x); y = x > 0 ? (x = 2) : x; x; end",
  "#: (Integer) -> Integer\ndef f(x); if x > 0; x += 1; return x; else; x; end; end",
  "#: (Integer) -> Integer\ndef f(x); [x, false].max; end",
  "#: (Integer) -> Integer\ndef f(x); [x, 1].min(1); end",
  "#: (Integer) -> Integer\ndef f(x); [x].min; end",
  "#: (bool) -> bool\ndef f(x); x.zero?; end",
  "def f(x); x; end",
  "#: (Integer) -> Integer\ndef f(x); x / 0; end",
  "#: (Integer) -> Integer\ndef f(x); x + true; end",
  "#: (Integer) -> Integer\ndef f(x); x ? 1 : 0; end",
  "#: (Integer) -> Integer\ndef f(x); puts x; x; end",
  "#: (Integer) -> Integer\ndef f(x); f(x); end",
  "def f(n); i = 0; while i < n; i += 1; end; end",
  "def f(n); i = 0; begin; i += 1; end while i < n; i; end",
  "def f(n); i = 0; while i < n; j = 1; i += 1; end; i; end",
  "def f(n); i = 0; while i < n; i += 1; i += 1; end; i; end",
  "def f(n); i = 0; while i < n; i -= 1; end; i; end",
  "def f(n); i = 0; while i != n; i += 1; end; i; end",
  "def f(n); i = 0; while i < n; n += 1; i += 1; end; i; end",
  "def f(n); i = 0; k = 1; while i < k; k += 1; i += 1; end; i; end",
  "def f(n); i = 0; while true; i += 1; end; i; end",
  "def f(x, y); x / y; end",
  "def f(x, y); y != 0 ? 0 : x / y; end",
  "def f(x, y); x == 0 ? 0 : x / y; end",
  "def f(x, y); y == 0 ? 0 : g(x, 0); end\ndef g(x, y); x / y; end",
  "#: (Integer, Integer, Array[Integer]) -> Array[Integer]\ndef f(x, y, xs); y == 0 ? [] : xs.map { |y| x / y }; end",
  "def f(x, y); y == 0 && x / y > 1; end",
  "def f(x, y); return 0 if y == 0; y = y - 1; x / y; end",
  "def f(n, d); return 0 if d == 0; i = 0; while i < n; d -= 1; i += 1; end; n / d; end",
  "def f(x, y); y == 0 || y < 0 ? 0 : x / y; end; def g(x, y); y > 0 || y == 0 ? x / y : 0; end",
  "def f(n); return 0 if n <= 0; i = 0; t = 0; while i < n; t += f(n - 1); i += 1; end; t; end",
  "def f(n); i = 0; until i >= n; i += 1; end; i; end",
  "def f(x); x <= 0 ? 0 : f(x + 1); end",
  "def f(x); x <= 0 ? true : f(x - 1) + 1; end",
  "def f(x, y); y <= 0 ? x : f(y, x - 1); end",
  "def f(x); x <= 0 ? 0 : g(x - 1); end\ndef g(x); x <= 0 ? 0 : f(x - 1); end",
  "#: (Integer) -> Integer\ndef f(x = 0); x; end",
  "#: (Integer) -> Integer\ndef f(x); x if x > 0; end",
  "#: (Integer) -> Integer\ndef f(x); x + (return 1); end",
  "#: (Integer) -> Integer\n# ensures: x\ndef f(x); x; end",
  "#: (Integer) -> Integer\n# ensures: result == 1\n# requires: false\ndef f(x); x; end",
  "# ensures: false\n#: (Integer) -> Integer\ndef f(x); x; end",
  "#: (Integer) -> Integer\ndef f(x); x; end\nBEGIN { raise }",
  "#: (Integer) -> Integer\ndef f(x); x; end\nputs 'side effect'"
]
invalid.each do |source|
  Calcite.new(source).definitions
  raise "accepted #{source}"
rescue Calcite::Error => e
  check(e.message.match?(/\d+:/), e.message)
end
puts "#{invalid.size} invalid inputs rejected"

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
  %w[pricing logic integers branches cases arrays blocks division strings helpers invoice recursion loops guarded_division guarded_arrays].each do |fixture|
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
                sign: ints.product }
            when "branches"
              { adjust: ints.product(bools), scaled: ints.product }
            when "cases"
              { tier: (ints + [2, 3, 4, 5, 6, 7]).product, priority: ints.product(bools) }
            when "blocks"
              { offset: lists.product(ints), subtotal: lists.product(ints),
                valid: lists.product, overdue: lists.product }
            when "arrays"
              { total: lists.product, append: lists.product(ints), backwards: lists.product,
                contains: lists.product(ints), count: lists.product, blank: lists.product }
            when "division"
              numbers = (ints + (-7..7).to_a).uniq.product
              { quotient: numbers, remainder: numbers, negative_quotient: numbers,
                negative_remainder: numbers, parity: numbers }
            when "strings"
              texts = ["", "a", "ab", "cab", "café", "é", "e\u0301", "🔷", "a\0b", "\"\\\n"]
              pairs = texts.product(texts)
              { join_label: pairs, display_label: texts.product, matching_edge: pairs,
                contains_text: pairs, quote: texts.product, characters: texts.product }
            when "helpers"
              { delivery: ints.product(bools), free?: ints.product(bools), qualified?: ints.product }
            when "invoice"
              modes = %w[pickup express standard]
              carts = lists + [[4999], [4999, 1], [5001], [2500, 2500, -1]]
              { total: carts.product(modes), tax: ints.product, shipping: ints.product(modes) }
            when "recursion"
              small = (-3..12).to_a
              { factorial: small.product, sum_to: small.product, even_steps?: small.product,
                power: [-2, 0, 3, 10].product(small) }
            when "loops"
              small = (-3..12).to_a
              { triangle: small.product, countdown_product: small.product,
                stride_sum: small.product, doubled_total: small.product(small).map { |a, _| [a % 8] }.uniq,
                doubled_total_loop1: small.product, first_steps: small.product, grouped_steps: small.product }
            when "guarded_division"
              small = (-7..7).to_a
              { average: small.product(small), share: small.product(small),
                divisible?: small.product(small), per_item: small.product(small),
                remainder_of: small.product(small), floor_div: small.product(small) }
            when "guarded_arrays"
              idx = (-3..5).to_a
              { element: lists.product(idx), head_or: lists.product(ints), last_or_zero: lists.product,
                smallest: lists.product, largest_or: lists.product(ints), distinct_count: lists.product,
                ascending: lists.product, distinct: lists.product, zeroth: lists.product,
                lookup: lists.product(idx), first_distinct: lists.product }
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
end

require_relative "comparison"
