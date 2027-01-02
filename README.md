<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo-dark.svg">
    <img alt="Calcite" src="docs/assets/logo-light.svg" width="520">
  </picture>
</p>

# Calcite

**See the Lean behind your Ruby.**

Calcite translates pure Ruby methods into Lean 4 definitions and lets you check properties in a separate Lean file. Once Lean checks the proofs, [Lydite](https://github.com/dak2/lydite) can compile the same definitions back to Ruby with RBS signatures.

The name comes from Iceland spar, a transparent variety of calcite. Look at a line of text through the crystal and you see it twice. This optical effect, called double refraction, captures the idea behind Calcite. A single computation comes into view as both a Ruby implementation and a Lean definition.

## Quick start

Run these commands from the repository root with Ruby 4.0. Calcite uses Ruby's bundled Prism parser and never executes your input during translation. You can generate Lean files with Ruby alone.

```sh
bin/calcite examples/pricing.rb model
cat model/Rules.lean model/Proofs.lean
```

Choose a new output directory each time. Calcite refuses to overwrite an existing directory so that any proofs you edited by hand stay intact.

The repository includes the Ruby code that Lydite generated for the pricing example. Try it with Ruby alone.

```sh
ruby -r ./out/rules -e 'p Rules.checkout(3000, 800, false)'  # 2700
```

### Compile a module

The [invoice example](examples/invoice.rb) combines a cart of signed prices, integer tax, and shipping tiers. With Lean and Lydite installed, run it end to end.

```sh
bin/calcite --roundtrip --proofs examples/proofs/invoice.lean examples/invoice.rb invoice_model
ruby -r ./invoice_model/out/rules -e 'p Rules.total([3000, 1999], "standard")'  # 5998
ruby -r ./invoice_model/out/rules -e 'p Rules.total([3000, 2000], "standard")'  # 5500
```

At 5,000 the standard shipping fee drops from 500 to zero. Tax rounds down to the nearest integer.

## Type inference

Plain Ruby is enough when the supported operations determine the types. Calcite follows values through local assignments, branches, blocks, and calls across the file. It chooses one signature per method and rejects conflicting uses.

For example, `price - coupon` requires integers in the supported subset. In contrast, `x + y` alone could mean addition or concatenation. Calcite reports an ambiguous parameter in this case. You can supply an explicit signature for just that method. Inferred types describe the supported subset. Review the generated signatures before relying on them for dynamically typed callers.

### Resolve ambiguous types with RBS

Use the standard Ruby signature format in a separate file. Only the ambiguous methods need signatures. Top-level Ruby methods belong to `class Object` in RBS. For a module such as `Invoice`, use `module Invoice` and `def self.tax: (Integer) -> Integer`.

```rbs
class Object
  def join_label: (String, String) -> String
  def contains_text: (String, String) -> bool
  def characters: (String) -> Integer
end
```

```sh
gem install rbs -v 3.10.0  # if needed for --rbs or the full test suite
bin/calcite --rbs examples/strings.rbs examples/strings.rb labels
```

The RBS reader supports one signature per method, required positional parameters, and the types below. It rejects mismatched owners, unknown methods, overloads, and conflicting signatures. Existing inline `#:` signatures remain optional where an RBS file covers the method. `examples/pairs.rb` is typed by `pairs.rbs`; `examples/strings.rb` keeps most signatures inline.

## Write a Lean theorem

Keep the calculation in Ruby and the properties you want to prove in Lean.

```ruby
def discounted(price, coupon)
  balance = price - coupon
  balance < 0 ? 0 : balance
end
```

A separate Lean file can import the generated definitions. For example, this theorem proves that no coupon can make the final price negative.

```lean
import Rules

theorem discount_nonnegative (p c : Int) : Rules.discounted p c ≥ 0 := by
  simp [Rules.discounted] <;> grind
```

Pass a trusted file with `--proofs FILE.lean`. Calcite copies it to the output project as `Proofs.lean`. Lean files can execute code during a build. Calcite never loads a neighboring Lean file automatically. See [Proofs.lean](Proofs.lean) for the pricing example.

## Verify and compile back to Ruby

Install [elan](https://github.com/leanprover/elan), then run the following commands from the repository root. The tested setup uses Ruby 4.0.10, Lean 4.37.1, and the Lydite revision pinned below.

```sh
elan toolchain install leanprover/lean4:v4.37.1
git clone https://github.com/dak2/lydite.git vendor/lydite
(cd vendor/lydite && git checkout 4ca4ac5f54d0f31f6631326eae14f19d3e0d2309 && lake build)
export PATH="$PWD/vendor/lydite/.lake/build/bin:$PATH"
bin/calcite --verify --proofs Proofs.lean examples/pricing.rb checked
bin/calcite --roundtrip --proofs Proofs.lean examples/pricing.rb verified
ruby -r ./verified/out/rules -e 'p Rules.checkout(3000, 800, true)'  # 2200
```

| Mode | What Calcite does |
| --- | --- |
| Default | Generates a Lake project with definitions in `Rules.lean`, a `Proofs.lean` file, and a rebuild script named `compile.sh`. |
| `--verify` | Generates the project and runs `lake build Rules CheckProofs`. |
| `--roundtrip` | Verifies the project, then runs Lydite to generate `out/rules.rb` and `out/rules.rbs`. |

Without `--proofs` or `--compare`, Calcite creates a starter file containing only `import Rules`. Both build modes check that the definitions compile. No behavioral property is checked until you supply a theorem.

### Check a refactor

With Lean installed, compare two Ruby files directly. Neither file needs annotations.

```sh
bin/calcite --compare examples/pricing.rb examples/refactored.rb comparison
```

The [refactor](examples/refactored.rb) replaces a conditional discount with `max` and rewrites the free-shipping guard. Calcite generates a Lean equality theorem for every method and runs Lean immediately. Each theorem compares the old and new definitions for all inputs of their inferred types. Inspect `comparison/Proofs.lean` to review the statements and proofs.

Both files must have the same module name, method names (including helpers), positional types, and return types. Parameter names and method order can change. Pass `--rbs FILE` to apply the same signatures to both files. Use `--roundtrip` to compile the new definitions back to Ruby after the proofs pass. Run `--proofs` separately to check handwritten properties.

A nonzero exit means the comparison did not establish equivalence. For example, changing `total < 5000` to `total <= 5000` changes shipping for nonmembers at 5,000. A valid refactor may also need a stronger proof than the generated tactics can find. A successful comparison concerns the two Lean translations and relies on Calcite translating Ruby correctly.

### When a proof fails

The examples use Lean's `simp` and `grind` tactics. If they fail, look for a counterexample or a missing precondition. If the theorem holds but needs a different proof, edit the proof in `Proofs.lean` and run `sh compile.sh` from the generated project directory.

Calcite uses Lean's `collectAxioms` to reject declarations in `Proofs.lean` that depend on `sorry`, including through a helper. This check also runs in `compile.sh`. Use named theorems for properties you want to check. Anonymous `example` commands leave no declaration to inspect. Explicit axioms and the statements of your theorems remain your responsibility. If a manual rebuild fails, the previous files may still be present in `out/`.

## Supported Ruby

- **Integer range** — Integers are unbounded. Indexes and counts (`fetch`, `take`, `drop`, `rotate`, `*`, `first(n)`, `last(n)`, `min(n)`, `max(n)`) must fit Ruby's native integer range (signed 64-bit), as the final value passed there, such as `i * i`; intermediate values may be larger. Calcite checks the upper bound only for a literal written directly in that position. It does not check a literal assigned to a local, a guarded local, or a computed value. Separately, a count (every operation above except `fetch`) must be a nonnegative literal or a local that a guard has shown nonnegative, and a literal count for `*`, `min(n)` and `max(n)` must be below 2**31. A computed count such as `n + 1` is rejected.
- **Methods** — Top-level `snake_case` methods with required positional arguments. Names may end in `?`. Methods may call each other in any order without a receiver. Mutual recursion is rejected. See [helper examples](examples/helpers.rb).
- **Recursion** — A method may call itself if one integer argument shrinks by a positive literal in every recursive call, such as `fact(n - 1)`. Calcite infers the result type and emits `termination_by`. Lean proves termination, so a guard like `n <= 0` is required. Calcite rejects other shapes. See [recursion examples](examples/recursion.rb).
- **Loops** — A `while` loop may assign existing locals with `=`, `+=`, `-=` or `*=`, and must be followed by the result. Calcite turns it into a tail-recursive Lean helper over the locals in scope. One condition must compare an integer that moves by a positive literal toward a bound the loop does not change, such as `i += 1` with `i < n`. Lean proves termination. `n.times`, `a.upto(b)` and `a.downto(b)` with a block of assignments work the same way, with an optional block parameter. The bounds are evaluated once, and the parameter is block-local, so it cannot be assigned or shadowed. `until`, `begin ... end while`, `break` and `next` are rejected. See [loop examples](examples/loops.rb). The loop test is a guard for the statements that follow it, until one of the locals it mentions is assigned, so `while i >= 0 && i < ws.size` lets `x = x + ws[i]` read the array before `i += 1`, but not after it.
- **Modules** — A file may contain one named module with `def self.method` definitions and integer literal constants. Methods can call helpers with or without `self.`. Calcite inlines constants and exports the functions under `Rules`. Nested modules, instance methods, and external constants are unsupported.
- **Types** — Ruby `Integer` maps to Lean `Int`, and `bool` maps to `Bool`. Integer literals, `true`, and `false` are supported.
- **Strings** — `String` accepts UTF-8 text, plain literals, `+`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `empty?`, `length`, `size`, `reverse`, and single-argument `start_with?`, `end_with?`, and `include?`. Length counts Unicode code points. Ordering compares UTF-8 bytes, as Ruby does. A bare `a < b` is read as integers, so supply a signature or a string literal when comparing strings. `a <=> b` gives -1, 0 or 1 for two strings (and two integers). `n.to_s` turns an integer into its decimal text. Interpolation `"total: #{n}"` accepts one integer or string expression per `#{}` and uses decimal text for integers. A variable of unknown type is ambiguous, so supply a signature (this includes `reverse`, which also works on arrays). Mutation is unsupported. See [string examples](examples/strings.rb).
- **String arrays** — `Array[String]` maps to `List String`. Use string literal arrays, `size`, `length`, `empty?`, `any?`, `==`, `!=` and `join` (with a String separator, or none). `reverse` returns the elements backwards, and `a + b` joins two string arrays (`names + [name]`). `names << name` and `names += [name]` (or `+= other`, on an array) mean `names = names + [name]`; `<<` is accepted only as a statement on a local built in the method from a literal or a new array (`[]`, `a + []`), never on a parameter, and the array must not be copied (`b = names`) or passed on, because Ruby's `<<` would change every copy. Block calls are `select` (`filter`, `find_all`), `reject`, `count`, `all?`, `any?`, `none?` and `map` (`collect`), whose block gets a String and returns a Boolean (`map`: a String or an Integer, giving `Array[String]` or `Array[Integer]`), so `codes.select { |s| !s.empty? }.join("-")` works. A nonempty literal is an array of strings when any element is a String (`[name, n.to_s]`), and an integer array otherwise; mixing in an integer is rejected. Each `[]` takes its type from its uses (a result, an argument, a branch beside a string array, or either side of `==`), and stays an integer array when nothing says otherwise. A variable assigned `[]` keeps that type through loops, and any other assignment gives it a new type. Inference never guesses a string array parameter: a method that takes one needs a signature, and a string literal passed to an unannotated method is not enough. A result is inferred from a string literal array, `chars` or `split`. `text.chars` splits a String into one-character strings (code points, so a combining mark is its own element), and `text.split(",")` splits on a literal separator, dropping trailing empty fields as Ruby does (`"".split(",")` is `[]`). The separator must be a nonempty literal other than a single space, which Ruby treats specially; `split` with a limit, a regexp or no argument is rejected. `first`, `last` and `[i]` return a String and need a guard that shows the array nonempty or the index within it, as for integer arrays (`names.empty? ? "" : names.first`, `i >= 0 && i < names.size ? names[i] : "?"`), so they have no nil. `names.fetch(i, "?")` needs no guard (a negative index counts from the end, as in Ruby), and `first(n)` and `last(n)` take a literal or a local a guard has shown nonnegative, and give the whole array when `n` is larger; `sort` is not supported yet.
- **Integer ranges** — `(a..b)`, `(a...b)`, `n.times` and `a.upto(b)` with both ends given feed these block calls: `map`, `collect`, `flat_map`, `collect_concat`, `sum`, `select`, `filter`, `find_all`, `reject`, `take_while`, `drop_while`, `all?`, `any?`, `none?`, `count`, `find`, `detect`, `find_index`, `min_by`, `max_by` and `partition` (not `index`, which Ranges lack, and not `reduce`, `inject`, `map.with_index` or `sort` with a block), and `to_a` or `sum` without a block, so `(1..months).map { |i| principal * i / 12 }` lists monthly amounts. A descending range is empty, as in Ruby. A range is not a value: it cannot be stored, returned or given `step`, `each`, `size` or other methods. Calcite adds no size limit, but it builds the whole list: Ruby's Range is lazy (`(1..10**12).sum` or `find` is instant there), so a huge range takes time and memory in the Lean version.
- **Integer arrays** — `Array[Integer]` maps to `List Int`. Use integer array literals (including `[]`), `+`, `-` (difference), `&` (intersection), `|` (union), `==`, `!=`, `size`, `length`, `empty?`, `include?`, `reverse`, `sort`, `uniq`, and `sum` with an optional integer start value. `fetch(i, default)` reads an element, counts a negative index from the end, and returns the default outside the array, so it needs no guard. Calcite rejects an index literal outside the signed 64-bit range but does not check other indexes, and Ruby raises for those (see Integer range). Array `-` keeps the receiver's duplicates, while `&` and `|` drop duplicates and keep first occurrences, as in Ruby. A bare `a - b` is read as integers, so supply a signature when both are arrays. Arrays have value semantics. Lydite copies them on entry and return. Mutation is unsupported, except `xs << x` and `xs += [x]`, which mean `xs = xs + [x]` under the rules for string arrays. See [array examples](examples/arrays.rb).
- **Array extremes** — `xs.min` and `xs.max` return `Integer?`, and `nil` for an empty array. Use `x.nil?` before arithmetic. Arguments and blocks are rejected. `[x, y].min` still returns `Integer`.
- **Take and drop** — `xs.take(n)`, `xs.drop(n)`, `xs.first(n)`, `xs.last(n)`, and `xs.rotate(n)`, `xs.min(n)`, and `xs.max(n)` return arrays (`rotate` without an argument rotates by one). Ruby accepts negative rotations, but Calcite does not. `n` is a nonnegative integer literal or a local that a guard has shown to be `>= 0`, because Ruby raises on a negative count. Assigning the variable forgets the guard. Ruby also raises `RangeError` for counts of 2**63 or more. Calcite rejects such literals but does not bound a guarded local. `xs * n` and `text * n` repeat an array or string under the same count rule, and need a signature because a bare `a * b` is read as integers. Ruby raises `ArgumentError` when the result would be too large, so Calcite rejects literal counts of 2**31 or more for `*`, `min(n)` and `max(n)`, but does not bound a guarded count. For an empty receiver, Ruby returns at once for `*`, but `[].min(n)` and `[].max(n)` still raise `ArgumentError` for a huge `n`. Calcite returns `[]` for any such `n` in both cases. See [guarded arrays](examples/guarded_arrays.rb).
- **Guarded array access** — `xs[i]`, `first`, and `last` return `nil` in Ruby when nothing is there, so Calcite accepts them only where a guard rules that out. `xs[i]` needs both `i >= 0` and `i < xs.size` on local variables. `xs[0]`, `first`, and `last` need a nonempty guard such as `!xs.empty?`, `xs.any?`, or `xs.size > 0`. Negative indexes are rejected. Assigning a variable forgets its guards. See [guarded arrays](examples/guarded_arrays.rb).
- **Integer pairs** — The RBS tuple `[Integer, Integer]` maps to Lean `Int × Int` and is a Ruby array of two integers. A signature must declare a pair parameter or result; inference never guesses one, though `x.divmod(y)` itself is a pair. Read an element with `p[0]` or `p[1]` (literal indexes only), and destructure with `a, b = p`. A two-element array literal is a pair only where the signature says so, as the result or as an argument to a pair parameter, and stays an integer array everywhere else. `x.divmod(y)` returns a pair under the same nonzero rule as `div` and `%`, so `q, r = x.divmod(y)` works. A parameter may also be an `Array[[Integer, Integer]]`, such as invoice lines of unit price and quantity. Its blocks take `|a, b|` or `|pair|` and are limited to `sum`, `map` (or `collect`), `select` (`filter`, `find_all`, `reject`), `count`, `all?`, `any?`, and `none?`. `min_by`, `max_by`, `find`, and `detect` return a nullable pair, written `[Integer, Integer]?` in an RBS file (a tie keeps the first, as in Ruby). Read it only after a nil check, such as `line.nil? ? 0 : line[0]`; comparing it with `==` is rejected. A method can also return `cond ? [a, b] : nil`. Also `size`, `length`, `empty?`, a blockless `any?`, and `reverse`. `first`, `last`, and `[i]` return a pair, and need a guard that shows the array nonempty or the index within it, as for integer arrays. A `map` or `collect` block (also `map.with_index`) whose whole body is a literal `[a, b]` builds an array of pairs, so a method can return `Array[[Integer, Integer]]` (declare that result in an RBS file, as an inline `#:` comment cannot), for example `lines.map { |price, qty| [price - 10, qty] }`. An array of pairs can also be passed to another method, aliased, or compared with `==`. It cannot be used in other array operations, and a Hash is never accepted as one. A name with a number works the same way: the tuple `[String, Integer]` maps to `String × Int` and `Array[[String, Integer]]` to a list of them, with `p[0]` a String and `p[1]` an Integer, the same blocks, guarded `first`/`last`/`[i]`, and `[String, Integer]?` for `min_by` and `max_by` (read it only after a nil check). `names.zip(ages).to_a` gives that list, under the same size guard. `a, b = p` works for these pairs too, with each local typed by its part. Not everything the integer pair does carries over: a `map` block cannot build name and number pairs (`map { |n, a| [n, a + 1] }`), though it may build integer pairs (`map { |n, a| [a, a + 1] }`, as `map` over integers does), `min_by`/`max_by` keys are integers or Strings (compared as in Ruby, byte by byte), and a nullable result is declared in an RBS file, as an inline `#:` comment cannot. Two strings work the same way as `[String, String]`, from `names.zip(others)` when both locals are already known to be string arrays (from a signature or a string literal) under the size guard. When the right side's type is still open, as an unannotated parameter or `[]`, it is read as the integer weights of `names.zip(ages)` instead. `[Integer, String]` is rejected. See [pair examples](examples/pairs.rb).
- **Nullable integers** — `Integer?` maps to Lean `Option Int` and `nil` to `none`. `xs.first` and `xs.last` return `Integer?` unless a guard proves the list nonempty. Use `x.nil?` to test, and `x == nil`, `x != nil`, or `==` between nullable values. A local is narrowed to `Integer` where `x.nil?` is false, and assigning it forgets the guard. An integer and `nil` may meet in a branch, and an integer passes where `Integer?` is expected. Inference never picks `Integer?` for a parameter, so declare it in a signature. Arithmetic, conditions, and `&.` on a nullable are rejected. See [nullable examples](examples/nullable.rb).
- **Nullable strings** — `String?` maps to Lean `Option String`, and `nil` beside a String joins as that Option (`text.empty? ? nil : text`). A parameter must be declared `String?` in an RBS file, because inference never guesses one; a result may come from an unannotated helper only where the method's declared result is `String?`. Read it after a nil check, as for integers: `code.nil? ? 0 : code.size`, `return "none" if code.nil?`, or `code.nil? || code.empty?`. `==` and `!=` compare with `nil`, a String or another `String?`, and `nil` stays distinct from `""`. `names.first` and `names.last` return `String?` unless a guard shows the array nonempty. Not accepted: truthiness (`code ? a : b`, since `""` is truthy), `+`, `size`, `<` or interpolation on an unchecked value, `&.`, a mix with `Integer?`, and `Array[String?]`. See [nullable string examples](examples/nullable_strings.rb).
- **Array blocks** — `map` (or `collect`) returns integers per element (or Strings, giving an array of strings, as in `ids.map { |id| id.to_s }.join(",")`), and `sum` adds them (no initial value). `select` (or `filter`, `find_all`), `reject`, `take_while`, `drop_while`, `count`, `all?`, `any?`, and `none?` take Boolean predicates (`none?` needs a block). `count` needs a block or one integer argument. `index` takes one integer and returns the first position as `Integer?`. `any?` without a block tests for a nonempty array. `inject` and `reduce` take an integer initial value and a block with two explicit parameters, `{ |acc, x| expr }`. Calcite rejects the forms without an initial value or with a symbol, because an empty array gives `nil` for the first. Guards never apply to the accumulator. `find` and `detect` return the first match as `Integer?`, even for a nonempty array. `find_index` and `index` with a block return the first matching position as `Integer?`, and `find_index(x)` is `index(x)`. `min_by` and `max_by` take an integer key and return the first element with the extreme key as `Integer?`. `a, b = xs.partition { |x| test }` splits an array into the elements that pass and the rest, in order; the result cannot be kept in a local or returned. `xs.each_cons(2)` followed by a block (`map`, `sum`, `count`, `all?`, `any?`, `select`, and so on, with `|a, b|`) or `to_a` visits adjacent pairs, so `xs.each_cons(2).map { |a, b| b - a }` gives the differences. Other window sizes and other uses are rejected because Ruby's `each_cons` is an Enumerator. A one-element or empty array has no pairs. `xs.each_cons(2).to_a` and `xs.zip(ys).to_a` give an array of pairs without a signature, like a `map` whose block is `[a, b]`; every branch of a method must then agree on that type. `xs.zip(ys)` takes the same places (block call or `to_a`), though Ruby's blockless `zip` already returns an array: following it with other calls is Calcite's choice. It needs both locals and a guard that proves `xs.size == ys.size` (an `if`, ternary, `&&`, `unless` or an early `return ... if xs.size != ys.size`), because Ruby pads a shorter argument with nil; `<=`, `>=` and guards on other arrays do not count, and assigning either local afterwards drops the guard. `flat_map` (or `collect_concat`) joins the arrays its block returns, in order and with duplicates, so `xs.flat_map { |x| x > 0 ? [x, -x] : [] }` works; the block must return an array (Ruby also accepts a bare integer, which is rejected here) and is not read as a pair builder. It does not apply to arrays of pairs, `each_cons(2)` or `zip`. `sort_by` is rejected because Ruby's sort is not stable. `sort { |a, b| a <=> b }` and `sort { |a, b| b <=> a }` sort ascending and descending; other comparators are rejected because an inconsistent one has no defined result. `map.with_index { |x, i| expr }` passes the position as the second parameter, and `with_index(k)` starts at an integer literal `k`; other indexed iterators are rejected. Each block needs explicit parameters (two for folds) and one pure expression. It can read enclosing variables. See [block examples](examples/blocks.rb).
- **Operators** — Addition, subtraction, multiplication, unary minus, integer comparisons, equality and inequality between values of the same type, and Boolean logic.
- **Lookup tables** — A Hash literal (possibly empty) with distinct integer-literal keys can be read in place. Duplicate, string, symbol, variable, and splat keys are rejected. For example, `{1 => 100, 2 => 80}[k]` returns `Integer?`, `.fetch(k, default)` returns an integer, and `.key?(k)` returns a Boolean. Values can be any integer expressions. Calcite lowers the table to a Lean association list so that `decide` proofs work. A table can also be assigned to a local and read there. It can be aliased, but not passed, returned, compared, or mutated, so Lydite needs no public Hash type. See [table examples](examples/tables.rb).
- **Integer helpers** — `x ** n` takes an integer literal exponent from 0 to 64. Ruby returns a Rational for a negative one, and huge powers differ or fail in Ruby. `x.succ` and `x.pred` add or subtract 1. `x.gcd(y)` and `x.lcm(y)` return nonnegative integers, with `lcm` zero when either side is zero. `x.clamp(lo, hi)` takes integer literal bounds with `lo <= hi`, because Ruby raises otherwise. `x.between?(lo, hi)` takes any integers. Also `x.abs`, `x.zero?`, `x.positive?`, `x.negative?`, `[x, y].min`, and `[x, y].max`. `[x, y].min` and `[x, y].max` require exactly two integer expressions in a literal array. See [the examples](examples/integers.rb).
- **Division** — `/`, `div`, and `%` take a nonzero integer literal, or a local variable that a guard has shown to be nonzero, such as `y == 0 ? 0 : x / y` or `return 0 if y <= 0`. Guards are comparisons with an integer literal, `zero?`, `positive?`, `negative?`, `!`, and `&&`/`||` where they make the divisor nonzero. Assigning the variable forgets the guard. Unguarded division is rejected because Ruby would raise `ZeroDivisionError`. Quotients round down and nonzero remainders have the sign of the divisor. Both `even?` and `odd?` work on negative numbers. See [division examples](examples/division.rb) and [guarded divisors](examples/guarded_division.rb). Pairs and `divmod` are described under Integer pairs.
- **Control flow** — Local assignments, a final expression or `return`, early returns guarded by `if` or `unless`, ternary expressions, and `if/elsif/else` or `unless/else` with one expression per branch. At the end of a method, branches may contain local assignments before the result. Integer locals support `+=`, `-=`, and `*=`. Nested returns and assignments inside subexpressions are rejected. See [branch examples](examples/branches.rb).
- **Hashes** — `Hash[Integer, Integer]` in an RBS file maps to `Std.HashMap Int Int`, so a method can take or return a table. `Hash[String, Integer]`, `Hash[String, String]` and `Hash[Integer, String]` work the same way, with keys and default values of the declared types (`fees.fetch(country, 0)`); a string key matches by content, as in Ruby. Only a Hash literal of integer keys and integer values is accepted as a Hash argument or result. Read one with `h.fetch(k, d)`, `h.key?(k)` (or `has_key?`, `include?`, `member?`), `h.size` (or `length`) and `h.empty?`. A Hash literal, or a local table, is accepted where a Hash is expected: as an argument, a result, or beside a Hash in a branch. The RBS file must declare a returned Hash, and the Ruby result lists its entries in Lean's order, so only `==` and lookups match the original; its defaults are gone. `h[k]`, iteration, `==`, other key or value types, `Hash?` and a literal with string keys are rejected. Not `h[k]`: Ruby returns the default of `Hash.new(0)`, but Lydite copies only the entries, so Lean would see nothing. A Hash with a default or `default_proc` is safe here, since `fetch` ignores it. Avoid `compare_by_identity`: equal big integers or equal strings allocated apart may not be found. See [hash examples](examples/hashes.rb).
- **Records** — A module may declare `User = Data.define(:name, :age)`. The RBS file must declare the same class with `attr_reader` types, in the same order, and each field is an `Integer`, `String` or `bool`. A method takes or returns a record, reads a field with `user.age`, and passes the record on, but a record parameter needs a signature, so the RBS file is required. `User.new(name: n, age: a)` or `User.new(n, a)` builds one, with every field given and one argument style, as in Ruby's `Data`; the shorthand `User.new(name:, age:)` is rejected. `user.with(age: 4)` copies it with the given fields changed (keywords only, at least one), and `==` and `!=` compare two records of one type field by field. `case` on a record, `--compare` is not supported yet. `User?` in an RBS file is `Option Rules.User`: a parameter, a result, `nil` beside a record, `nil?`, `==`/`!=` and a `.nil?` check before reading fields (`== nil` compares but does not narrow) work as for `String?` (never truthiness, never `Array[User?]`). A parameter or result may be `Array[User]` (`List` of the structure): `sum`, `map` (or `collect`) to integers, strings or records, `select` (`filter`, `find_all`), `reject`, `count`, `all?`, `any?` and `none?` take one explicit block parameter read by field (`lines.sum { |line| line.price * line.quantity }`, `lines.map { |line| line.with(price: line.price - 1) }`), and `size`, `length`, `empty?`, a blockless `any?`, `==` and `!=` work on the array. `find` (`detect`), `min_by` and `max_by` (an Integer or String key, a tie keeps the first) return `User?`, and so do `first` and `last` unless a guard shows the array nonempty. Not `[i]`, `sort`, `+` or an array literal of records. See [record array examples](examples/record_lists.rb). Lean gets a `structure`, and Lydite compiles it back to its own `Data` class, `Rules::User`, not your `Shop::User`. See [record examples](examples/records.rb).
- **Case expressions** — `case` supports same-type values, bounded integer ranges (`..` and `...`), and comma-separated alternatives. Omit the subject to use Boolean conditions. The first match wins. Every branch, including the required `else`, must return the same type. See [case examples](examples/cases.rb).

Conditions must be Boolean. Calcite rejects integers used as truthy values. Classes, dynamic dispatch, mutual recursion, nullable values other than `Integer?`, I/O, exceptions, `each` and other iterators, and unguarded divisors are currently unsupported. To use Calcite with an existing application, extract the computation into a standalone method.

## What the proofs guarantee

**Lean checks that the generated definitions satisfy the stated postconditions under the given preconditions.** Review the preconditions carefully. Contradictory assumptions make any conclusion provable. Preconditions do not become runtime checks.

Calcite also assumes that every index or count passed to these operations fits Ruby's native integer range (see Integer range). Outside it Ruby raises `RangeError` while the Lean definition returns a value, so a proof also covers inputs where Ruby would raise. Staying in range does not rule out every exception: a count that is in range but too large still raises `ArgumentError` for `*` or `min(n)`/`max(n)` in Ruby, or `NoMemoryError` for a huge string repeat.

Calcite assumes that Ruby's built-in operations and the methods it calls keep their original definitions. Neither Calcite nor Lydite has a formal proof of semantic preservation. The generated Ruby contains no proof terms. For review, keep the Ruby input, `Rules.lean`, `Proofs.lean`, tool versions, and generated output together.

## Spinel

The core in `lib/calcite.rb` compiles with [Spinel](https://github.com/matz/spinel). A Spinel binary has no Prism, so `lib/calcite/front.rb` (CRuby) parses Ruby and RBS into plain JSON, and `bin/calcite-core` turns that JSON into Lean.

```sh
spinel bin/calcite-core -o calcite-core
ruby -r ./lib/calcite/front -rjson -e 'puts JSON.generate("input" => Calcite::Front.input(File.read("examples/pricing.rb")), "baseline" => nil)' | ./calcite-core
ruby test/core.rb  # checks the binary against CRuby on all examples
```

## Tests

With the toolchain above on your `PATH`, run the test suite from the repository root.

```sh
ruby test/run.rb
```

The suite translates the example files, checks their theorems with Lean, and compares the original and regenerated Ruby across a range of inputs. These include negative values, integers wider than 100 bits, and prices around the free-shipping threshold. It also checks that Calcite rejects unsupported inputs and stops before generating Ruby when a supplied proof fails.
