# Calcite

**See the Lean behind your Ruby.**

Calcite translates pure Ruby methods into Lean 4 definitions and turns contracts in Ruby comments into theorems. Once Lean checks the proofs, [Lydite](https://github.com/dak2/lydite) can compile the same definitions back to Ruby with RBS signatures.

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
bin/calcite --roundtrip examples/invoice.rb invoice_model
ruby -r ./invoice_model/out/rules -e 'p Rules.total([3000, 1999], "standard")'  # 5998
ruby -r ./invoice_model/out/rules -e 'p Rules.total([3000, 2000], "standard")'  # 5500
```

At 5,000 the standard shipping fee drops from 500 to zero. Tax rounds down to the nearest integer.

## Write a contract

Suppose a coupon reduces the price of an item. The final price should never fall below zero or exceed the original price. If the coupon is worth less than the item, the price should drop by exactly the coupon amount.

```ruby
#: (Integer, Integer) -> Integer
# requires: price >= 0
# requires: coupon >= 0
# ensures: result >= 0
# ensures: result <= price
# ensures: coupon >= price || result + coupon == price
def discounted(price, coupon)
  balance = price - coupon
  balance < 0 ? 0 : balance
end
```

Place the annotations directly above the method, with no blank lines between them. Write them in this order.

1. `#:` gives the positional argument types and return type in an RBS-style signature.
2. Each `# requires:` adds a precondition that applies to every theorem for this method.
3. Each `# ensures:` states a postcondition and generates a separate theorem.

Each condition is a single-line Boolean expression. Argument names refer to their values when the method was called. The reserved name `result` refers to the return value.

In this example, Lean proves all three properties for every pair of nonnegative integers. You can start with just a type signature and add properties later. For properties beyond the annotation syntax, use `import Rules` in a separate Lean file and write the theorems directly.

## Verify and compile back to Ruby

Install [elan](https://github.com/leanprover/elan), then run the following commands from the repository root. The tested setup uses Ruby 4.0.10, Lean 4.36.0, and the Lydite revision pinned below.

```sh
elan toolchain install leanprover/lean4:v4.36.0
git clone https://github.com/dak2/lydite.git vendor/lydite
(cd vendor/lydite && git checkout 981ca217a69bc26659a2e305dfd7b0d294d73bc0 && lake build)
export PATH="$PWD/vendor/lydite/.lake/build/bin:$PATH"
bin/calcite --verify examples/pricing.rb checked
bin/calcite --roundtrip examples/pricing.rb verified
ruby -r ./verified/out/rules -e 'p Rules.checkout(3000, 800, true)'  # 2200
```

| Mode | What Calcite does |
| --- | --- |
| Default | Generates a Lake project with definitions in `Rules.lean`, theorems in `Proofs.lean`, and a rebuild script named `compile.sh`. |
| `--verify` | Generates the project and runs `lake build Proofs`. |
| `--roundtrip` | Verifies the project, then runs Lydite to generate `out/rules.rb` and `out/rules.rbs`. |

Both verification modes require at least one postcondition in the input file. Calcite also exports helper methods without contracts.

### When a proof fails

Calcite tries Lean's `simp` and `grind` tactics. If they fail, look for a counterexample or a missing precondition. If the theorem holds but needs a different proof, edit the proof in `Proofs.lean` and run `sh compile.sh` from the generated project directory.

Weakening a theorem, using `sorry`, or introducing an axiom changes what you can conclude from a successful build. If a manual rebuild fails, the previous files may still be present in `out/`.

## Supported Ruby

- **Methods** — Top-level `snake_case` methods with required positional arguments. Names may end in `?`. Methods may call each other in any order without a receiver. Recursive cycles are rejected. See [helper examples](examples/helpers.rb).
- **Modules** — A file may contain one named module with `def self.method` definitions and integer literal constants. Methods can call helpers with or without `self.`. Calcite inlines constants and exports the functions under `Rules`. Nested modules, instance methods, and external constants are unsupported.
- **Types** — Ruby `Integer` maps to Lean `Int`, and `bool` maps to `Bool`. Integer literals, `true`, and `false` are supported.
- **Strings** — `String` accepts UTF-8 text, plain literals, `+`, `==`, `!=`, `empty?`, `length`, `size`, and single-argument `start_with?`, `end_with?`, and `include?`. Length counts Unicode code points. Interpolation and mutation are unsupported. See [string examples](examples/strings.rb).
- **Integer arrays** — `Array[Integer]` maps to `List Int`. Use integer array literals (including `[]`), `+`, `==`, `!=`, `size`, `length`, `empty?`, `include?`, `reverse`, and zero-argument `sum`. Arrays have value semantics. Lydite copies them on entry and return. Indexing and mutation are unsupported. See [array examples](examples/arrays.rb).
- **Array blocks** — `map` returns integers per element. `select`, `all?`, and `any?` take Boolean predicates. Each block needs one explicit parameter and one pure expression. It can read enclosing variables. See [block examples](examples/blocks.rb).
- **Operators** — Addition, subtraction, multiplication, unary minus, integer comparisons, equality and inequality between values of the same type, and Boolean logic.
- **Integer helpers** — `x.abs`, `x.zero?`, `x.positive?`, `x.negative?`, `[x, y].min`, and `[x, y].max`. The last two require exactly two integer expressions in a literal array. See [the examples](examples/integers.rb).
- **Division** — `/`, `div`, and `%` require a nonzero integer literal divisor. Quotients round down and nonzero remainders have the sign of the divisor. Both `even?` and `odd?` work on negative numbers. See [division examples](examples/division.rb).
- **Control flow** — Local assignments, a final expression or `return`, early returns guarded by `if` or `unless`, ternary expressions, and `if/elsif/else` or `unless/else` with one expression per branch. At the end of a method, branches may contain local assignments before the result. Integer locals support `+=`, `-=`, and `*=`. Nested returns and assignments inside subexpressions are rejected. See [branch examples](examples/branches.rb).
- **Case expressions** — `case` supports same-type values, bounded integer ranges (`..` and `...`), and comma-separated alternatives. Omit the subject to use Boolean conditions. The first match wins. Every branch, including the required `else`, must return the same type. See [case examples](examples/cases.rb).

Conditions must be Boolean. Calcite rejects integers used as truthy values. Classes, dynamic dispatch, recursion, `nil`, I/O, exceptions, loops, and variable divisors are currently unsupported. To use Calcite with an existing application, extract the computation into a standalone method.

## What the proofs guarantee

**Lean checks that the generated definitions satisfy the stated postconditions under the given preconditions.** Review the preconditions carefully. Contradictory assumptions make any conclusion provable. Preconditions do not become runtime checks.

Calcite assumes that Ruby's built-in operations and the methods it calls keep their original definitions. Neither Calcite nor Lydite has a formal proof of semantic preservation. The generated Ruby contains no proof terms. For review, keep the Ruby input, `Rules.lean`, `Proofs.lean`, tool versions, and generated output together.

## Tests

With the toolchain above on your `PATH`, run the test suite from the repository root.

```sh
ruby test/run.rb
```

The suite translates the example files, checks their theorems with Lean, and compares the original and regenerated Ruby across a range of inputs. These include negative values, integers wider than 100 bits, and prices around the free-shipping threshold. It also checks that Calcite rejects unsupported inputs and stops before generating Ruby when a contract is false.
