# Calcite Design

## Principles

- Calcite translates pure Ruby methods into Lean 4 definitions and turns `# requires:` / `# ensures:` comments into theorems.
- Ruby is the source of truth. Lean files are generated from it.
- Calcite reads Ruby source with Prism and never executes it.
- Lean checks the proofs. Calcite tries `simp` and `grind`, then runs `lake build Proofs`.
- Contracts are proof-time only. A precondition is an assumption in the theorem, not a runtime check.
- Types are explicit. A `#:` signature gives each argument and the result a type. `Integer` maps to `Int`, `bool` maps to `Bool`, `String` maps to `String`, and `Array[Integer]` maps to `List Int`.
- Semantics follow Ruby. Conditions must be `Bool`, with no truthiness. A nested `return` is rejected because it would exit the whole method.
- Unsupported input fails loudly with `line:column` and a reason. Calcite never guesses.

## Non-goals

- Running or analyzing arbitrary Ruby.
- Re-checking proofs. Lean is the only checker.
- Runtime contract checks.
