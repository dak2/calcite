# Calcite Design

## Principles

- Calcite translates pure Ruby methods into Lean 4 definitions.
- Ruby is the source of truth. Calcite generates Rules.lean from it. Authors maintain proofs in separate Lean files.
- Calcite reads Ruby source with Prism and never executes it.
- Lean checks the definitions and any explicitly supplied proof file with `lake build Rules CheckProofs`.
- Contracts are proof-time only. A precondition is an assumption in the theorem, not a runtime check.
- Infer a single type for each argument and result from supported operations and calls. Reject ambiguous inputs unless an optional RBS signature resolves them. `Integer` maps to `Int`, `bool` maps to `Bool`, `String` maps to `String`, and `Array[Integer]` maps to `List Int`, and `Integer?` maps to `Option Int`.
- Semantics follow Ruby. Conditions must be `Bool`, with no truthiness. A nested `return` is rejected because it would exit the whole method.
- Unsupported input fails loudly with `line:column` and a reason. Calcite never guesses.

## Non-goals

- Running or analyzing arbitrary Ruby.
- Re-checking proofs. Lean is the only checker.
- Runtime contract checks.
