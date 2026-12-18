import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Proofs

open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Proofs | throwError "missing Proofs module"
  for name in env.header.moduleData[idx.toNat]!.constNames do
    if (← collectAxioms name).contains ``sorryAx then
      throwError "incomplete proof: {name} depends on sorry"
