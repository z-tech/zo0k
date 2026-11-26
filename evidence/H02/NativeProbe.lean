import Lean
/-! H02 probe: how `native_decide` and `decide +kernel` show up in `#print axioms` under Lean 4.35,
and whether `Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.trustCompiler` still exist. -/
theorem probeNative : 2 + 2 = 4 := by native_decide
#print axioms probeNative
theorem probeKernel : 2 + 2 = 4 := by decide +kernel
#print axioms probeKernel
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler] do
    IO.println s!"{n} present in environment: {(env.find? n).isSome}"
