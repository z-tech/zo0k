import Lean
/-! H02 delta probe: in Lean v4.35 `Lean.ofReduceBool` no longer exists, and `native_decide` leaves an
auxiliary AXIOM `<decl>._native.native_decide.ax_*` (so the environment-wide axiom inventory of
`AxiomAudit.lean`, which found only the 12 `Init` axioms, rules out any `native_decide`). -/
open Lean Elab Command
theorem probeNative : 2 + 2 = 4 := by native_decide
#print axioms probeNative
elab "#probe_ofReduceBool" : command => do
  let env ← getEnv
  logInfo m!"Lean.ofReduceBool present: {env.contains `Lean.ofReduceBool}; Lean.ofReduceNat present: {env.contains `Lean.ofReduceNat}; Lean.trustCompiler present: {env.contains `Lean.trustCompiler}"
#probe_ofReduceBool
