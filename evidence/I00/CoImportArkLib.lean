import Bizook.Capstone.Work.I00
import ArkLib.OracleReduction.Security.RoundByRound
import ArkLib.ProofSystem.Sumcheck.Spec.General

/-! I00 is importable next to ArkLib's OracleReduction / Sumcheck (no `Prover` clash).
Demonstration: an ArkLib-style per-prefix fresh-challenge bound `Pr{…} ≤ ε` (`ε : ℝ≥0`)
becomes a bound on the contract's exact rational `prob`, as a real inequality. -/

open IOPContract Bizook.Capstone.I00
open scoped ENNReal NNReal

example {C : Type} [Fintype C] [SampleableType C] (bad : C → Bool) (ε : ℝ≥0)
    (h : Pr{let c ← $ᵗ C}[bad c = true] ≤ (ε : ℝ≥0∞)) : ((prob bad : ℚ) : ℝ) ≤ ε :=
  (prEvent_le_coe_iff_prob_le bad ε).1 h

#check @Sumcheck.Spec.oracleVerifier_rbrKnowledgeSoundness
