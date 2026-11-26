import Zook.Char2.SumcheckTargets

/-! Proofs of the S01-S06 compressed-cubic targets (TASKS.txt task 02).
Local char-two polynomial algebra; not global completeness. -/
namespace Zook.Char2.Sumcheck.Proofs
open scoped BigOperators
variable {F : Type} [Field F] [CharP F 2]

private theorem add_add_cancel (x y : F) : x + (x + y) = y := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- S01 -/
theorem interpolation_endpoints : Targets.interpolation_endpoints (F := F) := by
  intro a b
  refine ⟨by simp [interpolate], ?_⟩
  simp only [interpolate, mul_one]
  linear_combination CharTwo.add_self_eq_zero a

/-- S02: segmentCubic stores the uncollapsed product coefficients, so this is a
pure ring identity. -/
theorem segment_eval : Targets.segment_eval (F := F) := by
  intro s x
  simp only [segmentCubic, foldedResidual, interpolate, Cubic.eval]
  ring_nf

private theorem roundCubic_eval {h : Nat} (segments : Fin h → Segment F) (x : F) :
    (roundCubic segments).eval x = ∑ i, (segmentCubic (segments i)).eval x := by
  simp only [roundCubic, Cubic.eval]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- S03 -/
theorem round_eval : Targets.round_eval (F := F) := by
  intro h segments x
  rw [roundCubic_eval]
  exact Finset.sum_congr rfl (fun i _ => segment_eval (segments i) x)

/-- Boolean sum of one segment cubic, via its evaluations at 0 and 1. -/
private theorem seg_booleanSum (s : Segment F) :
    (segmentCubic s).booleanSum = s.e0*(s.a0*s.b0+s.c0) + s.e1*(s.a1*s.b1+s.c1) := by
  rw [Cubic.booleanSum, segment_eval s 0, segment_eval s 1]
  simp only [foldedResidual, interpolate, mul_zero, add_zero, mul_one, add_add_cancel]

/-- S04 -/
theorem round_boolean_sum : Targets.round_boolean_sum (F := F) := by
  intro h segments
  rw [Cubic.booleanSum_eq]
  simp only [roundCubic, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Cubic.booleanSum_eq]
  exact seg_booleanSum (segments i)

/-- S05 -/
theorem combined_eval : Targets.combined_eval (F := F) := by
  intro epsilon relation mask x
  simp only [combine, Cubic.eval]
  ring

/-- S06 -/
theorem satisfied_round_sum : Targets.satisfied_round_sum (F := F) := by
  intro h segments hsat
  rw [round_boolean_sum h segments]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨hl, hr⟩ := hsat i
  dsimp only
  rw [hl, hr]
  simp [CharTwo.add_self_eq_zero]

end Zook.Char2.Sumcheck.Proofs
