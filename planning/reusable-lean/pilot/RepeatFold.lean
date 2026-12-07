import Upstreaming.EncodedFold
import Mathlib.Tactic.LinearCombination

namespace Examples.RepetitionFold
open Polynomial IOPKnowledge
open RoundReduction EncodedFold
variable {F : Type} [Field F] [Fintype F]

/-- The two rows each contain the intercept and slope of a line. Honest rows repeat a message. -/
private def line (v : F × F) (t : F) := v.1 + t * v.2

open Classical in
private def repetition : Code F ((F × F) × (F × F)) (F × F) F 1 where
  nearBefore w v := w.1 = v ∧ w.2 = v
  nearAfter w t u := line w.1 t = u ∧ line w.2 t = u
  fold t v := line v t
  preserves w v hv t := by simp [hv.1, hv.2]
  unique w t u u' hu hu' := hu.1.symm.trans hu'.1
  far w noMessage := by
    have ne : w.1 ≠ w.2 := fun h => noMessage ⟨w.2, h, rfl⟩
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨_, h₁, h₂⟩ := ha
    obtain ⟨_, h₃, h₄⟩ := hb
    have eqA := h₁.trans h₂.symm
    have eqB := h₃.trans h₄.symm
    unfold line at eqA eqB
    by_cases slopes : w.1.2 = w.2.2
    · rw [slopes] at eqA
      exact (ne (Prod.ext (add_right_cancel eqA) slopes)).elim
    · apply mul_right_cancel₀ (sub_ne_zero.mpr slopes)
      linear_combination eqA - eqB

open Classical in
/-- A dishonest claim about the sum of evaluations at zero and one survives at most one challenge,
even if the two received rows are inconsistent. -/
theorem one_challenge (w : (F × F) × (F × F)) (malicious : F × F)
    (invalid : ¬ ∃ v, (w.1 = v ∧ w.2 = v) ∧ line v 0 + line v 1 = line malicious 0 + line malicious 1) :
    (Finset.univ.filter fun t => ∃ u, (line w.1 t = u ∧ line w.2 t = u) ∧ u = line malicious t).card ≤ 1 := by
  have degree (v : F × F) : RoundDegree.Deg 1 (line v) := by
    use C v.1 + X * C v.2
    refine ⟨natDegree_add_le_of_degree_le (by simp) ?_, by intro t; simp only [line, eval_add, eval_C, eval_mul, eval_X]⟩
    exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  apply le_trans (Finset.card_le_card _) (count repetition w (fun v => line v 0 + line v 1) (fun _ u => u)
    (line malicious 0 + line malicious 1) (line malicious) degree (fun _ => rfl) (degree _) rfl invalid)
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ht

omit [Fintype F] in
/-- With rows 0 and X, the parent has no close message and the false claim survives exactly at 0. -/
theorem far_example (t : F) :
    (∃ u : F, (line (0, 0) t = u ∧ line (0, 1) t = u) ∧ u = line (0, 0) t) ↔ t = 0 := by
  simp [line]

end Examples.RepetitionFold
#print axioms Examples.RepetitionFold.one_challenge
#print axioms Examples.RepetitionFold.far_example
