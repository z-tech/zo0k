import Zook.Char2.JointTargets
import Mathlib.Tactic.Ring

/-! Proofs of the J01-J03 joint-terminal algebra targets (TASKS.txt task 10).
Linear/Vandermonde algebra only; not a straight-line extractor. -/
namespace Zook.Char2.Joint.Proofs
open scoped BigOperators
variable {F : Type} [Field F] {members : Nat} {degree : Fin members → Nat}

/-- J01 -/
theorem aggregate_complete : Targets.aggregate_complete (F := F) (degree := degree) := by
  intro forms source blinder lambda
  simp only [aggregate, response]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- J02 -/
theorem evaluation_complete : Targets.evaluation_complete (F := F) (degree := degree) := by
  intro source blinder lambda j x
  simp only [evaluate, response]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- J03 -/
theorem two_response_extract : Targets.two_response_extract (F := F) (degree := degree) := by
  intro source blinder lambda₁ lambda₂ hne
  funext j i
  simp only [extract, response]
  rw [div_eq_iff (sub_ne_zero.mpr hne)]
  ring

end Zook.Char2.Joint.Proofs
