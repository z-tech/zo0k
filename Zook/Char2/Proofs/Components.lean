import Zook.Char2.ComponentTargets
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Proofs of the P01-P05, Q01-Q04, A01-A03 reduction targets
(TASKS.txt tasks 05-07). Scalar algebra + root bounds; no commitment binding
or IOP soundness is claimed. -/
namespace Zook.Char2.Components.Proofs
open scoped BigOperators
open Polynomial
variable {F : Type} [Field F]

/-- A nodup list of roots of a nonzero polynomial is no longer than its degree. -/
theorem roots_length_le {p : Polynomial F} (hp : p ≠ 0) (roots : List F)
    (hnd : roots.Nodup) (hr : ∀ x ∈ roots, p.eval x = 0) :
    roots.length ≤ p.natDegree := by
  classical
  have hsub : roots.toFinset ⊆ p.roots.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hr x hx
  calc roots.length = roots.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := p.roots.toFinset_card_le
    _ ≤ p.natDegree := card_roots' p

/-! ### Product reduction (P01-P05) -/

/-- P01 -/
theorem product_complete [CharP F 2] : Targets.product_complete (F := F) := by
  intro a b rho tau lambda
  refine ⟨rfl, rfl, ?_⟩
  simp only [honestProductAux]
  ring

/-- P02 -/
theorem product_eliminate [CharP F 2] : Targets.product_eliminate (F := F) := by
  intro a b c aux lambda
  simp only [productPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- P03 -/
theorem product_nonzero [CharP F 2] : Targets.product_nonzero (F := F) := by
  intro a b c aux hne hp
  apply hne
  have h2 : (productPolynomial a b c aux).coeff 2 = a*b+c := by
    simp only [productPolynomial, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    norm_num
  rw [hp, coeff_zero] at h2
  linear_combination -h2 - CharTwo.add_self_eq_zero c

/-- P04 -/
theorem product_accepts_root [CharP F 2] : Targets.product_accepts_root (F := F) := by
  intro a b c aux lambda t u h
  obtain ⟨ht, hu, htu⟩ := h
  rw [← product_eliminate a b c aux lambda, ← ht, ← hu, ← htu, CharTwo.add_self_eq_zero]

/-- P05 -/
theorem product_root_count [CharP F 2] : Targets.product_root_count (F := F) := by
  intro a b c aux hne roots hnd hr
  have hdeg : (productPolynomial a b c aux).natDegree ≤ 2 := by
    simp only [productPolynomial]; compute_degree
  exact (roots_length_le (product_nonzero a b c aux hne) roots hnd hr).trans hdeg

/-! ### Square reduction (Q01-Q04) -/

/-- Q01 -/
theorem square_complete [CharP F 2] : Targets.square_complete (F := F) := by
  intro a rho lambda
  refine ⟨rfl, ?_⟩
  linear_combination CharTwo.add_self_eq_zero (rho * lambda * a)

/-- Q02 -/
theorem square_eliminate [CharP F 2] : Targets.square_eliminate (F := F) := by
  intro a b aux lambda
  simp only [squarePolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination CharTwo.add_self_eq_zero (aux.rho * lambda * a)

/-- Q03 -/
theorem square_nonzero [CharP F 2] : Targets.square_nonzero (F := F) := by
  intro a b aux hne hp
  apply hne
  have h2 : (squarePolynomial a b aux).coeff 2 = a^2+b := by
    simp only [squarePolynomial, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    norm_num
  rw [hp, coeff_zero] at h2
  linear_combination -h2 - CharTwo.add_self_eq_zero b

/-- Q04 -/
theorem square_accepts_root [CharP F 2] : Targets.square_accepts_root (F := F) := by
  intro a b aux lambda t h
  obtain ⟨ht, hsq⟩ := h
  rw [← square_eliminate a b aux lambda, ← ht, ← hsq, CharTwo.add_self_eq_zero]

/-- Q05 -/
theorem square_root_count [CharP F 2] : Targets.square_root_count (F := F) := by
  intro a b aux hne roots hnd hr
  have hdeg : (squarePolynomial a b aux).natDegree ≤ 2 := by
    simp only [squarePolynomial]; compute_degree
  exact (roots_length_le (square_nonzero a b aux hne) roots hnd hr).trans hdeg

/-! ### Batching (A01-A03) -/

/-- A01 -/
theorem batch_coeff [CharP F 2] : Targets.batch_coeff (F := F) := by
  intro n rs i
  simp only [batchPolynomial, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg (fun h => hji (Fin.val_injective h.symm)), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A02 -/
theorem batch_nonzero [CharP F 2] : Targets.batch_nonzero (F := F) := by
  intro n rs h hp
  obtain ⟨i, hi⟩ := h
  apply hi
  rw [← batch_coeff n rs i, hp, coeff_zero]

/-- A03 -/
theorem batch_root_count [CharP F 2] : Targets.batch_root_count (F := F) := by
  intro n rs h roots hnd hr
  have hdeg : (batchPolynomial rs).natDegree ≤ n - 1 := by
    simp only [batchPolynomial]
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine le_trans ?_ (Nat.le_sub_one_of_lt i.isLt)
    compute_degree
  exact (roots_length_le (batch_nonzero n rs h) roots hnd hr).trans hdeg

end Zook.Char2.Components.Proofs
