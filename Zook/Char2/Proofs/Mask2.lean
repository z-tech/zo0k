import Zook.Char2.MaskTargets
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! M02 `terminal_suffix`: the left-to-right running mask fold equals the
suffix-product evaluation. Proved by a Horner expansion over `Finset.range`,
then reindexed to the `Fin k` suffix products. -/
namespace Zook.Char2.Mask.Proofs2
open scoped BigOperators
open Zook.Char2 Zook.Char2.Mask
variable {F : Type} [Field F] [CharP F 2] {k : Nat}

/-- Horner expansion of the running mask over an initial segment `n ≤ k`. -/
private theorem horner_range (m : Data F k) (gamma : Fin k → F)
    (g : Nat → F) (A : Nat → F)
    (hg : ∀ i (h : i < k), g i = gamma ⟨i, h⟩)
    (hA : ∀ (j : Nat) (h : j < k), A j = (polynomial m ⟨j, h⟩).eval (gamma ⟨j, h⟩)) :
    ∀ n, n ≤ k → runningMask m gamma n
      = ∑ j ∈ Finset.range n, A j * ∏ i ∈ Finset.Ico (j + 1) n, g i := by
  intro n
  induction n with
  | zero => intro _; simp [runningMask]
  | succ n ih =>
    intro hn1
    have hn : n < k := by omega
    simp only [runningMask]
    rw [dif_pos hn, advance, ih (by omega), Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, mul_one, ← hA n hn, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.prod_Ico_succ_top (by omega : j + 1 ≤ n), hg n hn]
    ring

/-- M02 -/
theorem terminal_suffix : Targets.terminal_suffix (F := F) (k := k) := by
  classical
  intro hk m gamma
  set g : Nat → F := fun i => if h : i < k then gamma ⟨i, h⟩ else 0 with hgdef
  set A : Nat → F := fun j => if h : j < k then (polynomial m ⟨j, h⟩).eval (gamma ⟨j, h⟩) else 0
    with hAdef
  have hg : ∀ i (h : i < k), g i = gamma ⟨i, h⟩ := by intro i h; simp [hgdef, h]
  have hA : ∀ j (h : j < k), A j = (polynomial m ⟨j, h⟩).eval (gamma ⟨j, h⟩) := by
    intro j h; simp [hAdef, h]
  rw [horner_range m gamma g A hg hA k le_rfl,
    ← Fin.sum_univ_eq_sum_range (fun j => A j * ∏ i ∈ Finset.Ico (j + 1) k, g i) k]
  -- Each `Fin k` term: A j.val = c0 + body j, and the Ico product = the suffix product.
  have hterm : ∀ j : Fin k, A j.val * ∏ i ∈ Finset.Ico (j.val + 1) k, g i
      = (if j.val + 1 = k then m.tail else 0)
          * (∏ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), gamma i)
        + (∏ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), gamma i)
          * (m.linear j * gamma j + m.quadratic j * (gamma j) ^ 2 + m.cubic j * (gamma j) ^ 3) := by
    intro j
    have hAj : A j.val = (if j.val + 1 = k then m.tail else 0)
        + (m.linear j * gamma j + m.quadratic j * (gamma j) ^ 2 + m.cubic j * (gamma j) ^ 3) := by
      rw [hA j.val j.isLt, show (⟨j.val, j.isLt⟩ : Fin k) = j from Fin.ext rfl]
      simp only [polynomial, normalizedMask, Cubic.eval, decide_eq_true_eq]
      by_cases hjk : j.val + 1 = k <;> simp [hjk] <;> ring
    have hprod : (∏ i ∈ Finset.Ico (j.val + 1) k, g i)
        = ∏ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), gamma i := by
      rw [Finset.prod_filter,
        show (∏ i : Fin k, if j.val < i.val then gamma i else 1)
            = ∏ i : Fin k, (if j.val < i.val then g i.val else 1) from
          Finset.prod_congr rfl (fun i _ => by
            by_cases h : j.val < i.val <;> simp [h, hg i.val i.isLt]),
        Fin.prod_univ_eq_prod_range (fun x => if j.val < x then g x else 1) k,
        ← Finset.prod_filter]
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hAj, hprod]; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
  -- the tail sum collapses to m.tail (only j = k-1 survives, with empty suffix product)
  have htail : (∑ j : Fin k, (if j.val + 1 = k then m.tail else 0)
      * ∏ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), gamma i) = m.tail := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp only [Fin.val_mk]
      rw [if_pos (by omega : k - 1 + 1 = k)]
      have hempty : Finset.univ.filter (fun i : Fin k => (k - 1) < i.val) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _; have := i.isLt; omega
      rw [hempty, Finset.prod_empty, mul_one]
    · intro j _ hj
      have hjk : j.val + 1 ≠ k := by
        intro h; apply hj; apply Fin.ext; simp only [Fin.val_mk]; omega
      simp [hjk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htail, suffixEvaluation]

end Zook.Char2.Mask.Proofs2
