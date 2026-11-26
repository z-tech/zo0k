import Zook.Char2.JointTargets
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! J04 `padding_bijective` and J05 `padding_surjective`: the high-degree padding
map is a row-scaled Vandermonde matrix, invertible for distinct nonzero points. -/
namespace Zook.Char2.Joint.Proofs2
open scoped BigOperators
open Zook.Char2.Joint
variable {F : Type} [Field F]

/-- The padding map is `mulVec` by `M i j = points i ^ (messageLength + j)`. -/
private theorem padding_eq_mulVec (q ml : Nat) (points : Fin q → F) :
    paddingEvaluation (r := q) ml points
      = (Matrix.of (fun i j : Fin q => points i ^ (ml + j.val))).mulVec := by
  funext padding i
  simp only [paddingEvaluation, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- `M = diagonal(points i ^ ml) * vandermonde(points)`, hence its determinant is
`(∏ points i ^ ml) * det(vandermonde)`, nonzero for distinct nonzero points. -/
private theorem padding_det_ne_zero (q ml : Nat) (points : Fin q → F)
    (hinj : Function.Injective points) (hnz : ∀ i, points i ≠ 0) :
    (Matrix.of (fun i j : Fin q => points i ^ (ml + j.val))).det ≠ 0 := by
  have hMeq : (Matrix.of (fun i j : Fin q => points i ^ (ml + j.val)))
      = Matrix.diagonal (fun i => points i ^ ml) * Matrix.vandermonde points := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Matrix.vandermonde_apply, pow_add]
    · intro l _ hli; simp [Matrix.diagonal_apply, Ne.symm hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hMeq, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hnz i))
  · exact (Matrix.det_vandermonde_ne_zero_iff).mpr hinj

/-- J04 -/
theorem padding_bijective : Targets.padding_bijective (F := F) := by
  intro q ml points hinj hnz
  set M : Matrix (Fin q) (Fin q) F := Matrix.of (fun i j => points i ^ (ml + j.val)) with hM
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (padding_det_ne_zero q ml points hinj hnz)
  rw [padding_eq_mulVec]
  refine Function.bijective_iff_has_inverse.mpr ⟨M⁻¹.mulVec, ?_, ?_⟩
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  · intro v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]

/-- J05 -/
theorem padding_surjective : Targets.padding_surjective (F := F) := by
  intro q r ml points hqr hinj hnz
  -- The square `q × q` map is already bijective (J04); extend its preimage by zero.
  have hbij := padding_bijective (F := F) q ml points hinj hnz
  intro t
  obtain ⟨p0, hp0⟩ := hbij.surjective t
  refine ⟨fun j => if h : j.val < q then p0 ⟨j.val, h⟩ else 0, ?_⟩
  funext i
  have hLHS : paddingEvaluation (r := r) ml points
        (fun j => if h : j.val < q then p0 ⟨j.val, h⟩ else 0) i
      = ∑ j ∈ Finset.range r,
          (if h : j < q then p0 ⟨j, h⟩ else (0:F)) * points i ^ (ml + j) := by
    simp only [paddingEvaluation]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (if h : j < q then p0 ⟨j, h⟩ else (0:F)) * points i ^ (ml + j)) r]
  have hRHS : paddingEvaluation (r := q) ml points p0 i
      = ∑ j ∈ Finset.range q,
          (if h : j < q then p0 ⟨j, h⟩ else (0:F)) * points i ^ (ml + j) := by
    simp only [paddingEvaluation]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (if h : j < q then p0 ⟨j, h⟩ else (0:F)) * points i ^ (ml + j)) q]
    apply Finset.sum_congr rfl
    intro j _
    rw [dif_pos j.isLt, show (⟨j.val, j.isLt⟩ : Fin q) = j from Fin.ext rfl]
  have hsub : (∑ j ∈ Finset.range q,
        (if h : j < q then p0 ⟨j, h⟩ else (0:F)) * points i ^ (ml + j))
      = ∑ j ∈ Finset.range r,
        (if h : j < q then p0 ⟨j, h⟩ else (0:F)) * points i ^ (ml + j) := by
    apply Finset.sum_subset
      (by intro x hx; rw [Finset.mem_range] at hx ⊢; omega : Finset.range q ⊆ Finset.range r)
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [dif_neg hj, zero_mul]
  rw [hLHS, ← congrFun hp0 i, hRHS, hsub]

end Zook.Char2.Joint.Proofs2
