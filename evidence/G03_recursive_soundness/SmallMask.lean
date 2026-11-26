import Mathlib

/-! G03_recursive_soundness, small-mask extension (EVIDENCE ONLY; not a repo module).

The fold-stage mask of `evidence/G03_smallmask/DESIGN.md` §2 (sha256 4554fca1…), on `μ` variables bound
in order `0, 1, …, μ-1` (variable `j` is bound in fold round `j+1`):

  `M(X) = tail + Σ_j s_j(X_j) · ∏_{l > j} X_l`,  `s_0(Y) = m1·(Y² + Y)`,  `s_j(Y) = a_j·Y + b_j·Y²` (j ≥ 1).

On the Boolean cube the summand of index `j` is written as the product over ALL coordinates `l` of
`sel j l (c l)`, where `sel j l v` is `s_j(v)` at `l = j`, `v` for `l > j` and `1` for `l < j`; this is
literally `s_j(c_j) · ∏_{l>j} c_l`.

* `sum_mask_eq_zero` (SM1): in characteristic two, for `μ ≥ 1` and EVERY value of the coins
  `m1, a, b, tail` (in particular for arbitrary, maliciously committed and decoded mask cells), the cube
  sum of the mask is `0`.
* `sum_cube_prod_bit`: the cube sum of `X_0 ⋯ X_{μ-1}` is `1` (the hidden-constant selector).
* `stage_sum`: the stage polynomial `⟨F,k⟩ + M + c'·X_0⋯X_{μ-1}` sums over the cube to `Σ⟨F,k⟩ + c'`
  whatever the mask coins are — the claim entering a stage does not depend on the mask, so no `µ̃`
  message and no `ε` challenge are needed per stage.
* `sum_mask_general_ne`: the constraint `s_0(1) = 0` is load-bearing (a general degree-2 `s_0` gives cube
  sum `s_0(1)`, e.g. `1`, over `ZMod 2`).
No sorry; see SmallMask.out. -/

namespace G03RS.SmallMask

open Finset

variable {F : Type*} [CommRing F]

/-- Boolean coordinate as a field element. -/
def bit (v : Bool) : F := if v then 1 else 0

/-- Round polynomial `s_j` of the sum-zero fold mask. -/
def s (m1 : F) (a b : ℕ → F) (j : ℕ) (Y : F) : F :=
  if j = 0 then m1 * (Y ^ 2 + Y) else a j * Y + b j * Y ^ 2

/-- Factor of coordinate `l` in the `j`-th mask summand at a cube point. -/
def sel (m1 : F) (a b : ℕ → F) {μ : ℕ} (j l : Fin μ) (v : Bool) : F :=
  if l = j then s m1 a b j (bit v) else if j < l then bit v else 1

/-- The mask on the Boolean cube: `tail + Σ_j s_j(c_j) ∏_{l>j} c_l`. -/
def maskOnCube (μ : ℕ) (m1 : F) (a b : ℕ → F) (tail : F) (c : Fin μ → Bool) : F :=
  tail + ∑ j : Fin μ, ∏ l : Fin μ, sel m1 a b j l (c l)

theorem sel_unfold (m1 : F) (a b : ℕ → F) {μ : ℕ} (j : Fin μ) (c : Fin μ → Bool) :
    ∏ l : Fin μ, sel m1 a b j l (c l) =
      s m1 a b j (bit (c j)) * ∏ l : Fin μ, (if j < l then bit (c l) else (1 : F)) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ
    (fun l => if j < l then bit (c l) else (1 : F)) (mem_univ j)]
  simp only [sel, lt_irrefl, ite_false, one_mul, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.ne_of_mem_erase hl))]

theorem sum_bit_eq_one : ∑ v : Bool, (bit v : F) = 1 := by
  simp [bit]

/-- Cube sum of a product of coordinate factors = product of coordinate sums. -/
theorem sum_cube_prod {μ : ℕ} (g : Fin μ → Bool → F) :
    ∑ c : Fin μ → Bool, ∏ l, g l (c l) = ∏ l, ∑ v : Bool, g l v :=
  (Fintype.prod_sum g).symm

variable [CharP F 2]

theorem two_eq_zero' : (2 : F) = 0 := CharTwo.two_eq_zero

/-- **SM1.** The fold mask sums to zero over the cube for every value of its coins. -/
theorem sum_mask_eq_zero (μ : ℕ) (hμ : 0 < μ) (m1 : F) (a b : ℕ → F) (tail : F) :
    ∑ c : Fin μ → Bool, maskOnCube μ m1 a b tail c = 0 := by
  unfold maskOnCube
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have htail : ∑ _c : Fin μ → Bool, tail = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, two_eq_zero', zero_pow (Nat.pos_iff_ne_zero.mp hμ),
      zero_mul]
  have hj : ∀ j : Fin μ, ∑ c : Fin μ → Bool, ∏ l, sel m1 a b j l (c l) = 0 := by
    intro j
    rw [sum_cube_prod]
    by_cases h0 : (j : ℕ) = 0
    · -- the factor at l = j is s_0(0) + s_0(1) = m1·(1+1) = 0
      apply Finset.prod_eq_zero (mem_univ j)
      have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, two_eq_zero']
      rw [Fintype.sum_bool]
      simp [sel, s, h0, bit, h11]
    · -- the factor at l = 0 < j is Σ_v 1 = 2 = 0
      have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero h0
      apply Finset.prod_eq_zero (mem_univ ⟨0, hμ⟩)
      have hne : (⟨0, hμ⟩ : Fin μ) ≠ j := by
        intro h; apply h0; rw [← h]
      have hnlt : ¬ j < (⟨0, hμ⟩ : Fin μ) := by
        intro h; exact absurd h (by simp [Fin.lt_def])
      simp only [sel, hne, hnlt, ite_false, sum_const, card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, mul_one, two_eq_zero']
  rw [htail, zero_add]
  exact Finset.sum_eq_zero fun j _ => hj j

/-- The hidden-constant selector `X_0 ⋯ X_{μ-1}` sums to `1` over the cube (only the all-ones point). -/
theorem sum_cube_prod_bit (μ : ℕ) : ∑ c : Fin μ → Bool, ∏ l : Fin μ, (bit (c l) : F) = 1 := by
  rw [sum_cube_prod (fun _ v => (bit v : F))]
  simp only [sum_bit_eq_one, Finset.prod_const_one]

/-- **Stage sum.** For any inner-product table `A` (the `⟨F_b, k_b⟩` of a decoded oracle), any mask coins
and any hidden constant `c'`, the stage polynomial sums over the cube to `Σ_b A b + c'`: the mask drops out
for every committed value. -/
theorem stage_sum (μ : ℕ) (hμ : 0 < μ) (A : (Fin μ → Bool) → F) (m1 : F) (a b : ℕ → F)
    (tail c' : F) :
    ∑ c : Fin μ → Bool, (A c + maskOnCube μ m1 a b tail c + c' * ∏ l, (bit (c l) : F)) =
      ∑ c, A c + c' := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mask_eq_zero μ hμ, ← Finset.mul_sum,
    sum_cube_prod_bit, add_zero, mul_one]

end G03RS.SmallMask

/-- Negative control: with a general `s_0(Y) = Y` (so `s_0(1) = 1`), `μ = 1`, the cube sum is `1 ≠ 0`. -/
theorem G03RS.SmallMask.sum_mask_general_ne :
    (∑ c : Fin 1 → Bool, (0 + (if c 0 then (1 : ZMod 2) else 0))) ≠ 0 := by
  decide

#print axioms G03RS.SmallMask.sum_mask_eq_zero
#print axioms G03RS.SmallMask.sum_cube_prod_bit
#print axioms G03RS.SmallMask.stage_sum
#print axioms G03RS.SmallMask.sel_unfold
#print axioms G03RS.SmallMask.sum_mask_general_ne
#check @G03RS.SmallMask.stage_sum
