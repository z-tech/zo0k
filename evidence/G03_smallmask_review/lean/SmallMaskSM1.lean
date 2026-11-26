import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-! G03_smallmask_review scratch (EVIDENCE ONLY; not a repo module).

SM1 of `evidence/G03_smallmask/DESIGN.md` §2, machine-checked for every `μ ≥ 1` over any commutative ring of
characteristic two: the degree-2 suffix-selector fold mask with the constraint `s_1(1) = 0`

  `M(X) = tail + Σ_j s_j(X_j) · ∏_{l > j} X_l`,  `s_1(y) = m1 (y² + y)`,  `s_j(y) = a_j y + b_j y²` (j ≥ 2)

sums to zero over the Boolean cube for EVERY value of its coins (so also for a malicious prover's committed
mask cells). This is the identity that lets the stage-start claim of a masked fold sumcheck equal the unmasked
claim without a `µ̃` message and an `ε` challenge (DESIGN §4, review §2). Variables are 0-indexed here
(`j = 0` is the DESIGN's `j = 1`).

Also: the round count of the small-mask schedule equals SPEC v2's (DESIGN §1 says "one more"). -/

namespace G03SMR
open Finset

variable {F : Type*} [CommRing F] [CharP F 2]

/-- `s_j`: `s_0(y) = m1 (y² + y)` (so `s_0(1) = 0` in char 2) and `s_j(y) = a_j y + b_j y²` for `j ≥ 1`. -/
def sTerm (m1 : F) (a b : ℕ → F) (j : ℕ) (y : F) : F :=
  if j = 0 then m1 * (y ^ 2 + y) else a j * y + b j * y ^ 2

/-- per-variable factor of the `j`-th suffix-selector term: `s_j` at `i = j`, `X_i` for `i > j`, `1` for `i < j`. -/
def factor {μ : ℕ} (m1 : F) (a b : ℕ → F) (j i : Fin μ) (y : F) : F :=
  if i = j then sTerm m1 a b j y else if j < i then y else 1

/-- the degree-2 suffix-selector fold mask (product form). -/
def foldMask (μ : ℕ) (m1 tail : F) (a b : ℕ → F) (X : Fin μ → F) : F :=
  tail + ∑ j : Fin μ, ∏ i : Fin μ, factor m1 a b j i (X i)

/-- The product form is the textbook form `s_j(X_j) · ∏_{l > j} X_l`. -/
theorem prod_factor_eq {μ : ℕ} (m1 : F) (a b : ℕ → F) (j : Fin μ) (X : Fin μ → F) :
    ∏ i : Fin μ, factor m1 a b j i (X i) =
      sTerm m1 a b j (X j) * ∏ l ∈ univ.filter (fun l : Fin μ => j < l), X l := by
  have hjj : factor m1 a b j j (X j) = sTerm m1 a b j (X j) := by simp [factor]
  have hrest : ∏ i ∈ univ \ {j}, factor m1 a b j i (X i) =
      ∏ i ∈ univ \ {j}, (if j < i then X i else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := by simpa using hi
    simp [factor, hij]
  have hL : ∏ i : Fin μ, factor m1 a b j i (X i) =
      factor m1 a b j j (X j) * ∏ i ∈ univ \ {j}, factor m1 a b j i (X i) :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) (fun i => factor m1 a b j i (X i))
  have hR : ∏ l : Fin μ, (if j < l then X l else 1) =
      (if j < j then X j else 1) * ∏ l ∈ univ \ {j}, (if j < l then X l else 1) :=
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) (fun l => if j < l then X l else 1)
  rw [Finset.prod_filter, hL, hR, hjj, hrest]
  simp

/-- **SM1** (sum zero): for `μ ≥ 1`, `Σ_{x ∈ {0,1}^μ} M(x) = 0` for every value of the coins. -/
theorem foldMask_cube_sum (μ : ℕ) (hμ : 0 < μ) (m1 tail : F) (a b : ℕ → F) :
    ∑ x : Fin μ → Bool, foldMask μ m1 tail a b (fun i => if x i then (1 : F) else 0) = 0 := by
  unfold foldMask
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have htail : ∑ _x : Fin μ → Bool, tail = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [CharTwo.two_eq_zero, zero_pow (Nat.pos_iff_ne_zero.mp hμ), zero_mul]
  have hterm : ∀ j : Fin μ,
      ∑ x : Fin μ → Bool, ∏ i : Fin μ, factor m1 a b j i (if x i then (1 : F) else 0) = 0 := by
    intro j
    have key : ∑ x : Fin μ → Bool, ∏ i : Fin μ, factor m1 a b j i (if x i then (1 : F) else 0)
        = ∏ i : Fin μ, ∑ β : Bool, factor m1 a b j i (if β then (1 : F) else 0) :=
      (Fintype.prod_sum (fun i (β : Bool) => factor m1 a b j i (if β then (1 : F) else 0))).symm
    rw [key]
    by_cases hj : (j : ℕ) = 0
    · -- the factor at i = j is s_0(1) + s_0(0) = m1 (1 + 1) = 0
      apply Finset.prod_eq_zero (mem_univ j)
      simp only [Fintype.sum_bool, factor, sTerm, hj, ite_true]
      simp [CharTwo.add_self_eq_zero]
    · -- the factor at i = 0 < j is 1 + 1 = 0
      have h0 : (⟨0, hμ⟩ : Fin μ) ≠ j := by
        intro h
        apply hj
        rw [← h]
      have hlt : ¬ j < (⟨0, hμ⟩ : Fin μ) := by
        simp [Fin.lt_def]
      apply Finset.prod_eq_zero (mem_univ (⟨0, hμ⟩ : Fin μ))
      simp only [Fintype.sum_bool, factor, h0, hlt, ite_false]
      exact CharTwo.add_self_eq_zero 1
  rw [htail, Finset.sum_eq_zero (fun j _ => hterm j), add_zero]

/-- the hidden constant `c · X_1 ⋯ X_μ` sums to `c` over the cube (only the all-ones point survives). -/
theorem cube_sum_constant (μ : ℕ) (c : F) :
    ∑ x : Fin μ → Bool, c * ∏ i : Fin μ, (if x i then (1 : F) else 0) = c := by
  rw [← Finset.mul_sum]
  have key : ∑ x : Fin μ → Bool, ∏ i : Fin μ, (if x i then (1 : F) else 0)
      = ∏ _i : Fin μ, ∑ β : Bool, (if β then (1 : F) else 0) :=
    (Fintype.prod_sum (fun (_i : Fin μ) (β : Bool) => (if β then (1 : F) else 0))).symm
  rw [key]
  simp

/-- **Stage-start claim** (DESIGN §2 "So Σ_b G(b) = Σ_b ⟨F_b,k_b⟩ + c"; review §2): the mask plus the hidden
constant contribute exactly `c` to the cube sum, for EVERY value of the (possibly malicious) mask coins. So the
masked claim `D_{s,0}` coincides with the unmasked claim `⟨v,k⟩ + ⟨D2,σ2⟩ = run`; no `µ̃` and no `ε` are needed. -/
theorem stage_start_mask_plus_constant (μ : ℕ) (hμ : 0 < μ) (m1 tail c : F) (a b : ℕ → F) :
    ∑ x : Fin μ → Bool, (foldMask μ m1 tail a b (fun i => if x i then (1 : F) else 0)
        + c * ∏ i : Fin μ, (if x i then (1 : F) else 0)) = c := by
  rw [Finset.sum_add_distrib, foldMask_cube_sum μ hμ m1 tail a b, cube_sum_constant, zero_add]

/-- the unconstrained alternative `s_0(y) = a_0 y + b_0 y²` does NOT sum to zero: its cube sum is `a_0 + b_0`
(μ = 1), which is why the constraint `s_1(1) = 0` (or a `µ̃` message plus an `ε` challenge) is needed. -/
theorem unconstrained_cube_sum (a0 b0 tail : F) :
    ∑ x : Bool, (tail + (a0 * (if x then (1 : F) else 0) + b0 * (if x then (1 : F) else 0) ^ 2)) = a0 + b0 := by
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  have h : tail + tail = 0 := CharTwo.add_self_eq_zero tail
  linear_combination h

/-- Round count: front end `ℓ+4`, `Σμ_s` folds, `S−1` switches, blinder round, terminal round equals SPEC v2's
`ℓ + 5 + Σ_s (μ_s + 1)` (DESIGN §1 states "one more"). -/
theorem smallmask_rounds_eq (ℓ S sumMu : ℕ) (hS : 1 ≤ S) :
    ℓ + 4 + sumMu + (S - 1) + 2 = ℓ + 5 + (sumMu + S) := by
  omega

end G03SMR

#print axioms G03SMR.prod_factor_eq
#print axioms G03SMR.foldMask_cube_sum
#print axioms G03SMR.unconstrained_cube_sum
#print axioms G03SMR.smallmask_rounds_eq
#print axioms G03SMR.cube_sum_constant
#print axioms G03SMR.stage_start_mask_plus_constant
#check @G03SMR.foldMask_cube_sum
#check @G03SMR.stage_start_mask_plus_constant
