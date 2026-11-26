import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R00

/-!
# R01 — original R1CS ↔ padded residual; MLE and row-combination identities

Task R01 ("Relate original R1CS to padded residual vector"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 3 (namespace `G06R2.R01`).

Delivered.

* `satIff`   : `cs.Sat x w ↔ residualMLE cs x (pow2Witness w) = 0`, for every public input and every
  witness of arbitrary field values (both directions). F03 `sat_iff_residualMLE_eq_zero` (stated for
  an ARBITRARY padded witness `wit`, read back through `pow2Unpad`) + `pow2Unpad_pow2Witness`.
* `mleAgree` : ArkLib's polynomial `MLE` (through F03 `residualMLE`) evaluates to the function-level
  `mleEval` at every point (pure `eval` computation on `eqPolynomial`).
* `rowComb`  : (I6) `M̃z(α) = M̃z_pub(α) + ⟨r_M^w(α), w⟩`. Row-wise, `M·z(w) = M·z(0) + Σ_i M[·, col(inr i)]·w_i`
  where `col = colIndex (pow2Size p q)` is F03's frozen column map: public columns cancel, padded
  columns of the padded matrices vanish (`padMatrices_col_eq_zero`), witness columns read
  `w_i` (`z_pad_colIndex`, `pow2Unpad_pow2Witness`).
* `resTable` : `cubeResidual = Az∘Bz + Cz` in characteristic two (F03 `arkResidual` is `AzBz − Cz`).
* `target`   : the frozen closure `G06R2.R01.Target` (with its `[CharP F 2]`).

Extra corollaries (not part of the frozen target):
* `residualMLE_unpad` / `sat_iff_residualMLE_any` : the residual polynomial of ANY padded witness
  equals that of its committed part; no assumption that padded variables are honest/zero.
* `sat_wpart_iff` : `satIff` read at the committed witness `wpart l0 q V` of the frozen LAY-DP index
  map (`msgCell`), for every `V`.
* `C1leaf_iff_mle_charTwo` : R00's `C1leaf_iff_mle` with both R01 premises discharged.

No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2
open G06R2
open Zook.Char2.Capstone.R1CSIndex
open Matrix
open scoped BigOperators

namespace Zook.Char2.Capstone.R01

section Generic
variable {F : Type} [Field F] {p q : ℕ}

/-- R01.1 — `Sat ⇔ res̃ = 0` for the committed witness (arbitrary field values, both directions). -/
theorem satIff : G06R2.R01.satIff (F := F) (p := p) (q := q) := by
  intro cs x w
  have h := sat_iff_residualMLE_eq_zero cs x (pow2Witness w)
  rwa [pow2Unpad_pow2Witness] at h

/-- Generic `eval ∘ MLE = mleEval` on any cube dimension. -/
theorem eval_MLE_eq_mleEval {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (X : Fin ℓ → F) :
    MvPolynomial.eval X (MvPolynomial.MLE T) = mleEval T X := by
  unfold MvPolynomial.MLE mleEval eqPoly bitsF
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, map_add,
    map_sub, map_one]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-- R01.2 — ArkLib/F03 polynomial MLE agrees with the function-level `mleEval`. -/
theorem mleAgree : G06R2.R01.mleAgree (F := F) (p := p) (q := q) := by
  intro cs x w X
  exact eval_MLE_eq_mleEval (cubeResidual cs x (pow2Witness w)) X

/-- Row-wise linearity of the padded product in the witness along the frozen column map. -/
theorem mulVec_pow2Witness (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (w : Fin q → F) (M : R1CS.MatrixIdx) (r : Fin (pow2Size p q).m) :
    (pow2Matrices cs M *ᵥ R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) w)) r =
      (pow2Matrices cs M *ᵥ R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) (0 : Fin q → F))) r +
        ∑ i, pow2Matrices cs M r (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) (Sum.inr i)) *
          w i := by
  set col := colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q)
  set A := pow2Matrices cs M
  set zw := R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) w)
  set z0 := R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) (0 : Fin q → F))
  have hz : ∀ t, ∀ u : Fin q → F,
      R1CS.𝕫 (pow2Statement (q := q) x) (pow2Witness (p := p) u) (col t) = Sum.elim x u t := by
    intro t u
    have := z_pad_colIndex (F := F) (pow2_hx p q) (pow2_hw p q) x (pow2Witness (p := p) u) t
    have hu : Zook.Char2.Capstone.R1CSBridge.unpadWitness p q (pow2Size p q) (pow2_hw p q) (pow2Witness (p := p) u)
        = u := pow2Unpad_pow2Witness u
    rw [hu] at this
    exact this
  have key : ∀ c, A r c * zw c =
      A r c * z0 c + ∑ i, if col (Sum.inr i) = c then A r (col (Sum.inr i)) * w i else 0 := by
    intro c
    by_cases hc : ∃ t, col t = c
    · obtain ⟨t, rfl⟩ := hc
      rcases t with j | k
      · have h1 : ∀ i : Fin q, col (Sum.inr i) ≠ col (Sum.inl j) := fun i h =>
          Sum.inr_ne_inl (colIndex_injective (pow2_hx p q) (pow2_hw p q) h)
        simp only [zw, z0, hz, Sum.elim_inl, h1, ite_false, Finset.sum_const_zero, add_zero]
      · have h1 : ∀ i : Fin q, col (Sum.inr i) = col (Sum.inr k) ↔ i = k := fun i =>
          ⟨fun h => Sum.inr_injective (colIndex_injective (pow2_hx p q) (pow2_hw p q) h),
            fun h => h ▸ rfl⟩
        simp only [zw, z0, hz, Sum.elim_inr, h1, Pi.zero_apply, mul_zero, zero_add,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · push Not at hc
      have h0 : A r c = 0 := padMatrices_col_eq_zero (pow2_hx p q) (pow2_hw p q) cs M r c hc
      have h1 : ∀ i : Fin q, ¬ col (Sum.inr i) = c := fun i => hc _
      simp only [h0, zero_mul, h1, ite_false, Finset.sum_const_zero, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- R01.3 (I6) — `M̃z(α) = M̃z_pub(α) + ⟨r_M^w(α), w⟩`. -/
theorem rowComb : G06R2.R01.rowComb (F := F) (p := p) (q := q) := by
  intro cs x w M α
  unfold mleEval rW
  have hrow : ∀ b : Fin (ell p q) → Fin 2, rowTable cs x w M b = rowTable cs x 0 M b +
      ∑ i, pow2Matrices cs M (cubeIndex b)
        (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) (Sum.inr i)) * w i :=
    fun b => mulVec_pow2Witness cs x w M (cubeIndex b)
  simp only [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The residual polynomial of an ARBITRARY padded witness equals that of its committed part:
padded witness variables are never assumed honest. -/
theorem residualMLE_unpad (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    residualMLE cs x wit = residualMLE cs x (pow2Witness (pow2Unpad wit)) := by
  unfold residualMLE
  rw [cubeResidual_congr cs x wit (pow2Witness (pow2Unpad wit)) (pow2Unpad_pow2Witness _).symm]

/-- `satIff` for an arbitrary padded witness (no honesty assumption on padded variables). -/
theorem sat_iff_residualMLE_any (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat x (pow2Unpad wit) ↔ residualMLE cs x wit = 0 :=
  sat_iff_residualMLE_eq_zero cs x wit

/-- `satIff` at the committed witness of the frozen LAY-DP index map (`wpart = msgCell` on
`[0, q)`), for every (possibly malicious) decoded `W1` matrix `V`. -/
theorem sat_wpart_iff (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) :
    cs.Sat x (wpart l0 q V) ↔ residualMLE cs x (pow2Witness (wpart l0 q V)) = 0 :=
  satIff cs x (wpart l0 q V)

end Generic

section CharTwo
variable {F : Type} [Field F] {p q : ℕ} [CharP F 2]

/-- R01.4 — residual table `= Az∘Bz + Cz` (characteristic two). -/
theorem resTable : G06R2.R01.resTable (F := F) (p := p) (q := q) := by
  intro cs x w b
  unfold cubeResidual arkResidual rowTable
  exact CharTwo.sub_eq_add _ _

/-- **R01 closure**: the frozen `G06R2.R01.Target`. -/
theorem target : G06R2.R01.Target (F := F) (p := p) (q := q) :=
  ⟨satIff, mleAgree, rowComb, resTable⟩

/-- R00's `C1leaf_iff_mle` with both R01 premises discharged (characteristic two). -/
theorem C1leaf_iff_mle_charTwo [Fintype F] [DecidableEq F]
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (τ : Fin (ell p q) → F) :
    C1leaf cs x w τ ↔
      mleEval (fun b => rowTable cs x w .A b * rowTable cs x w .B b + rowTable cs x w .C b) τ = 0 :=
  Zook.Char2.Capstone.R00.C1leaf_iff_mle mleAgree resTable cs x w τ

end CharTwo

end Zook.Char2.Capstone.R01
