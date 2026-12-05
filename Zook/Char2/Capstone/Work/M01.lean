import IOPKnowledge.MaskCoordinates
import Zook.Char2.Capstone.TargetsRev2
import Upstreaming.SuffixMask

/-! # M01: characteristic-two mask algebra and observation inverses (SM1–SM3, σ2, A1)

Proves the components of the frozen card target `G06R2.M01.Target`
(Zook.Char2/Capstone/TargetsRev2.lean) that the capstone uses, for every field of characteristic
two: `sm1_holds`, `stageStart_holds`, `maskCoeffEq_holds`, `sm23_holds`, `frontA1_holds`.

Two layers.

1. `LinearCodes.SuffixMask` in `Upstreaming.SuffixMask` (Mathlib only), re-exported
   through `Zook.Char2.Capstone.M01.Generic` for compatibility.
   For any commutative ring of characteristic two, the cube sum of a suffix-selector polynomial
   `tail + Σ_j s_j(X_j)·∏_{l>j} X_l` (each `s_j(0) = 0`) with the first `k` coordinates bound to an
   ARBITRARY prefix `t` has the closed form
   `[k ≥ μ]·tail + Σ_{jj<k} (bound summand jj) + [k < μ]·s_k(1)` (`cube_sufMask`), over any
   two-point bit type; and `Fin (2^r)` read big-endian (`testBit`) is the prefix-`false` cube
   (`sum_pow2_bits`, via Mathlib's `finFunctionFinEquiv`).
2. `Zook.Char2.Capstone.M01`: the instantiation on the FROZEN definitions (`Mstage`, `stageUni`,
   `stageTail`, `stageX`, `PS`, `maskCoeff`, `stageObserve`, `frontMask`, `frontSumAfter`,
   `frontObserve`, `frontObsMu`), which unfold by `rfl` to the generic `sufMask`.
   * SM1, stage start, SM2/SM3 (`sm23`), A1 (`frontA1`) hold for EVERY coin vector (malicious
     masks included) and EVERY prefix challenge (`θs`, `α`; zero values included): no
     nonvanishing or distinctness premise appears anywhere.
   * `maskCoeffEq` holds over EVERY field (no characteristic premise). The observation maps are
     invertible: the equivalence `stageObsEquiv : F^{2μ} ≃ (F×F)^μ` and the injective front
     observation `frontObs` (`frontObs_injective`, `ℓ ≥ 1`), so every mask coordinate is
     independent and the whole coin vector is determined by the transmitted coefficients.

`G06R2.M01.Target` elaborates as `{F : Type} → [Field F] → Prop`: the section's `[CharP F 2]` is
NOT captured by the definition. Characteristic two is therefore a premise of the lemmas above; it
is necessary (SM1 fails over `ZMod 3`, see `the design notes`).
-/

namespace Zook.Char2.Capstone.M01.Generic
export LinearCodes.SuffixMask (
  sufProd sufMask cubePt prefixTerm
  prod_selector ind_eq_prod prefixTerm_congr prefixTerm_last
  prefixTerm_lin sum_prefix_split sum_ite_val_eq cube_ind
  cube_term cube_sufMask sum_pow2_bits)
end Zook.Char2.Capstone.M01.Generic

/-! ## The Zook.Char2 instantiation (frozen `Zook.Char2.Bsm2` / `G06R2` definitions) -/

namespace Zook.Char2.Capstone.M01

open Finset Zook.Char2.Bsm2 G06R2 _root_.Zook.Char2.Capstone.M01.Generic
open scoped BigOperators

section Bridge
variable {F : Type} [Field F]

/-- the Boolean value of a bit -/
def bitB (v : Bool) : F := if v then 1 else 0

/-- big-endian bit point of `b : Fin (2^r)` on coordinates `k..k+r−1` (the `foldOnce` order) -/
def bitPt (k r μ : ℕ) (b : Fin (2 ^ r)) : Fin μ → Bool :=
  fun i => if i.val < k then false else b.val.testBit (k + r - 1 - i.val)

theorem stageX_eq (μ k r : ℕ) (θs : List F) (b : Fin (2 ^ r)) :
    stageX μ k r θs b = cubePt k (fun i => θs.getD i.val 0) bitB (bitPt k r μ b) := by
  funext i
  by_cases hi : i.val < k <;> simp [stageX, cubePt, bitPt, bitB, hi]

theorem sum_bitB (f : F → F) : ∑ v : Bool, f (bitB v) = f 0 + f 1 := by
  simp [bitB, add_comm]

theorem sum_bitFin2 (f : F → F) : ∑ v : Fin 2, f ((v : ℕ) : F) = f 0 + f 1 := by
  simp [Fin.sum_univ_two]

theorem stageUni_zero (μ : ℕ) (M : Fin (2 * μ) → F) (j : ℕ) : stageUni μ M j 0 = 0 := by
  simp [stageUni]

theorem coin_of_lt {k : ℕ} (M : Fin k → F) (i : Fin k) : coin M i.val = M i := by
  simp [coin, i.isLt]

end Bridge

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

/-- **Partial stage sum** (closed form). After `k` folds with challenges `θs` and `r = μ − k`
cube bits left, the stage mask sums (over the frozen `stageX` big-endian cube) to
`[r = 0]·tail + Σ_{jj<k} (bound summand jj) + [k < μ]·s_k(1)`, for EVERY coin vector `M` and
EVERY challenge list `θs` (zeros included). -/
theorem stage_partial (μ k r : ℕ) (h : k + r = μ) (M : Fin (2 * μ) → F) (θs : List F) :
    ∑ b : Fin (2 ^ r), Mstage μ M (stageX μ k r θs b) =
      (if k < μ then 0 else stageTail μ M) +
        ∑ jj : Fin μ, ((if jj.val < k then
            prefixTerm k (fun i => θs.getD i.val 0) (fun j y => stageUni μ M (j.val + 1) y) jj
          else 0) + (if jj.val = k then stageUni μ M (jj.val + 1) 1 else 0)) := by
  simp_rw [stageX_eq]
  exact (sum_pow2_bits k r μ h (fun c => Mstage μ M
      (cubePt k (fun i => θs.getD i.val 0) bitB c))).trans
    (cube_sufMask false bitB sum_bitB k (fun i => θs.getD i.val 0) (stageTail μ M)
      (fun j y => stageUni μ M (j.val + 1) y) (fun j => stageUni_zero μ M (j.val + 1)))

theorem stageUni_one_one (μ : ℕ) (M : Fin (2 * μ) → F) : stageUni μ M 1 1 = 0 := by
  simp [stageUni, CharTwo.add_self_eq_zero]

/-- **M01.1 (SM1).** -/
theorem sm1_holds : M01.sm1 (F := F) := by
  intro μ M
  rw [stage_partial μ 0 μ (Nat.zero_add μ) M []]
  simp only [Nat.not_lt_zero, ite_false, zero_add]
  rw [sum_ite_val_eq 0 (fun jj : Fin μ => stageUni μ M (jj.val + 1) 1)]
  split_ifs with hμ
  · simpa using stageUni_one_one μ M
  · simp [stageTail, show μ = 0 by omega]

omit [CharP F 2] in
theorem sum_last_indicator (μ : ℕ) :
    ∑ b : Fin (2 ^ μ), (if b.val + 1 = 2 ^ μ then (1 : F) else 0) = 1 := by
  have hpos := Nat.two_pow_pos μ
  rw [Fintype.sum_eq_single ⟨2 ^ μ - 1, by omega⟩
    fun b hb => ite_eq_right fun e => hb (Fin.ext (by change b.val = 2 ^ μ - 1; omega))]
  exact ite_eq_left (show 2 ^ μ - 1 + 1 = 2 ^ μ by omega)

/-- **M01.2 (stage start).** -/
theorem stageStart_holds : M01.stageStart (F := F) := by
  intro μ K v k M c'
  unfold PS
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sm1_holds μ M]
  simp only [List.prod_nil, mul_one, add_zero, ← Finset.mul_sum, sum_last_indicator μ]

end CharTwo

/-! ### σ2 coefficients (`maskCoeff`), characteristic-free -/

section Coeff
variable {F : Type} [Field F]

/-- `maskCoeff` on natural-number indices (agrees with `maskCoeff` by `rfl`) -/
def maskCoeffN (μ : ℕ) (θ : Fin μ → F) (m : ℕ) : F :=
  if m + 1 = 2 * μ then 1
  else if m = 0 then (thetaAt θ 0 ^ 2 + thetaAt θ 0) * suffixProd θ 0
  else if m % 2 = 1 then thetaAt θ ((m + 1) / 2) * suffixProd θ ((m + 1) / 2)
  else thetaAt θ (m / 2) ^ 2 * suffixProd θ (m / 2)

theorem maskCoeff_eq_N (μ : ℕ) (θ : Fin μ → F) (i : Fin (2 * μ)) :
    maskCoeff μ θ i = maskCoeffN μ θ i.val := rfl

/-- pairing of `range (2n+2)` as `0`, the pairs `(2j+1, 2j+2)` and the last index `2n+1` -/
theorem sum_range_pairs (f : ℕ → F) (n : ℕ) :
    ∑ m ∈ range (2 * n + 2), f m =
      f 0 + ∑ j ∈ range n, (f (2 * j + 1) + f (2 * j + 2)) + f (2 * n + 1) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring]
    ring

/-- **M01.3 (`σ2` update = `maskCoeff`).** Holds over every field. -/
theorem maskCoeffEq_holds : M01.maskCoeffEq (F := F) := by
  intro μ M θ
  rcases μ with _ | n
  · simp [Mstage, stageTail]
  · -- right-hand side as a range sum over coin indices
    have hR : ∑ i : Fin (2 * (n + 1)), M i * maskCoeff (n + 1) θ i =
        ∑ m ∈ range (2 * n + 2), coin M m * maskCoeffN (n + 1) θ m := by
      rw [show 2 * n + 2 = 2 * (n + 1) by ring,
        ← Fin.sum_univ_eq_sum_range (fun m => coin M m * maskCoeffN (n + 1) θ m)]
      exact Finset.sum_congr rfl fun i _ => by rw [coin_of_lt, maskCoeff_eq_N]
    -- left-hand side as a range sum over mask rounds
    have hL : Mstage (n + 1) M θ = coin M (2 * n + 1) +
        ∑ j ∈ range (n + 1), stageUni (n + 1) M (j + 1) (thetaAt θ j) * suffixProd θ j := by
      unfold Mstage stageTail
      rw [ite_eq_right (Nat.succ_ne_zero n), show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
        ← Fin.sum_univ_eq_sum_range
          (fun j => stageUni (n + 1) M (j + 1) (thetaAt θ j) * suffixProd θ j)]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      simp [thetaAt, j.isLt]
    rw [hR, hL, sum_range_pairs, Finset.sum_range_succ']
    have h0 : stageUni (n + 1) M (0 + 1) (thetaAt θ 0) * suffixProd θ 0 =
        coin M 0 * maskCoeffN (n + 1) θ 0 := by
      simp only [stageUni, maskCoeffN]
      split_ifs <;> first | omega | ring
    have hlast : coin M (2 * n + 1) = coin M (2 * n + 1) * maskCoeffN (n + 1) θ (2 * n + 1) := by
      simp [maskCoeffN, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    have hmid : ∀ j ∈ range n,
        stageUni (n + 1) M (j + 1 + 1) (thetaAt θ (j + 1)) * suffixProd θ (j + 1) =
          coin M (2 * j + 1) * maskCoeffN (n + 1) θ (2 * j + 1) +
            coin M (2 * j + 2) * maskCoeffN (n + 1) θ (2 * j + 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [stageUni, maskCoeffN, show 2 * (j + 1 + 1) - 3 = 2 * j + 1 by omega,
        show 2 * (j + 1 + 1) - 2 = 2 * j + 2 by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
      split_ifs <;> first | omega | contradiction | ring
    rw [Finset.sum_congr rfl hmid, h0, ← hlast]
    ring

end Coeff

/-! ### SM2/SM3 and A1: the transmitted coefficients for every prefix challenge -/

section Observe
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
/-- `Σ_{jj ≤ j}` split with a natural-number `j` -/
theorem sum_prefix_split_nat {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j : ℕ) (hj : j < μ) :
    ∑ jj : Fin μ, (if jj.val < j + 1 then prefixTerm (j + 1) t s jj else 0) =
      t ⟨j, hj⟩ * ∑ jj : Fin μ, (if jj.val < j then
          prefixTerm (j + 1) (Function.update t ⟨j, hj⟩ 1) s jj else 0) + s ⟨j, hj⟩ (t ⟨j, hj⟩) :=
  sum_prefix_split t s ⟨j, hj⟩

omit [CharP F 2] in
theorem getD_append_single (θs : List F) (Y : F) (j : ℕ) (hlen : θs.length = j) (μ : ℕ)
    (hj : j < μ) :
    (fun i : Fin μ => (θs ++ [Y]).getD i.val 0) =
      Function.update (fun i : Fin μ => θs.getD i.val 0) ⟨j, hj⟩ Y := by
  funext i
  simp only [Function.update_apply, Fin.ext_iff, List.getD_eq_getElem?_getD, List.getElem?_append,
    hlen, List.getElem?_singleton]
  split_ifs <;> simp_all <;> omega

omit [CharP F 2] in
/-- coefficient matching for SM2/SM3 with the bound-prefix contribution `C` abstracted -/
theorem sm23_algebra (μ j : ℕ) (hj : j < μ) (M : Fin (2 * μ) → F) (C Y : F) :
    (if j + 1 < μ then 0 else stageTail μ M) + ((Y * C + stageUni μ M (j + 1) Y) +
        (if _h : j + 1 < μ then stageUni μ M (j + 1 + 1) 1 else 0)) =
      (stageObserve μ M ⟨j, hj⟩).1 + (C + (if j = 0 then coin M 0 else coin M (2 * j - 1))) * Y +
        (stageObserve μ M ⟨j, hj⟩).2 * Y ^ 2 := by
  simp only [stageObserve, stageUni, show 2 * (j + 1) - 3 = 2 * j - 1 by omega,
    show 2 * (j + 1) - 2 = 2 * j by omega, show 2 * (j + 1 + 1) - 3 = 2 * j + 1 by omega,
    show 2 * (j + 1 + 1) - 2 = 2 * j + 2 by omega]
  split_ifs <;> first | omega | ring

/-- **M01.4 (SM2/SM3).** For every prefix `θs` of length `j` (every value, zeros included) the
fold-round partial sum is `c0 + c1·Y + c2·Y²` with `(c0, c2) = stageObserve` (challenge-free). -/
theorem sm23_holds : M01.sm23 (F := F) := by
  intro μ j r h M θs hlen
  have hj : j < μ := by omega
  refine ⟨(∑ jj : Fin μ, if jj.val < j then
      prefixTerm (j + 1) (Function.update (fun i : Fin μ => θs.getD i.val 0) ⟨j, hj⟩ 1)
        (fun j y => stageUni μ M (j.val + 1) y) jj else 0) +
      (if j = 0 then coin M 0 else coin M (2 * j - 1)), fun Y => ?_⟩
  rw [stage_partial μ (j + 1) r (by omega) M (θs ++ [Y]), Finset.sum_add_distrib,
    getD_append_single θs Y j hlen μ hj, sum_prefix_split_nat _ _ j hj, Function.update_self,
    Function.update_idem,
    sum_ite_val_eq (j + 1) (fun jj : Fin μ => stageUni μ M (jj.val + 1) 1)]
  exact sm23_algebra μ j hj M _ Y

/-- the cubic front-mask round polynomial `s_j(Y) = Σ_e M_{3j+e} Y^{e+1}` -/
def frontS (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : Fin ℓ → F → F :=
  fun j y => ∑ e : Fin 3, coin M (3 * j.val + e.val) * y ^ (e.val + 1)

omit [CharP F 2] in
theorem frontS_zero (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (j : Fin ℓ) : frontS ℓ M j 0 = 0 := by
  simp [frontS]

/-- **M01.6 (A1).** For every `α` (zeros included) the front round partial sum is
`c0 + c1·Y + c2·Y² + c3·Y³` with `(c0, c2, c3) = frontObserve` (challenge-free). -/
theorem frontA1_holds : M01.frontA1 (F := F) := by
  intro ℓ M α j
  refine ⟨(∑ jj : Fin ℓ, if jj.val < j.val then
      prefixTerm (j.val + 1) (Function.update α j 1) (frontS ℓ M) jj else 0) +
      coin M (3 * j.val), fun Y => ?_⟩
  have hcube := cube_sufMask (V := Fin 2) 0 (fun v => ((v : ℕ) : F)) sum_bitFin2 (j.val + 1)
    (Function.update α j Y) (coin M (3 * ℓ)) (frontS ℓ M) (frontS_zero ℓ M)
  rw [show frontSumAfter (frontMask ℓ M) (Function.update α j Y) (j.val + 1) = _ from hcube,
    Finset.sum_add_distrib, sum_prefix_split_nat _ _ j.val j.isLt, Fin.eta,
    Function.update_self, Function.update_idem,
    sum_ite_val_eq (j.val + 1) (fun jj : Fin ℓ => frontS ℓ M jj 1)]
  simp only [frontObserve, frontS, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    add_zero, zero_add, one_pow, mul_one]
  split_ifs <;> ring

end Observe

/-! ### SM3 / A1 bijections: explicit inverses (characteristic-free, no finiteness) -/

section Inverse
variable {F : Type} [Field F]

open IOPKnowledge.MaskCoordinates

private def pairLayout (n : ℕ) : (Fin (2*n) → F) ≃ (Fin n → F × F) :=
  (blocks 2 n _).trans (Equiv.piCongrRight fun _ => (finTwoArrowEquiv F).trans (Equiv.prodComm _ _))

private def sides (n : ℕ) : (Fin n → F × F) ≃ (Fin n → F) × (Fin n → F) :=
  Equiv.arrowProdEquivProdArrow _ _ _

private def next {n : ℕ} (v : Fin n → F) (j : Fin n) : F :=
  if h : j.val+1 < n then v ⟨j.val+1,h⟩ else 0

private def stageCoordinates (n : ℕ) : (Fin (2*n) → F) ≃ (Fin n → F × F) :=
  (pairLayout n).trans ((sides n).trans ((shear next).trans (sides n).symm))

private theorem stageCoordinates_eq (n : ℕ) (v : Fin (2*n) → F) :
    stageCoordinates n v = stageObserve n v := by
  funext j
  change (blocks 2 n F v j 1 + next (fun i => blocks 2 n F v i 0) j, blocks 2 n F v j 0) = _
  simp only [stageObserve, stageUni, stageTail, next, blocks_apply, coin]
  have hj := j.isLt
  ext <;> split_ifs <;> simp_all <;> first | omega | (congr 1 <;> exact congrArg v (Fin.ext (by omega))) | (exact congrArg v (Fin.ext (by omega))) | (simp_all [Nat.mul_add, Fin.ext_iff] <;> grind)

def stageObsEquiv (n : ℕ) : (Fin (2*n) → F) ≃ (Fin n → F × F) where
  toFun := stageObserve n
  invFun := (stageCoordinates n).symm
  left_inv v := by rw [← stageCoordinates_eq]; exact (stageCoordinates n).left_inv v
  right_inv t := by rw [← stageCoordinates_eq]; exact (stageCoordinates n).right_inv t

private def triple : (Fin 3 → F) ≃ F × F × F where
  toFun f := (f 2, f 0, f 1)
  invFun t := ![t.2.1, t.2.2, t.1]
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

private def frontLayout (n : ℕ) : (Fin (3*n+1) → F) ≃ F × (Fin n → F × F × F) :=
  (Fin.consEquiv (fun _ => F)).symm.trans ((Equiv.refl F).prodCongr
    ((blocks 3 n F).trans (Equiv.piCongrRight fun _ => triple)))

private def frontSides (n : ℕ) : (F × (Fin n → F × F × F)) ≃
    (F × (Fin n → F)) × (Fin n → F × F) where
  toFun t := ((t.1,fun j => (t.2 j).1), fun j => (t.2 j).2)
  invFun t := (t.1.1, fun j => (t.1.2 j, t.2 j))
  left_inv _ := rfl
  right_inv _ := rfl

private def frontShift {n : ℕ} (v : Fin n → F × F) : F × (Fin n → F) :=
  let sum := fun j => (v j).1 + (v j).2
  (if h : 0 < n then sum ⟨0,h⟩ else 0, next sum)

private def frontCoordinates (n : ℕ) : (Fin (3*n+1) → F) ≃ F × (Fin n → F × F × F) :=
  (frontLayout n).trans ((frontSides n).trans ((shear frontShift).trans (frontSides n).symm))

def frontObs (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : F × (Fin ℓ → F × F × F) :=
  (frontObsMu ℓ M, frontObserve ℓ M)

private theorem frontCoordinates_eq (n : ℕ) (v : Fin (3*n+1) → F) :
    frontCoordinates n v = frontObs n v := by
  let tail := fun i : Fin (3*n) => v i.succ
  let cols := blocks 3 n F tail
  change (v 0 + (if h : 0 < n then cols ⟨0,h⟩ 0 + cols ⟨0,h⟩ 1 else 0),
    fun j => (cols j 2 + next (fun i => cols i 0 + cols i 1) j, cols j 0, cols j 1)) = _
  apply Prod.ext
  · simp only [frontObs, frontObsMu, cols, tail, blocks_apply, coin]
    split_ifs <;> simp_all [add_assoc] <;> omega
  · funext j
    have hj := j.isLt
    simp only [cols, tail, blocks_apply, next, frontObs, frontObserve, coin]
    ext <;> split_ifs <;> simp_all [add_assoc] <;> first | omega | (congr 1 <;> exact congrArg v (Fin.ext (by omega))) | (exact congrArg v (Fin.ext (by omega))) | (simp_all [Nat.mul_add, Fin.ext_iff] <;> grind)

theorem frontObs_injective (ℓ : ℕ) (_h : 1 ≤ ℓ) : Function.Injective (frontObs (F := F) ℓ) :=
  fun _ _ h => (frontCoordinates ℓ).injective (by simpa only [frontCoordinates_eq] using h)

end Inverse

end Zook.Char2.Capstone.M01
