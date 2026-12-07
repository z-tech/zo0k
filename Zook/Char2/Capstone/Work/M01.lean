import IOPKnowledge.MaskCoordinates
import Zook.Char2.Capstone.TargetsRev2
import LinearCodes.SuffixMask

/-! # M01: mask algebra and observation inverses (SM1–SM3, σ2, A1), every characteristic

Proves the components of the frozen card target `G06R2.M01.Target`
(Zook.Char2/Capstone/TargetsRev2.lean) that the capstone uses, over every field:
`sm1_holds`, `stageStart_holds`, `maskCoeffEq_holds`, `sm23_holds`, `frontA1_holds`, and the
observation inverses `stageObsEquiv`, `frontObs_injective`.

Each mask round polynomial is written in the compressed form of a sumcheck message: its
transmitted coefficients `c0, c2(, c3)` are coins, and its linear coefficient is fixed by its sum
over `{0, 1}` (`maskBasis`). Stage-mask round polynomials sum to zero, and the stage mask adds
`µ̃·X_1⋯X_μ` with a free coin `µ̃`, so the stage mask sums to `µ̃` over the cube (SM1) in every
characteristic (spec §3.3: `µ̃` is sent); the front mask's round-0 polynomial carries the
free sum coin `µ̃`, every other round sums to zero. The cube sums use
`LinearCodes.SuffixMask.cube_sufMask_gen` (z-lean `LinearCodes.SuffixMask`), which needs no
characteristic premise. The transmitted coefficients are the coins themselves, so the observation
maps are coordinate permutations.
-/

namespace Zook.Char2.Capstone.M01.Generic
export LinearCodes.SuffixMask (
  sufProd sufMask cubePt prefixTerm
  prod_selector ind_eq_prod prefixTerm_congr prefixTerm_last
  prefixTerm_lin sum_prefix_split sum_ite_val_eq cube_sufMask_gen sum_pow2_bits)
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

theorem coin_of_lt {k : ℕ} (M : Fin k → F) (i : Fin k) : coin M i.val = M i := by
  simp [coin, i.isLt]

theorem maskBasis_sum (e : ℕ) : maskBasis e (0 : F) + maskBasis e 1 = 0 := by
  unfold maskBasis; split_ifs <;> ring

theorem stageUni_sum (μ : ℕ) (M : Fin (2 * μ + 1) → F) (j : ℕ) :
    stageUni μ M j 0 + stageUni μ M j 1 = 0 := by
  simp only [stageUni, maskBasis]; norm_num

theorem frontUni_sum (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (j : ℕ) :
    frontUni ℓ M j 0 + frontUni ℓ M j 1 = if j = 0 then coin M (3 * ℓ) else 0 := by
  simp only [frontUni, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, maskBasis]
  split_ifs <;> norm_num <;> ring

theorem Mstage_eq (μ : ℕ) (M : Fin (2 * μ + 1) → F) (X : Fin μ → F) :
    Mstage μ M X = sufMask 0 (fun j y => stageUni μ M (j.val + 1) y) X + coin M (2 * μ) * ∏ j, X j := by
  simp only [Mstage, sufMask, zero_add]; rfl

/-- the cube sum of `X_1⋯X_μ` with a bound prefix: only the all-ones tail contributes -/
theorem cube_prod (μ k r : ℕ) (h : k + r = μ) (θs : List F) :
    ∑ b : Fin (2 ^ r), ∏ i, stageX μ k r θs b i =
      ∏ i : Fin μ, (if i.val < k then θs.getD i.val 0 else 1) := by
  simp_rw [stageX_eq]
  refine (sum_pow2_bits k r μ h (fun c => ∏ i, cubePt k (fun i : Fin μ => θs.getD i.val 0) bitB c i)).trans ?_
  have step : ∀ c : Fin μ → Bool, (if ∀ i : Fin μ, i.val < k → c i = false then
      ∏ i, cubePt k (fun i : Fin μ => θs.getD i.val 0) (bitB (F := F)) c i else 0) =
      ∏ i, ((if i.val < k then (if c i = false then (1 : F) else 0) else 1) *
        (if i.val < k then θs.getD i.val 0 else bitB (c i))) := by
    intro c
    rw [Finset.prod_mul_distrib, ← ind_eq_prod k false c, boole_mul]; rfl
  rw [Finset.sum_congr rfl fun c _ => step c, ← Fintype.prod_sum (fun (i : Fin μ) (v : Bool) =>
    (if i.val < k then (if v = false then (1 : F) else 0) else 1) *
      (if i.val < k then θs.getD i.val 0 else bitB v))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val < k <;> simp [hi, bitB]

theorem frontMask_eq (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) :
    frontMask ℓ M = sufMask 0 (fun j y => frontUni ℓ M j.val y) := by
  funext X; simp only [frontMask, sufMask, zero_add]; rfl

/-- **Partial stage sum** (closed form, every characteristic). After `k` folds with challenges
`θs` and `r = μ − k` cube bits left, the stage mask sums (over the frozen `stageX` big-endian
cube) to the bound-prefix summands plus `µ̃·θ_1⋯θ_k`, for EVERY coin vector `M` and EVERY challenge list `θs`
(zeros included). -/
theorem stage_partial (μ k r : ℕ) (h : k + r = μ) (M : Fin (2 * μ + 1) → F) (θs : List F) :
    ∑ b : Fin (2 ^ r), Mstage μ M (stageX μ k r θs b) =
      ∑ jj : Fin μ, (if jj.val < k then
            prefixTerm k (fun i => θs.getD i.val 0) (fun j y => stageUni μ M (j.val + 1) y) jj
          else 0) + coin M (2 * μ) * ∏ i : Fin μ, (if i.val < k then θs.getD i.val 0 else 1) := by
  simp_rw [Mstage_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, cube_prod μ k r h θs]
  congr 1
  simp_rw [stageX_eq]
  exact (sum_pow2_bits k r μ h (fun c => sufMask 0 (fun j y => stageUni μ M (j.val + 1) y)
      (cubePt k (fun i => θs.getD i.val 0) bitB c))).trans
    ((cube_sufMask_gen false bitB sum_bitB k (fun i => θs.getD i.val 0)
      (fun j y => stageUni μ M (j.val + 1) y) (fun jj _ => stageUni_sum μ M _)).trans
      (by simp only [stageUni_sum, ite_self, add_zero]))

/-- **M01.1 (SM1).** -/
theorem sm1_holds : M01.sm1 (F := F) := by
  intro μ M
  rw [stage_partial μ 0 μ (Nat.zero_add μ) M []]
  simp [stageObsMu]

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
  ring

end Bridge

/-! ### σ2 coefficients (`maskCoeff`) -/

section Coeff
variable {F : Type} [Field F]

theorem sum_range_pairs (f : ℕ → F) (n : ℕ) :
    ∑ m ∈ range (2 * n), f m = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- **M01.3 (`σ2` update = `maskCoeff`).** -/
theorem maskCoeffEq_holds : M01.maskCoeffEq (F := F) := by
  intro μ M θ
  have hR : ∑ i : Fin (2 * μ + 1), M i * maskCoeff μ θ i =
      (∑ m ∈ range (2 * μ), coin M m * (maskBasis (m % 2) (thetaAt θ (m / 2)) * suffixProd θ (m / 2)))
        + coin M (2 * μ) * ∏ j, θ j := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← coin_of_lt M (Fin.castSucc i)]
      simp only [maskCoeff, Fin.coe_castSucc]
      rw [if_neg (show i.val ≠ 2 * μ by omega)]
    · rw [← coin_of_lt M (Fin.last _)]
      simp [maskCoeff]
  have hL : Mstage μ M θ =
      (∑ j ∈ range μ, stageUni μ M (j + 1) (thetaAt θ j) * suffixProd θ j) + coin M (2 * μ) * ∏ j, θ j := by
    unfold Mstage
    rw [← Fin.sum_univ_eq_sum_range (fun j => stageUni μ M (j + 1) (thetaAt θ j) * suffixProd θ j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [thetaAt, j.isLt]
  rw [hR, hL, sum_range_pairs]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [stageUni, show 2 * (j + 1) - 2 = 2 * j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    Nat.mul_mod_right, show (2 * j + 1) % 2 = 1 by omega, show 2 * j / 2 = j by omega,
    show (2 * j + 1) / 2 = j by omega]
  ring

end Coeff

/-! ### SM2/SM3 and A1: the transmitted coefficients for every prefix challenge -/

section Observe
variable {F : Type} [Field F]

/-- `Σ_{jj ≤ j}` split with a natural-number `j` -/
theorem sum_prefix_split_nat {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j : ℕ) (hj : j < μ) :
    ∑ jj : Fin μ, (if jj.val < j + 1 then prefixTerm (j + 1) t s jj else 0) =
      t ⟨j, hj⟩ * ∑ jj : Fin μ, (if jj.val < j then
          prefixTerm (j + 1) (Function.update t ⟨j, hj⟩ 1) s jj else 0) + s ⟨j, hj⟩ (t ⟨j, hj⟩) :=
  sum_prefix_split t s ⟨j, hj⟩

theorem getD_append_single (θs : List F) (Y : F) (j : ℕ) (hlen : θs.length = j) (μ : ℕ)
    (hj : j < μ) :
    (fun i : Fin μ => (θs ++ [Y]).getD i.val 0) =
      Function.update (fun i : Fin μ => θs.getD i.val 0) ⟨j, hj⟩ Y := by
  funext i
  simp only [Function.update_apply, Fin.ext_iff, List.getD_eq_getElem?_getD, List.getElem?_append,
    hlen, List.getElem?_singleton]
  split_ifs <;> simp_all <;> omega

/-- **M01.4 (SM2/SM3).** For every prefix `θs` of length `j` (every value, zeros included) the
fold-round partial sum is `c0 + c1·Y + c2·Y²` with `(c0, c2) = stageObserve` (challenge-free). -/
theorem sm23_holds : M01.sm23 (F := F) := by
  intro μ j r h M θs hlen
  have hj : j < μ := by omega
  refine ⟨(∑ jj : Fin μ, if jj.val < j then
      prefixTerm (j + 1) (Function.update (fun i : Fin μ => θs.getD i.val 0) ⟨j, hj⟩ 1)
        (fun j y => stageUni μ M (j.val + 1) y) jj else 0) -
      2 * coin M (2 * j) - coin M (2 * j + 1) +
      coin M (2 * μ) * ∏ i : Fin μ, (if i.val < j then θs.getD i.val 0 else 1), fun Y => ?_⟩
  have hget : ∀ i : ℕ, i < j → (θs ++ [Y]).getD i 0 = θs.getD i 0 := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hi)]
  have hgetj : (θs ++ [Y]).getD j 0 = Y := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hlen]
  have hprod : ∏ i : Fin μ, (if i.val < j + 1 then (θs ++ [Y]).getD i.val 0 else 1) =
      Y * ∏ i : Fin μ, (if i.val < j then θs.getD i.val 0 else 1) := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨j, hj⟩ : Fin μ)),
      ← Finset.mul_prod_erase univ (fun i : Fin μ => if i.val < j then θs.getD i.val 0 else 1)
        (mem_univ (⟨j, hj⟩ : Fin μ))]
    simp only [show j < j + 1 by omega, lt_irrefl, if_true, if_false, hgetj, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i.val ≠ j := fun e => (Finset.ne_of_mem_erase hi) (Fin.ext e)
    by_cases hij : i.val < j
    · rw [if_pos (by omega), if_pos hij, hget _ hij]
    · rw [if_neg (by omega), if_neg hij]
  rw [stage_partial μ (j + 1) r (by omega) M (θs ++ [Y]), hprod,
    getD_append_single θs Y j hlen μ hj, sum_prefix_split_nat _ _ j hj, Function.update_self,
    Function.update_idem]
  simp only [stageObserve, stageUni, maskBasis, show 2 * (j + 1) - 2 = 2 * j by omega,
    show 2 * (j + 1) - 1 = 2 * j + 1 by omega, ite_true, one_ne_zero, ite_false]
  ring

/-- **M01.6 (A1).** For every `α` (zeros included) the front round partial sum is
`c0 + c1·Y + c2·Y² + c3·Y³` with `(c0, c2, c3) = frontObserve` (challenge-free). -/
theorem frontA1_holds : M01.frontA1 (F := F) := by
  intro ℓ M α j
  refine ⟨(∑ jj : Fin ℓ, if jj.val < j.val then
      prefixTerm (j.val + 1) (Function.update α j 1) (fun j y => frontUni ℓ M j.val y) jj else 0) -
      2 * coin M (3 * j.val) - coin M (3 * j.val + 1) - coin M (3 * j.val + 2) +
      (if j.val = 0 then coin M (3 * ℓ) else 0), fun Y => ?_⟩
  have hcube := cube_sufMask_gen (V := Fin 2) 0 (fun v => ((v : ℕ) : F)) sum_bitFin2 (j.val + 1)
    (Function.update α j Y) (fun j y => frontUni ℓ M j.val y)
    (fun jj hjj => by rw [frontUni_sum, ite_eq_right (by omega)])
  rw [frontMask_eq, show frontSumAfter (sufMask 0 (fun j y => frontUni ℓ M j.val y))
      (Function.update α j Y) (j.val + 1) = _ from hcube,
    Finset.sum_add_distrib, sum_prefix_split_nat _ _ j.val j.isLt, Fin.eta,
    Function.update_self, Function.update_idem,
    sum_ite_val_eq (j.val + 1) (fun jj : Fin ℓ => frontUni ℓ M jj.val 0 + frontUni ℓ M jj.val 1)]
  have hz : (if h : j.val + 1 < ℓ then frontUni ℓ M (j.val + 1) 0 + frontUni ℓ M (j.val + 1) 1
      else (0 : F)) = 0 := by
    split_ifs
    · rw [frontUni_sum, ite_eq_right (by omega)]
    · rfl
  simp only [hz, add_zero]
  simp only [frontObserve, frontUni, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    maskBasis, add_zero, one_ne_zero, ite_false, ite_true, show (2 : ℕ) ≠ 0 by omega]
  split_ifs <;> ring

end Observe

/-! ### SM3 / A1 bijections: the observations are the coins -/

section Inverse
variable {F : Type} [Field F]

def stageObsEquiv (n : ℕ) : (Fin (2 * n + 1) → F) ≃ F × (Fin n → F × F) where
  toFun := stageObsVec n
  invFun t i := if h : i.val < 2 * n then
      (if i.val % 2 = 0 then (t.2 ⟨i.val / 2, by omega⟩).1 else (t.2 ⟨i.val / 2, by omega⟩).2)
    else t.1
  left_inv v := by
    funext i
    simp only [stageObsVec, stageObsMu, stageObserve, coin]
    split_ifs with h0 h1 h2 h3 <;> first | omega | exact congrArg v (Fin.ext (by simp; omega))
  right_inv t := by
    obtain ⟨m, f⟩ := t
    refine Prod.ext (by simp [stageObsVec, stageObsMu, coin]) (funext fun j => ?_)
    have h1 : 2 * j.val < 2 * n := by omega
    have h2 : 2 * j.val + 1 < 2 * n := by omega
    simp [stageObsVec, stageObserve, coin, h1, h2, show 2 * j.val + 1 < 2 * n + 1 by omega,
      Nat.add_mod, show (2 * j.val + 1) / 2 = j.val by omega]

/-- **M01.5 (SM3).** -/
theorem sm3Bij_holds : M01.sm3Bij (F := F) := fun μ => (stageObsEquiv μ).bijective

def frontObs (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : F × (Fin ℓ → F × F × F) :=
  (frontObsMu ℓ M, frontObserve ℓ M)

theorem frontObs_injective (ℓ : ℕ) (_h : 1 ≤ ℓ) : Function.Injective (frontObs (F := F) ℓ) := by
  intro M M' h
  simp only [frontObs, Prod.mk.injEq] at h
  obtain ⟨hmu, hob⟩ := h
  have hc : ∀ i, i < 3 * ℓ + 1 → coin M i = coin M' i := by
    intro i hi
    by_cases hlt : i < 3 * ℓ
    · have := congrFun hob ⟨i / 3, by omega⟩
      simp only [frontObserve, Prod.mk.injEq] at this
      obtain ⟨h0, h1, h2⟩ := this
      rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with e | e | e
      · rwa [show 3 * (i / 3) = i by omega] at h0
      · rwa [show 3 * (i / 3) + 1 = i by omega] at h1
      · rwa [show 3 * (i / 3) + 2 = i by omega] at h2
    · rw [show i = 3 * ℓ by omega]; exact hmu
  funext i
  simpa [coin, i.isLt] using hc i.val i.isLt

end Inverse

end Zook.Char2.Capstone.M01
