import Zook.Char2.Capstone.TargetsRev2

/-! # M01: characteristic-two mask algebra and observation inverses (SM1–SM3, σ2, A1)

Closes the frozen card target `G06R2.M01.Target` (Zook.Char2/Capstone/TargetsRev2.lean) for every
field of characteristic two: `Zook.Char2.Capstone.M01.target`.

Two layers.

1. `Zook.Char2.Capstone.M01.Generic` (Mathlib only; verbatim copy of the staged z-lean file
   `LinearCodes/Algebraic/SuffixMaskCube.lean`, namespace `LinearCodes.SuffixMask` renamed).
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
   * `maskCoeffEq`, `sm3Bij`, `frontBij` hold over EVERY field (no characteristic premise);
     the bijections come with EXPLICIT inverses (`stageObsInv`, `frontObsInv`) and equivalences
     (`stageObsEquiv : F^{2μ} ≃ (F×F)^μ`, `frontObsEquiv : F^{3ℓ+1} ≃ F × (F³)^ℓ`, `ℓ ≥ 1`), so the
     full observation has rank `2μ` (resp. `3ℓ+1`): every mask coordinate is independent and the
     whole coin vector is a bijective image of the transmitted coefficients.

`G06R2.M01.Target` elaborates as `{F : Type} → [Field F] → Prop`: the section's `[CharP F 2]` is
NOT captured by the definition. Characteristic two is therefore a premise of `target`; it is
necessary (SM1 fails over `ZMod 3`, see `evidence/M01/FrozenCheck.lean`).
-/

namespace Zook.Char2.Capstone.M01.Generic

open Finset
open scoped BigOperators

section Cube
variable {F : Type*} [CommRing F]

/-- `∏_{l > j} X_l` -/
def sufProd {μ : ℕ} (X : Fin μ → F) (j : ℕ) : F :=
  ∏ l ∈ univ.filter (fun l : Fin μ => j < l.val), X l

/-- suffix-selector polynomial `tail + Σ_j s_j(X_j) · ∏_{l>j} X_l` -/
def sufMask {μ : ℕ} (tail : F) (s : Fin μ → F → F) (X : Fin μ → F) : F :=
  tail + ∑ j : Fin μ, s j (X j) * sufProd X j

/-- cube point: prefix values `t` on coordinates `< k`, `bit (c i)` on the others -/
def cubePt {V : Type*} {μ : ℕ} (k : ℕ) (t : Fin μ → F) (bit : V → F) (c : Fin μ → V) :
    Fin μ → F :=
  fun i => if i.val < k then t i else bit (c i)

/-- the `jj`-th summand evaluated on a bound prefix `t` of length `k` (product form) -/
def prefixTerm {μ : ℕ} (k : ℕ) (t : Fin μ → F) (s : Fin μ → F → F) (jj : Fin μ) : F :=
  ∏ i : Fin μ,
    if i.val < k then (if i = jj then s jj (t i) else if jj.val < i.val then t i else 1) else 1

/-- product form of `g(X_jj) · ∏_{l > jj} X_l` -/
theorem prod_selector {μ : ℕ} (g : F → F) (X : Fin μ → F) (jj : Fin μ) :
    ∏ i : Fin μ, (if i = jj then g (X i) else if jj.val < i.val then X i else 1) =
      g (X jj) * sufProd X jj := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ jj), sufProd, Finset.prod_filter,
    ← Finset.mul_prod_erase univ (fun l : Fin μ => if jj.val < l.val then X l else 1) (mem_univ jj)]
  simp only [ite_true, lt_irrefl, ite_false, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi)]

/-- prefix indicator as a product of per-coordinate indicators -/
theorem ind_eq_prod {V : Type*} [DecidableEq V] {μ : ℕ} (k : ℕ) (v0 : V) (c : Fin μ → V) :
    (if ∀ i : Fin μ, i.val < k → c i = v0 then (1 : F) else 0) =
      ∏ i : Fin μ, if i.val < k then (if c i = v0 then (1 : F) else 0) else 1 := by
  split_ifs with h
  · refine (Finset.prod_eq_one fun i _ => ?_).symm
    by_cases hi : i.val < k
    · simp [hi, h i hi]
    · simp [hi]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi, hne])).symm

theorem prefixTerm_congr {μ : ℕ} (k : ℕ) (t t' : Fin μ → F) (s : Fin μ → F → F) (jj : Fin μ)
    (h : ∀ i : Fin μ, i.val < k → t i = t' i) : prefixTerm k t s jj = prefixTerm k t' s jj := by
  unfold prefixTerm
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val < k
  · simp only [hi, ite_true, h i hi]
  · simp only [hi, ite_false]

/-- the last prefix coordinate's own summand: `s_j(t_j)` -/
theorem prefixTerm_last {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j : Fin μ) :
    prefixTerm (j.val + 1) t s j = s j (t j) := by
  unfold prefixTerm
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val < j.val + 1
    · simp only [hi, ite_true, hij, ite_false]
      rw [ite_eq_right (by omega)]
    · simp only [hi, ite_false]
  · intro h; exact absurd (mem_univ j) h

/-- an earlier summand is linear in the last bound coordinate `t_j` -/
theorem prefixTerm_lin {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j jj : Fin μ)
    (h : jj.val < j.val) :
    prefixTerm (j.val + 1) t s jj = t j * prefixTerm (j.val + 1) (Function.update t j 1) s jj := by
  unfold prefixTerm
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  have hjj : j ≠ jj := fun e => by rw [e] at h; exact lt_irrefl _ h
  simp only [Nat.lt_succ_self, ite_true, hjj, ite_false, h, Function.update_self, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- split of the prefix sum: `Σ_{jj ≤ j} = t_j · Σ_{jj < j} (…)[t_j := 1] + s_j(t_j)` -/
theorem sum_prefix_split {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j : Fin μ) :
    ∑ jj : Fin μ, (if jj.val < j.val + 1 then prefixTerm (j.val + 1) t s jj else 0) =
      t j * ∑ jj : Fin μ, (if jj.val < j.val then
          prefixTerm (j.val + 1) (Function.update t j 1) s jj else 0) + s j (t j) := by
  have hpt : ∀ jj : Fin μ, (if jj.val < j.val + 1 then prefixTerm (j.val + 1) t s jj else 0) =
      t j * (if jj.val < j.val then prefixTerm (j.val + 1) (Function.update t j 1) s jj else 0) +
        (if jj = j then s j (t j) else 0) := by
    intro jj
    by_cases hlt : jj.val < j.val
    · have hne : jj ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right hne, add_zero, prefixTerm_lin t s j jj hlt]
    · by_cases heq : jj = j
      · subst heq
        rw [ite_eq_left (by omega), ite_eq_right hlt, ite_eq_left rfl, mul_zero, zero_add, prefixTerm_last]
      · have : ¬ jj.val < j.val + 1 := fun h' => heq (Fin.ext (by omega))
        rw [ite_eq_right this, ite_eq_right hlt, ite_eq_right heq, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun jj _ => hpt jj, Finset.sum_add_distrib, Finset.mul_sum,
    Fintype.sum_ite_eq']

/-- the indicator of a value-index -/
theorem sum_ite_val_eq {M : Type*} [AddCommMonoid M] {μ : ℕ} (k : ℕ) (g : Fin μ → M) :
    ∑ jj : Fin μ, (if jj.val = k then g jj else 0) = if h : k < μ then g ⟨k, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro e; exact hb (Fin.ext e)
    · intro h'; exact absurd (mem_univ _) h'
  · refine Finset.sum_eq_zero fun jj _ => ?_
    rw [ite_eq_right]
    intro e; exact h (e ▸ jj.isLt)

variable [CharP F 2]

/-- cube sum of the prefix indicator (the `tail` summand) -/
theorem cube_ind {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then (1 : F) else 0) =
      if k < μ then 0 else 1 := by
  simp_rw [ind_eq_prod k v0]
  rw [← Fintype.prod_sum (fun (i : Fin μ) (v : V) =>
    if i.val < k then (if v = v0 then (1 : F) else 0) else 1)]
  have hfac : ∀ i : Fin μ, (∑ v : V, if i.val < k then (if v = v0 then (1 : F) else 0) else 1) =
      if i.val < k then 1 else 0 := by
    intro i
    by_cases hi : i.val < k
    · simp [hi]
    · simp only [hi, ite_false]
      have := hbit (fun _ => (1 : F))
      rw [this, CharTwo.add_self_eq_zero]
  simp_rw [hfac]
  split_ifs with hk
  · exact Finset.prod_eq_zero (mem_univ ⟨k, hk⟩) (by simp)
  · exact Finset.prod_eq_one fun i _ => by rw [ite_eq_left (by omega)]

/-- **Cube sum of one suffix-selector summand** with a bound prefix of length `k`. -/
theorem cube_term {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) (t : Fin μ → F)
    (s : Fin μ → F → F) (jj : Fin μ) (hs : s jj 0 = 0) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
        s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) =
      (if jj.val < k then prefixTerm k t s jj else 0) + (if jj.val = k then s jj 1 else 0) := by
  -- per-coordinate factors
  set φ : (i : Fin μ) → V → F := fun i v =>
    (if i.val < k then (if v = v0 then (1 : F) else 0) else 1) *
      (if i = jj then s jj (if i.val < k then t i else bit v)
        else if jj.val < i.val then (if i.val < k then t i else bit v) else 1) with hφ
  have step1 : ∀ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
      s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) = ∏ i, φ i (c i) := by
    intro c
    rw [← prod_selector, ← boole_mul, ind_eq_prod k v0, ← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun c _ => step1 c, ← Fintype.prod_sum φ]
  have hfac : ∀ i : Fin μ, ∑ v : V, φ i v =
      if i.val < k then (if i = jj then s jj (t i) else if jj.val < i.val then t i else 1)
      else (if i = jj then s jj 1 else if jj.val < i.val then 1 else 0) := by
    intro i
    by_cases hi : i.val < k
    · simp only [hφ, hi, ite_true, boole_mul]
      rw [Fintype.sum_ite_eq']
    · simp only [hφ, hi, ite_false, one_mul]
      rw [hbit (fun y => if i = jj then s jj y else if jj.val < i.val then y else 1)]
      by_cases hij : i = jj
      · simp [hij, hs]
      · by_cases hlt : jj.val < i.val
        · simp [hij, hlt]
        · simp only [hij, hlt, ite_false]
          exact CharTwo.add_self_eq_zero 1
  simp_rw [hfac]
  rcases lt_trichotomy jj.val k with hjk | hjk | hjk
  · rw [ite_eq_left hjk, ite_eq_right (by omega), add_zero]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ite_true]
    · have hne : i ≠ jj := fun e => hi (e ▸ hjk)
      simp only [hi, ite_false, hne, show jj.val < i.val by omega, ite_true]
  · rw [ite_eq_right (by omega), ite_eq_left hjk, zero_add, Finset.prod_eq_single jj]
    · simp [hjk]
    · intro i _ hij
      have hv : i.val ≠ jj.val := fun h => hij (Fin.ext h)
      by_cases hi : i.val < k
      · simp only [hi, ite_true, hij, ite_false]
        rw [ite_eq_right (by omega)]
      · simp only [hi, ite_false, hij]
        rw [ite_eq_left (by omega)]
    · intro h; exact absurd (mem_univ jj) h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    have hk : k < μ := lt_trans hjk jj.isLt
    refine Finset.prod_eq_zero (mem_univ ⟨k, hk⟩) ?_
    have hne : (⟨k, hk⟩ : Fin μ) ≠ jj := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp only [lt_irrefl, ite_false, hne]
    rw [ite_eq_right (by simp; omega)]

/-- **Closed form of the partial cube sum of a suffix-selector mask** (characteristic two):
the prefix of length `k` is bound to `t`, the remaining coordinates range over the cube. -/
theorem cube_sufMask {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) (t : Fin μ → F)
    (tail : F) (s : Fin μ → F → F) (hs : ∀ j, s j 0 = 0) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
        sufMask tail s (cubePt k t bit c) else 0) =
      (if k < μ then 0 else tail) +
        ∑ jj : Fin μ, ((if jj.val < k then prefixTerm k t s jj else 0) +
          (if jj.val = k then s jj 1 else 0)) := by
  have hsplit : ∀ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
      sufMask tail s (cubePt k t bit c) else 0) =
      (if ∀ i : Fin μ, i.val < k → c i = v0 then (1 : F) else 0) * tail +
        ∑ jj : Fin μ, (if ∀ i : Fin μ, i.val < k → c i = v0 then
          s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) := by
    intro c
    unfold sufMask
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_add_distrib, ← Finset.sum_mul,
    cube_ind v0 bit hbit k, Finset.sum_comm]
  congr 1
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun jj _ => cube_term v0 bit hbit k t s jj (hs jj)

end Cube

/-! ## Big-endian bit reindexing of `Fin (2^r)` -/

/-- `Fin (2^r)`, read big-endian into coordinates `k, …, k+r−1`, is the prefix-`false` cube. -/
theorem sum_pow2_bits {M : Type*} [AddCommMonoid M] (k r μ : ℕ) (h : k + r = μ)
    (g : (Fin μ → Bool) → M) :
    ∑ b : Fin (2 ^ r), g (fun i => if i.val < k then false else b.val.testBit (k + r - 1 - i.val)) =
      ∑ c : Fin μ → Bool, if ∀ i : Fin μ, i.val < k → c i = false then g c else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun b _ => fun i : Fin μ => if i.val < k then false else b.val.testBit (k + r - 1 - i.val))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp [hi]
  · intro b₁ _ b₂ _ heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < r
    · have := congrFun heq ⟨k + r - 1 - n, by omega⟩
      simp only at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      have e : k + r - 1 - (k + r - 1 - n) = n := by omega
      rwa [e] at this
    · have hle : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b₁.isLt hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b₂.isLt hle)]
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    let d : Fin r → Fin 2 := fun m => if c ⟨k + r - 1 - m.val, by omega⟩ then 1 else 0
    refine ⟨finFunctionFinEquiv d, mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < k
    · simp [hi, hc i hi]
    · simp only [hi, ite_false]
      have hm : k + r - 1 - i.val < r := by omega
      have hval := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv d) ⟨k + r - 1 - i.val, hm⟩
      rw [Equiv.symm_apply_apply] at hval
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hval]
      have e : (⟨k + r - 1 - (k + r - 1 - i.val), by omega⟩ : Fin μ) = i := Fin.ext (by simp; omega)
      simp only [d, e]
      cases c i <;> simp

end Zook.Char2.Capstone.M01.Generic

/-! ## The Zook.Char2 instantiation (frozen `Zook.Char2.Bsm2` / `G06R2` definitions) -/

namespace Zook.Char2.Capstone.M01

open Finset Zook.Char2.Bsm2 G06R2 _root_.Zook.Char2.Capstone.M01.Generic
open scoped BigOperators

section Bridge
variable {F : Type} [Field F]

/-- `Mstage` is the suffix-selector mask with `s_j = stageUni (j+1)` and `tail = stageTail`. -/
theorem Mstage_eq_sufMask (μ : ℕ) (M : Fin (2 * μ) → F) (X : Fin μ → F) :
    Mstage μ M X = sufMask (stageTail μ M) (fun j y => stageUni μ M (j.val + 1) y) X := rfl

/-- `frontMask` is the suffix-selector mask with cubic `s_j` and `tail = coin M (3ℓ)`. -/
theorem frontMask_eq_sufMask (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) (X : Fin ℓ → F) :
    frontMask ℓ M X = sufMask (coin M (3 * ℓ))
      (fun j y => ∑ e : Fin 3, coin M (3 * j.val + e.val) * y ^ (e.val + 1)) X := rfl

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
  rw [Fintype.sum_bool]
  simp only [bitB, ite_true, Bool.false_eq_true, ite_false]
  exact add_comm _ _

theorem sum_bitFin2 (f : F → F) : ∑ v : Fin 2, f ((v : ℕ) : F) = f 0 + f 1 := by
  simp [Fin.sum_univ_two]

theorem stageUni_zero (μ : ℕ) (M : Fin (2 * μ) → F) (j : ℕ) : stageUni μ M j 0 = 0 := by
  unfold stageUni
  split_ifs <;> simp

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
  simp only [stageUni, ite_true, one_pow]
  rw [CharTwo.add_self_eq_zero, mul_zero]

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
  rw [Finset.sum_eq_single ⟨2 ^ μ - 1, by omega⟩]
  · exact ite_eq_left (show 2 ^ μ - 1 + 1 = 2 ^ μ by omega)
  · intro b _ hb
    refine ite_eq_right fun e => hb (Fin.ext ?_)
    show b.val = 2 ^ μ - 1
    omega
  · intro h'; exact absurd (mem_univ _) h'

/-- **M01.2 (stage start).** -/
theorem stageStart_holds : M01.stageStart (F := F) := by
  intro μ K v k M c'
  unfold PS
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sm1_holds μ M]
  simp only [List.prod_nil, mul_one, add_zero]
  rw [← Finset.mul_sum, sum_last_indicator μ, mul_one]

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
      simp only [stageUni, maskCoeffN, zero_add, ite_true]
      rw [ite_eq_right (by omega)]
      ring
    have hlast : coin M (2 * n + 1) = coin M (2 * n + 1) * maskCoeffN (n + 1) θ (2 * n + 1) := by
      simp only [maskCoeffN]
      rw [ite_eq_left (by ring), mul_one]
    have hmid : ∀ j ∈ range n,
        stageUni (n + 1) M (j + 1 + 1) (thetaAt θ (j + 1)) * suffixProd θ (j + 1) =
          coin M (2 * j + 1) * maskCoeffN (n + 1) θ (2 * j + 1) +
            coin M (2 * j + 2) * maskCoeffN (n + 1) θ (2 * j + 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have c1 : ¬ (j + 1 + 1 = 1) := by omega
      have c2 : ¬ (2 * j + 1 + 1 = 2 * (n + 1)) := by omega
      have c3 : ¬ (2 * j + 1 = 0) := by omega
      have c4 : (2 * j + 1) % 2 = 1 := by omega
      have c5 : ¬ (2 * j + 2 + 1 = 2 * (n + 1)) := by omega
      have c6 : ¬ (2 * j + 2 = 0) := by omega
      have c7 : ¬ ((2 * j + 2) % 2 = 1) := by omega
      simp only [stageUni, maskCoeffN]
      rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4, ite_eq_right c5,
        ite_eq_right c6, ite_eq_right c7, show 2 * (j + 1 + 1) - 3 = 2 * j + 1 by omega,
        show 2 * (j + 1 + 1) - 2 = 2 * j + 2 by omega]
      simp only [show (2 * j + 1 + 1) / 2 = j + 1 by omega]
      ring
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
  by_cases hij : i = ⟨j, hj⟩
  · subst hij
    simp [List.getD_eq_getElem?_getD, hlen]
  · rw [Function.update_of_ne hij]
    have hv : i.val ≠ j := fun e => hij (Fin.ext e)
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
    · rw [List.getElem?_append_left (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

omit [CharP F 2] in
/-- coefficient matching for SM2/SM3 with the bound-prefix contribution `C` abstracted -/
theorem sm23_algebra (μ j : ℕ) (hj : j < μ) (M : Fin (2 * μ) → F) (C Y : F) :
    (if j + 1 < μ then 0 else stageTail μ M) + ((Y * C + stageUni μ M (j + 1) Y) +
        (if _h : j + 1 < μ then stageUni μ M (j + 1 + 1) 1 else 0)) =
      (stageObserve μ M ⟨j, hj⟩).1 + (C + (if j = 0 then coin M 0 else coin M (2 * j - 1))) * Y +
        (stageObserve μ M ⟨j, hj⟩).2 * Y ^ 2 := by
  have e1 : 2 * (j + 1) - 3 = 2 * j - 1 := by omega
  have e2 : 2 * (j + 1) - 2 = 2 * j := by omega
  have e3 : 2 * (j + 1 + 1) - 3 = 2 * j + 1 := by omega
  have e4 : 2 * (j + 1 + 1) - 2 = 2 * j + 2 := by omega
  simp only [stageObserve, stageUni, e1, e2, e3, e4]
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
  by_cases hlt : j.val + 1 < ℓ
  · rw [ite_eq_left hlt, ite_eq_left hlt, dite_eq_left hlt]
    ring
  · rw [ite_eq_right hlt, ite_eq_right hlt, dite_eq_right hlt]
    ring

end Observe

/-! ### SM3 / A1 bijections: explicit inverses (characteristic-free, no finiteness) -/

section Inverse
variable {F : Type} [Field F]

/-- observation at a natural-number round (zero outside) -/
def obsAt {μ : ℕ} {β : Type} [Zero β] (o : Fin μ → β) (j : ℕ) : β :=
  if h : j < μ then o ⟨j, h⟩ else 0

/-- inverse of `stageObserve` on natural-number coin indices: even coin `2j` is `c2` of round
`j`; odd coin `2j+1` is `c0` of round `j` minus the next even coin (or `c0` itself at the end) -/
def stageInvN (μ : ℕ) (o : Fin μ → F × F) (n : ℕ) : F :=
  if n % 2 = 0 then (obsAt o (n / 2)).2
  else if n / 2 + 1 < μ then (obsAt o (n / 2)).1 - (obsAt o (n / 2 + 1)).2
  else (obsAt o (n / 2)).1

/-- **the explicit SM3 inverse** `(F×F)^μ → F^{2μ}` -/
def stageObsInv (μ : ℕ) (o : Fin μ → F × F) : Fin (2 * μ) → F := fun i => stageInvN μ o i.val

theorem coin_stageObsInv (μ : ℕ) (o : Fin μ → F × F) {n : ℕ} (h : n < 2 * μ) :
    coin (stageObsInv μ o) n = stageInvN μ o n := by
  simp [coin, h, stageObsInv]

theorem obsAt_of_lt {μ : ℕ} {β : Type} [Zero β] (o : Fin μ → β) {j : ℕ} (h : j < μ) :
    obsAt o j = o ⟨j, h⟩ := by
  simp [obsAt, h]

theorem stageInvN_even (μ : ℕ) (o : Fin μ → F × F) (j : ℕ) :
    stageInvN μ o (2 * j) = (obsAt o j).2 := by
  unfold stageInvN
  rw [ite_eq_left (show 2 * j % 2 = 0 by omega), show 2 * j / 2 = j by omega]

theorem stageInvN_odd (μ : ℕ) (o : Fin μ → F × F) (j : ℕ) :
    stageInvN μ o (2 * j + 1) =
      if j + 1 < μ then (obsAt o j).1 - (obsAt o (j + 1)).2 else (obsAt o j).1 := by
  unfold stageInvN
  rw [ite_eq_right (show ¬ (2 * j + 1) % 2 = 0 by omega), show (2 * j + 1) / 2 = j by omega]

/-- right inverse: `stageObserve ∘ stageObsInv = id` -/
theorem stageObserve_stageObsInv (μ : ℕ) (o : Fin μ → F × F) :
    stageObserve μ (stageObsInv μ o) = o := by
  funext ⟨j, hj⟩
  refine Prod.ext ?_ ?_
  · simp only [stageObserve]
    by_cases hlt : j + 1 < μ
    · rw [ite_eq_left hlt]
      unfold stageUni
      rw [ite_eq_right (show ¬ (j + 2 = 1) by omega), show 2 * (j + 2) - 3 = 2 * j + 1 by omega,
        show 2 * (j + 2) - 2 = 2 * (j + 1) by omega,
        coin_stageObsInv μ o (n := 2 * j + 1) (by omega),
        coin_stageObsInv μ o (n := 2 * (j + 1)) (by omega), stageInvN_odd, stageInvN_even,
        ite_eq_left hlt, obsAt_of_lt o hj, obsAt_of_lt o hlt]
      ring
    · rw [ite_eq_right hlt]
      unfold stageTail
      rw [ite_eq_right (show ¬ (μ = 0) by omega), show 2 * μ - 1 = 2 * j + 1 by omega,
        coin_stageObsInv μ o (n := 2 * j + 1) (by omega), stageInvN_odd, ite_eq_right hlt,
        obsAt_of_lt o hj]
  · simp only [stageObserve]
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl, coin_stageObsInv μ o (n := 0) (by omega)]
      exact (stageInvN_even μ o 0).trans (congrArg Prod.snd (obsAt_of_lt o hj))
    · rw [ite_eq_right h0, show 2 * (j + 1) - 2 = 2 * j by omega,
        coin_stageObsInv μ o (n := 2 * j) (by omega), stageInvN_even, obsAt_of_lt o hj]

/-- `stageObserve` is injective (every coin is recovered from at most two observed values) -/
theorem stageObserve_injective (μ : ℕ) : Function.Injective (stageObserve (F := F) μ) := by
  intro M M' hMM
  have hob : ∀ j (hj : j < μ), stageObserve μ M ⟨j, hj⟩ = stageObserve μ M' ⟨j, hj⟩ :=
    fun j hj => congrFun hMM ⟨j, hj⟩
  have hev : ∀ j, j < μ → coin M (2 * j) = coin M' (2 * j) := by
    intro j hj
    have h2 := congrArg Prod.snd (hob j hj)
    simp only [stageObserve] at h2
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl] at h2
      exact h2
    · rw [ite_eq_right h0, ite_eq_right h0, show 2 * (j + 1) - 2 = 2 * j by omega] at h2
      exact h2
  have hodd : ∀ j, j < μ → coin M (2 * j + 1) = coin M' (2 * j + 1) := by
    intro j hj
    have h1 := congrArg Prod.fst (hob j hj)
    simp only [stageObserve] at h1
    by_cases hlt : j + 1 < μ
    · rw [ite_eq_left hlt, ite_eq_left hlt] at h1
      unfold stageUni at h1
      rw [ite_eq_right (show ¬ (j + 2 = 1) by omega), ite_eq_right (show ¬ (j + 2 = 1) by omega),
        show 2 * (j + 2) - 3 = 2 * j + 1 by omega, show 2 * (j + 2) - 2 = 2 * (j + 1) by omega,
        hev (j + 1) hlt] at h1
      linear_combination h1
    · rw [ite_eq_right hlt, ite_eq_right hlt] at h1
      unfold stageTail at h1
      rw [ite_eq_right (show ¬ (μ = 0) by omega), ite_eq_right (show ¬ (μ = 0) by omega),
        show 2 * μ - 1 = 2 * j + 1 by omega] at h1
      exact h1
  funext i
  rw [← coin_of_lt M i, ← coin_of_lt M' i]
  obtain ⟨j, hj | hj⟩ : ∃ j, i.val = 2 * j ∨ i.val = 2 * j + 1 := ⟨i.val / 2, by omega⟩
  · rw [hj]; exact hev j (by have := i.isLt; omega)
  · rw [hj]; exact hodd j (by have := i.isLt; omega)

/-- left inverse: `stageObsInv ∘ stageObserve = id` -/
theorem stageObsInv_stageObserve (μ : ℕ) (M : Fin (2 * μ) → F) :
    stageObsInv μ (stageObserve μ M) = M :=
  stageObserve_injective μ (stageObserve_stageObsInv μ (stageObserve μ M))

/-- **M01.5 (SM3).** -/
theorem sm3Bij_holds : M01.sm3Bij (F := F) := fun μ =>
  ⟨stageObserve_injective μ, fun o => ⟨stageObsInv μ o, stageObserve_stageObsInv μ o⟩⟩

/-- the SM3 observation as an explicit equivalence `F^{2μ} ≃ (F×F)^μ` -/
def stageObsEquiv (μ : ℕ) : (Fin (2 * μ) → F) ≃ (Fin μ → F × F) where
  toFun := stageObserve μ
  invFun := stageObsInv μ
  left_inv := stageObsInv_stageObserve μ
  right_inv := stageObserve_stageObsInv μ

/-- inverse of the front observation on natural-number coin indices -/
def frontInvN (ℓ : ℕ) (mu : F) (o : Fin ℓ → F × F × F) (n : ℕ) : F :=
  if n % 3 = 1 then (obsAt o (n / 3)).2.1
  else if n % 3 = 2 then (obsAt o (n / 3)).2.2
  else if n = 0 then mu - (obsAt o 0).2.1 - (obsAt o 0).2.2
  else if n / 3 < ℓ then
    (obsAt o (n / 3 - 1)).1 - (obsAt o (n / 3)).2.1 - (obsAt o (n / 3)).2.2
  else (obsAt o (n / 3 - 1)).1

/-- **the explicit A1 inverse** `F × (F³)^ℓ → F^{3ℓ+1}` -/
def frontObsInv (ℓ : ℕ) (x : F × (Fin ℓ → F × F × F)) : Fin (3 * ℓ + 1) → F :=
  fun i => frontInvN ℓ x.1 x.2 i.val

theorem coin_frontObsInv (ℓ : ℕ) (mu : F) (o : Fin ℓ → F × F × F) {n : ℕ} (h : n < 3 * ℓ + 1) :
    coin (frontObsInv ℓ (mu, o)) n = frontInvN ℓ mu o n := by
  simp [coin, h, frontObsInv]

theorem frontInvN_zero (ℓ : ℕ) (mu : F) (o : Fin ℓ → F × F × F) :
    frontInvN ℓ mu o 0 = mu - (obsAt o 0).2.1 - (obsAt o 0).2.2 := by
  unfold frontInvN
  rw [ite_eq_right (show ¬ (0 % 3 = 1) by omega), ite_eq_right (show ¬ (0 % 3 = 2) by omega),
    ite_eq_left rfl]

theorem frontInvN_one (ℓ : ℕ) (mu : F) (o : Fin ℓ → F × F × F) (j : ℕ) :
    frontInvN ℓ mu o (3 * j + 1) = (obsAt o j).2.1 := by
  unfold frontInvN
  rw [ite_eq_left (show (3 * j + 1) % 3 = 1 by omega), show (3 * j + 1) / 3 = j by omega]

theorem frontInvN_two (ℓ : ℕ) (mu : F) (o : Fin ℓ → F × F × F) (j : ℕ) :
    frontInvN ℓ mu o (3 * j + 2) = (obsAt o j).2.2 := by
  unfold frontInvN
  rw [ite_eq_right (show ¬ ((3 * j + 2) % 3 = 1) by omega),
    ite_eq_left (show (3 * j + 2) % 3 = 2 by omega), show (3 * j + 2) / 3 = j by omega]

theorem frontInvN_succ (ℓ : ℕ) (mu : F) (o : Fin ℓ → F × F × F) (m : ℕ) :
    frontInvN ℓ mu o (3 * (m + 1)) =
      if m + 1 < ℓ then (obsAt o m).1 - (obsAt o (m + 1)).2.1 - (obsAt o (m + 1)).2.2
      else (obsAt o m).1 := by
  unfold frontInvN
  rw [ite_eq_right (show ¬ ((3 * (m + 1)) % 3 = 1) by omega),
    ite_eq_right (show ¬ ((3 * (m + 1)) % 3 = 2) by omega),
    ite_eq_right (show ¬ (3 * (m + 1) = 0) by omega), show 3 * (m + 1) / 3 = m + 1 by omega,
    show m + 1 - 1 = m by omega]

/-- the front observation map of M01.7 -/
def frontObs (ℓ : ℕ) (M : Fin (3 * ℓ + 1) → F) : F × (Fin ℓ → F × F × F) :=
  (frontObsMu ℓ M, frontObserve ℓ M)

theorem frontObs_frontObsInv (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : F × (Fin ℓ → F × F × F)) :
    frontObs ℓ (frontObsInv ℓ x) = x := by
  obtain ⟨mu, o⟩ := x
  refine Prod.ext ?_ ?_
  · show frontObsMu ℓ (frontObsInv ℓ (mu, o)) = mu
    unfold frontObsMu
    have e1 := frontInvN_one ℓ mu o 0
    have e2 := frontInvN_two ℓ mu o 0
    rw [coin_frontObsInv ℓ mu o (n := 0) (by omega), coin_frontObsInv ℓ mu o (n := 1) (by omega),
      coin_frontObsInv ℓ mu o (n := 2) (by omega), frontInvN_zero]
    rw [show (1 : ℕ) = 3 * 0 + 1 from rfl, show (2 : ℕ) = 3 * 0 + 2 from rfl, e1, e2]
    ring
  · funext ⟨j, hj⟩
    show frontObserve ℓ (frontObsInv ℓ (mu, o)) ⟨j, hj⟩ = o ⟨j, hj⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [frontObserve]
      by_cases hlt : j + 1 < ℓ
      · rw [ite_eq_left hlt, coin_frontObsInv ℓ mu o (n := 3 * (j + 1)) (by omega),
          coin_frontObsInv ℓ mu o (n := 3 * (j + 1) + 1) (by omega),
          coin_frontObsInv ℓ mu o (n := 3 * (j + 1) + 2) (by omega), frontInvN_succ,
          frontInvN_one, frontInvN_two, ite_eq_left hlt, obsAt_of_lt o hj, obsAt_of_lt o hlt]
        ring
      · obtain rfl : ℓ = j + 1 := by omega
        rw [ite_eq_right hlt, coin_frontObsInv (j + 1) mu o (n := 3 * (j + 1)) (by omega),
          frontInvN_succ, ite_eq_right hlt, obsAt_of_lt o hj]
    · simp only [frontObserve]
      rw [coin_frontObsInv ℓ mu o (n := 3 * j + 1) (by omega), frontInvN_one, obsAt_of_lt o hj]
    · simp only [frontObserve]
      rw [coin_frontObsInv ℓ mu o (n := 3 * j + 2) (by omega), frontInvN_two, obsAt_of_lt o hj]

theorem frontObs_injective (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Function.Injective (frontObs (F := F) ℓ) := by
  intro M M' hMM
  have hmu : frontObsMu ℓ M = frontObsMu ℓ M' := congrArg Prod.fst hMM
  have hob : ∀ j (hj : j < ℓ), frontObserve ℓ M ⟨j, hj⟩ = frontObserve ℓ M' ⟨j, hj⟩ :=
    fun j hj => congrFun (congrArg Prod.snd hMM) ⟨j, hj⟩
  have h1 : ∀ j, j < ℓ → coin M (3 * j + 1) = coin M' (3 * j + 1) := fun j hj => by
    have := congrArg (fun z => z.2.1) (hob j hj)
    simpa [frontObserve] using this
  have h2 : ∀ j, j < ℓ → coin M (3 * j + 2) = coin M' (3 * j + 2) := fun j hj => by
    have := congrArg (fun z => z.2.2) (hob j hj)
    simpa [frontObserve] using this
  have h0 : ∀ m, m ≤ ℓ → coin M (3 * m) = coin M' (3 * m) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [frontObsMu] at hmu
      have e1 := h1 0 (by omega)
      have e2 := h2 0 (by omega)
      simp only [mul_zero, zero_add] at e1 e2 ⊢
      rw [e1, e2] at hmu
      simpa using hmu
    · have h3 := congrArg Prod.fst (hob (m - 1) (by omega))
      simp only [frontObserve] at h3
      by_cases hlt : m - 1 + 1 < ℓ
      · rw [ite_eq_left hlt, ite_eq_left hlt, show m - 1 + 1 = m by omega, h1 m (by omega),
          h2 m (by omega)] at h3
        simpa using h3
      · rw [ite_eq_right hlt, ite_eq_right hlt] at h3
        rw [show 3 * m = 3 * ℓ by omega]
        exact h3
  funext i
  rw [← coin_of_lt M i, ← coin_of_lt M' i]
  obtain ⟨m, hm | hm | hm⟩ : ∃ m, i.val = 3 * m ∨ i.val = 3 * m + 1 ∨ i.val = 3 * m + 2 :=
    ⟨i.val / 3, by omega⟩
  · rw [hm]; exact h0 m (by have := i.isLt; omega)
  · rw [hm]; exact h1 m (by have := i.isLt; omega)
  · rw [hm]; exact h2 m (by have := i.isLt; omega)

/-- **M01.7 (front bijection).** -/
theorem frontBij_holds : M01.frontBij (F := F) := fun ℓ hℓ =>
  ⟨frontObs_injective ℓ hℓ, fun x => ⟨frontObsInv ℓ x, frontObs_frontObsInv ℓ hℓ x⟩⟩

theorem frontObsInv_frontObs (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (M : Fin (3 * ℓ + 1) → F) :
    frontObsInv ℓ (frontObs ℓ M) = M :=
  frontObs_injective ℓ hℓ (frontObs_frontObsInv ℓ hℓ (frontObs ℓ M))

/-- the A1 observation as an explicit equivalence `F^{3ℓ+1} ≃ F × (F³)^ℓ` (`ℓ ≥ 1`) -/
def frontObsEquiv (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (Fin (3 * ℓ + 1) → F) ≃ F × (Fin ℓ → F × F × F) where
  toFun := frontObs ℓ
  invFun := frontObsInv ℓ
  left_inv := frontObsInv_frontObs ℓ hℓ
  right_inv := frontObs_frontObsInv ℓ hℓ

end Inverse

/-- **M01 closure.** The frozen `G06R2.M01.Target` holds for every field of characteristic two
(SM1, stage start, `maskCoeff`, SM2/SM3 for every prefix challenge, SM3 bijection, A1 for every
`α`, front bijection). `G06R2.M01.Target` itself only carries `[Field F]`; characteristic two is
this theorem's (necessary) premise. -/
theorem target {F : Type} [Field F] [CharP F 2] : G06R2.M01.Target (F := F) :=
  ⟨sm1_holds, stageStart_holds, maskCoeffEq_holds, sm23_holds, sm3Bij_holds, frontA1_holds,
    frontBij_holds⟩

end Zook.Char2.Capstone.M01
