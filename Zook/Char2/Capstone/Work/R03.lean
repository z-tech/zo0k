import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.M01

/-!
# R03 — the chosen front sumcheck polynomial: Boolean sum, round degree, partial sums

Task R03 ("Identify chosen sumcheck polynomials and degree"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 3 (namespace `G06R2.R03`).

The polynomial is the ACTUAL chosen masked zero-check polynomial
`Qfront ℓ ε τ az bz cz M = ε·eq(τ,·)·(Ãz·B̃z + C̃z) + frontMask ℓ M`
(frozen `G06R2.Qfront`, `Zook.Char2.Bsm2.frontMask`), for ARBITRARY tables `az bz cz` and ARBITRARY
mask coins `M` (so for any decoded data, honest or not), and every challenge prefix `α`
(zero entries included).

Delivered.

* `frontSumAfter_add`, `frontSumAfter_zero`: `frontSumAfter` is additive in the polynomial and at
  `j = 0` is the full Boolean-cube sum.
* `eqPoly_bits`, `mleEval_bits`: `eq` is the cube indicator; `mleEval T` interpolates `T` on the cube.
* `sum_eq_mleEval_comm`: `Σ_b eq(τ,b)·T(b) = T̃(τ)` (`eq` symmetric).
* `sum_frontMask`: `Σ_b frontMask(b) = s_1(1) = M_0+M_1+M_2 = frontObsMu` for `ℓ ≥ 1` in
  characteristic two (M01's `cube_sufMask` at prefix length 0; the constant tail contributes
  `2^ℓ·tail = 0`).
* `sumQ`      : frozen `G06R2.R03.sumQ` (characteristic two).
* `Deg n f`   : `f : F → F` is evaluation of a Mathlib `Polynomial F` of `natDegree ≤ n`; closure
  lemmas (`add`, `sub`, `mul`, `pow`, `sum`, `prod`, `ite`, `const_mul`, `mono`).
* `qfront_deg3`: along any line that moves ONLY coordinate `j` (degree pattern `[i = j]`),
  `Qfront` has degree `≤ 3` (eq: 1, `ÃzB̃z`: 2, mask: own cubic `s_j`, earlier summands linear).
* `round_poly`: every round function `Y ↦ frontSumAfter Q (α[j ↦ Y]) (j+1)` is a polynomial of
  `natDegree ≤ 3` — stated with an explicit `Polynomial F` (Schwartz–Zippel ready for R06).
* `degree3`   : frozen `G06R2.R03.degree3` (every field, no characteristic premise).
* `sum_split_bit`, `partialSum`: frozen `G06R2.R03.partialSum` (every field, every `G`).
* `target`    : the frozen closure `G06R2.R03.Target` (with its `[CharP F 2]`).

Reuse: Mathlib `Polynomial` (`natDegree_*`, `eval_eq_sum_range'`), integrated M01
(`Generic.cube_sufMask`, `sum_bitFin2`, `frontS`, `frontS_zero`). z-lean's sumcheck degree
lemmas are stated over CompPoly `CMvPolynomial`; the frozen targets are function-level
(`(Fin ℓ → F) → F`), so a bridge would cost more than the direct Mathlib proof (not imported).
No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.R03

/-! ## Generic facts on `frontSumAfter`, `eqPoly`, `mleEval` (every field) -/

section Generic
variable {F : Type} [Field F]

theorem frontSumAfter_add {ℓ : ℕ} (f g : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : ℕ) :
    frontSumAfter (fun X => f X + g X) α j = frontSumAfter f α j + frontSumAfter g α j := by
  unfold frontSumAfter
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- at `j = 0` nothing is bound: the full Boolean-cube sum -/
theorem frontSumAfter_zero {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) :
    frontSumAfter G α 0 = ∑ b : Fin ℓ → Fin 2, G (bitsF b) := by
  unfold frontSumAfter
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ite_true, ite_false]
  rfl

theorem bit_eq_bit (x y : Fin 2) :
    ((x : ℕ) : F) * ((y : ℕ) : F) + (1 - ((x : ℕ) : F)) * (1 - ((y : ℕ) : F)) =
      if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> simp

/-- `eq` on two cube points is the indicator of equality -/
theorem eqPoly_bits {ℓ : ℕ} (b b' : Fin ℓ → Fin 2) :
    eqPoly (bitsF (F := F) b) (bitsF b') = if b = b' then 1 else 0 := by
  unfold eqPoly bitsF
  simp_rw [bit_eq_bit]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- `mleEval T` interpolates `T` on the cube -/
theorem mleEval_bits {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (b : Fin ℓ → Fin 2) :
    mleEval T (bitsF b) = T b := by
  unfold mleEval
  simp_rw [eqPoly_bits, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem eqPoly_comm {ℓ : ℕ} (τ X : Fin ℓ → F) : eqPoly τ X = eqPoly X τ := by
  unfold eqPoly
  exact Finset.prod_congr rfl fun i _ => by ring

/-- `Σ_b eq(τ, b)·T(b) = T̃(τ)` -/
theorem sum_eq_mleEval_comm {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (τ : Fin ℓ → F) :
    ∑ b : Fin ℓ → Fin 2, eqPoly τ (bitsF b) * T b = mleEval T τ := by
  unfold mleEval
  exact Finset.sum_congr rfl fun b _ => by rw [eqPoly_comm, mul_comm]

end Generic

/-! ## R03.1 — the Boolean sum of the chosen polynomial (characteristic two) -/

section SumQ
variable {F : Type} [Field F] [CharP F 2]

/-- `Σ_b frontMask(b) = s_1(1) = M_0 + M_1 + M_2` (`ℓ ≥ 1`; the tail occurs `2^ℓ` times) -/
theorem sum_frontMask (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (α : Fin ℓ → F) (M : Fin (3 * ℓ + 1) → F) :
    frontSumAfter (frontMask ℓ M) α 0 = frontObsMu ℓ M := by
  have hcube := Zook.Char2.Capstone.M01.Generic.cube_sufMask (V := Fin 2) 0 (fun v => ((v : ℕ) : F))
    Zook.Char2.Capstone.M01.sum_bitFin2 0 α (coin M (3 * ℓ)) (Zook.Char2.Capstone.M01.frontS ℓ M)
    (Zook.Char2.Capstone.M01.frontS_zero ℓ M)
  rw [show frontSumAfter (frontMask ℓ M) α 0 = _ from hcube, ite_eq_left (by omega), zero_add]
  simp only [Nat.not_lt_zero, ite_false, zero_add]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin ℓ)]
  · simp [Zook.Char2.Capstone.M01.frontS, frontObsMu, Fin.sum_univ_three]
  · intro jj _ hjj
    rw [ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h) hjj
  · simp

/-- **R03.1** `Σ_b Q(b) = ε·res̃(τ) + s_1(1)` for the chosen `Q = Qfront` -/
theorem sumQ : G06R2.R03.sumQ (F := F) := by
  intro ℓ hℓ ε τ α az bz cz M
  have hsplit : Qfront ℓ ε τ az bz cz M =
      fun X => ε * (eqPoly τ X * (mleEval az X * mleEval bz X + mleEval cz X)) + frontMask ℓ M X :=
    rfl
  rw [hsplit, frontSumAfter_add, sum_frontMask ℓ hℓ α M, frontSumAfter_zero]
  congr 1
  simp_rw [mleEval_bits]
  rw [← sum_eq_mleEval_comm, Finset.mul_sum]

end SumQ

/-! ## Univariate degree bookkeeping (Mathlib `Polynomial`) -/

section Deg
variable {F : Type} [Field F]
open Polynomial

/-- `f` is the evaluation of a univariate polynomial of `natDegree ≤ n` -/
def Deg (n : ℕ) (f : F → F) : Prop := ∃ p : F[X], p.natDegree ≤ n ∧ ∀ Y, f Y = p.eval Y

namespace Deg

theorem const (c : F) : Deg 0 (fun _ => c) := ⟨C c, by simp, fun _ => by simp⟩

theorem id : Deg 1 (fun Y : F => Y) := ⟨X, natDegree_X_le, fun _ => by simp⟩

theorem mono {n m : ℕ} {f : F → F} (h : n ≤ m) (hf : Deg n f) : Deg m f :=
  let ⟨p, hp, he⟩ := hf; ⟨p, hp.trans h, he⟩

theorem add {n : ℕ} {f g : F → F} (hf : Deg n f) (hg : Deg n g) : Deg n (fun Y => f Y + g Y) :=
  let ⟨p, hp, he⟩ := hf; let ⟨q, hq, he'⟩ := hg
  ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun Y => by simp [he, he']⟩

theorem sub {n : ℕ} {f g : F → F} (hf : Deg n f) (hg : Deg n g) : Deg n (fun Y => f Y - g Y) :=
  let ⟨p, hp, he⟩ := hf; let ⟨q, hq, he'⟩ := hg
  ⟨p - q, (natDegree_sub_le_of_le hp hq).trans (by simp), fun Y => by simp [he, he']⟩

theorem mul {n m : ℕ} {f g : F → F} (hf : Deg n f) (hg : Deg m g) :
    Deg (n + m) (fun Y => f Y * g Y) :=
  let ⟨p, hp, he⟩ := hf; let ⟨q, hq, he'⟩ := hg
  ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun Y => by simp [he, he']⟩

theorem const_mul {n : ℕ} {f : F → F} (a : F) (hf : Deg n f) : Deg n (fun Y => a * f Y) :=
  let ⟨p, hp, he⟩ := hf
  ⟨C a * p, (natDegree_C_mul_le a p).trans hp, fun Y => by simp [he]⟩

theorem pow {n : ℕ} {f : F → F} (k : ℕ) (hf : Deg n f) : Deg (k * n) (fun Y => f Y ^ k) :=
  let ⟨p, hp, he⟩ := hf
  ⟨p ^ k, natDegree_pow_le.trans (Nat.mul_le_mul_left k hp), fun Y => by simp [he]⟩

theorem sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → F → F} (hf : ∀ i, Deg n (f i)) :
    Deg n (fun Y => ∑ i ∈ s, f i Y) := by
  choose p hp he using hf
  exact ⟨∑ i ∈ s, p i, natDegree_sum_le_of_forall_le s p fun i _ => hp i,
    fun Y => by simp [he, eval_finsetSum]⟩

theorem prod {ι : Type*} (s : Finset ι) {d : ι → ℕ} {f : ι → F → F} (hf : ∀ i, Deg (d i) (f i)) :
    Deg (∑ i ∈ s, d i) (fun Y => ∏ i ∈ s, f i Y) := by
  choose p hp he using hf
  exact ⟨∏ i ∈ s, p i, (natDegree_prod_le s p).trans (Finset.sum_le_sum fun i _ => hp i),
    fun Y => by simp [he, eval_prod]⟩

theorem ite (c : Prop) [Decidable c] {n : ℕ} {f : F → F} (hf : Deg n f) :
    Deg n (fun Y => if c then f Y else 0) := by
  by_cases h : c
  · simpa [h] using hf
  · simpa [h] using (const (0 : F)).mono (Nat.zero_le n)

/-- degree `≤ 3` as the explicit coefficient form of the frozen targets -/
theorem coeffs3 {f : F → F} (hf : Deg 3 f) : ∃ c : Fin 4 → F, ∀ Y, f Y = ∑ e : Fin 4, c e * Y ^ (e : ℕ) := by
  obtain ⟨p, hp, he⟩ := hf
  refine ⟨fun e => p.coeff e, fun Y => ?_⟩
  rw [he, eval_eq_sum_range' (n := 4) (by omega), ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * Y ^ i)]

end Deg

end Deg

/-! ## R03.2 — every front round polynomial has degree `≤ 3` (every field) -/

section Degree
variable {F : Type} [Field F]

/-- coordinate degree pattern of a line moving only coordinate `j` -/
def lineDeg {ℓ : ℕ} (j i : Fin ℓ) : ℕ := if i = j then 1 else 0

theorem sum_lineDeg {ℓ : ℕ} (j : Fin ℓ) (s : Finset (Fin ℓ)) :
    ∑ i ∈ s, lineDeg j i = if j ∈ s then 1 else 0 := by
  unfold lineDeg
  exact Finset.sum_ite_eq' s j (fun _ => 1)

variable {ℓ : ℕ} (P : F → Fin ℓ → F) (j : Fin ℓ) (hP : ∀ i, Deg (lineDeg j i) (fun Y => P Y i))
include hP

theorem eqPoly_deg1 (σ : Fin ℓ → F) : Deg 1 (fun Y => eqPoly σ (P Y)) := by
  have h := Deg.prod Finset.univ (d := lineDeg j)
    (f := fun i Y => σ i * P Y i + (1 - σ i) * (1 - P Y i)) fun i =>
      Deg.add (Deg.const_mul _ (hP i))
        (Deg.const_mul _ (Deg.sub ((Deg.const 1).mono (Nat.zero_le _)) (hP i)))
  rw [sum_lineDeg, ite_eq_left (Finset.mem_univ j)] at h
  exact h

theorem mleEval_deg1 (T : (Fin ℓ → Fin 2) → F) : Deg 1 (fun Y => mleEval T (P Y)) :=
  Deg.sum Finset.univ fun b => Deg.const_mul (T b) (eqPoly_deg1 P j hP (bitsF b))

theorem frontMask_deg3 (M : Fin (3 * ℓ + 1) → F) : Deg 3 (fun Y => frontMask ℓ M (P Y)) := by
  unfold frontMask
  refine Deg.add ((Deg.const _).mono (Nat.zero_le 3)) (Deg.sum Finset.univ fun jj => ?_)
  have hin : Deg (3 * lineDeg j jj)
      (fun Y => ∑ e : Fin 3, coin M (3 * jj.val + e.val) * P Y jj ^ (e.val + 1)) :=
    Deg.sum Finset.univ fun e => Deg.const_mul _ (((hP jj).pow (e.val + 1)).mono
      (Nat.mul_le_mul_right _ (by omega)))
  have hsuf : Deg (∑ l ∈ Finset.univ.filter (fun l : Fin ℓ => jj.val < l.val), lineDeg j l)
      (fun Y => suffixProd (P Y) jj.val) := Deg.prod _ fun l => hP l
  refine (Deg.mul hin hsuf).mono ?_
  rw [sum_lineDeg]
  by_cases hj : jj = j
  · subst hj
    simp [lineDeg]
  · simp only [lineDeg, hj, ite_false, mul_zero, zero_add]
    split_ifs <;> omega

/-- the chosen polynomial has degree `≤ 3` along any line moving only coordinate `j` -/
theorem qfront_deg3 (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) : Deg 3 (fun Y => Qfront ℓ ε τ az bz cz M (P Y)) := by
  unfold Qfront
  refine Deg.add (Deg.const_mul ε ?_) (frontMask_deg3 P j hP M)
  exact Deg.mul (eqPoly_deg1 P j hP τ)
    (Deg.add (Deg.mul (mleEval_deg1 P j hP az) (mleEval_deg1 P j hP bz))
      ((mleEval_deg1 P j hP cz).mono (by omega)))

end Degree

section RoundPoly
variable {F : Type} [Field F]

/-- the round-`j` line through the cube point `b` (prefix `α`, coordinate `j` free) -/
theorem line_deg {ℓ : ℕ} (α : Fin ℓ → F) (j : Fin ℓ) (b : Fin ℓ → Fin 2) (i : Fin ℓ) :
    Deg (lineDeg j i) (fun Y => if i.val < j.val + 1 then Function.update α j Y i
      else ((b i : ℕ) : F)) := by
  by_cases hij : i = j
  · subst hij
    simp only [lineDeg, ite_true, Nat.lt_succ_self, Function.update_self]
    exact Deg.id
  · simp only [lineDeg, hij, ite_false, Function.update_of_ne hij]
    exact Deg.const _

/-- **round polynomial** (explicit `Polynomial`): `Y ↦ Σ_{b} Q(α_{<j}, Y, b)` has `natDegree ≤ 3`,
for every prefix `α` (zeros included) and every table/mask data -/
theorem round_poly (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ) :
    ∃ p : Polynomial F, p.natDegree ≤ 3 ∧ ∀ Y,
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) = p.eval Y := by
  unfold frontSumAfter
  exact Deg.sum Finset.univ fun b => Deg.ite _
    (qfront_deg3 _ j (line_deg α j b) ε τ az bz cz M)

/-- **R03.2** every front round polynomial has degree `≤ 3` (every field) -/
theorem degree3 : G06R2.R03.degree3 (F := F) := by
  intro ℓ ε τ az bz cz M α j
  exact Deg.coeffs3 (round_poly ℓ ε τ az bz cz M α j)

end RoundPoly

/-! ## R03.3 — the generic partial-sum identity (every field, every `G`) -/

section PartialSum
variable {F : Type} [Field F]

/-- split a cube sum on coordinate `j`: `Σ_b H(b) = Σ_{b_j = 0} (H(b) + H(b[j ↦ 1]))` -/
theorem sum_split_bit {ℓ : ℕ} (j : Fin ℓ) (H : (Fin ℓ → Fin 2) → F) :
    ∑ b, H b = ∑ b, if b j = 0 then H b + H (Function.update b j 1) else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin ℓ → Fin 2 => b j = 0)]
  rw [← Finset.sum_filter, Finset.sum_add_distrib]
  congr 1
  have one_of_ne : ∀ x : Fin 2, ¬ x = 0 → x = 1 := by decide
  refine Finset.sum_nbij' (fun b => Function.update b j 0) (fun b => Function.update b j 1)
    ?_ ?_ ?_ ?_ ?_
  · intro b _; simp
  · intro b _; simp
  · intro b hb
    simp at hb
    rw [Function.update_idem, ← one_of_ne _ hb, Function.update_eq_self]
  · intro b hb
    simp at hb
    rw [Function.update_idem, ← hb, Function.update_eq_self]
  · intro b hb
    simp at hb
    rw [Function.update_idem, ← one_of_ne _ hb, Function.update_eq_self]

/-- **R03.3** `h_j(0) + h_j(1) = Σ_{previous}` for every `G`, prefix `α` and round `j` -/
theorem partialSum : G06R2.R03.partialSum (F := F) := by
  intro ℓ G α j
  unfold frontSumAfter
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [sum_split_bit j]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b j = 0
  · have hpre : (∀ i : Fin ℓ, i.val < j.val + 1 → b i = 0) ↔
        (∀ i : Fin ℓ, i.val < j.val → b i = 0) := by
      constructor
      · exact fun h i hi => h i (by omega)
      · intro h i hi
        by_cases hij : i = j
        · rw [hij]; exact hb
        · exact h i (by have : i.val ≠ j.val := fun e => hij (Fin.ext e); omega)
    have hpre1 : (∀ i : Fin ℓ, i.val < j.val → Function.update b j 1 i = 0) ↔
        (∀ i : Fin ℓ, i.val < j.val → b i = 0) := by
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      rw [Function.update_of_ne (fun e => by rw [e] at hi; omega)]
    simp only [hb, ite_true, hpre, hpre1]
    by_cases hc : ∀ i : Fin ℓ, i.val < j.val → b i = 0
    · simp only [ite_eq_left hc]
      congr 1
      · congr 1
        funext i
        by_cases hij : i = j
        · subst hij; simp [hb]
        · rw [Function.update_of_ne hij]
          by_cases hi : i.val < j.val
          · simp [hi, show i.val < j.val + 1 by omega]
          · have : ¬ i.val < j.val + 1 := by
              have : i.val ≠ j.val := fun e => hij (Fin.ext e); omega
            simp [hi, this]
      · congr 1
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij, Function.update_of_ne hij]
          by_cases hi : i.val < j.val
          · simp [hi, show i.val < j.val + 1 by omega]
          · have : ¬ i.val < j.val + 1 := by
              have : i.val ≠ j.val := fun e => hij (Fin.ext e); omega
            simp [hi, this]
    · simp only [hc, ite_false, add_zero]
  · have hnot : ¬ ∀ i : Fin ℓ, i.val < j.val + 1 → b i = 0 := fun h => hb (h j (by omega))
    simp only [hb, hnot, ite_false, add_zero]

end PartialSum

/-! ## The frozen closure -/

/-- **frozen target** `G06R2.R03.Target` (characteristic two) -/
theorem target {F : Type} [Field F] [CharP F 2] : G06R2.R03.Target (F := F) :=
  ⟨sumQ, degree3, partialSum⟩

end Zook.Char2.Capstone.R03
