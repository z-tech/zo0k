import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.M01
import IOPKnowledge.RoundDegree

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
  lemmas (`add`, `sub`, `mul`, `pow`, `sum`, `prod`, `ite`, `const_mul`, `mono`, `coeffs`) now live in
  z-lean `IOPKnowledge.RoundDegree` (S08) and are exported here.
* `qfront_deg3`: along any line that moves ONLY coordinate `j` (degree pattern `[i = j]`),
  `Qfront` has degree `≤ 3` (eq: 1, `ÃzB̃z`: 2, mask: own cubic `s_j`, earlier summands linear).
* `round_poly`: every round function `Y ↦ frontSumAfter Q (α[j ↦ Y]) (j+1)` is a polynomial of
  `natDegree ≤ 3` — stated with an explicit `Polynomial F` (Schwartz–Zippel ready for R06).
* `degree3`   : frozen `G06R2.R03.degree3` (every field, no characteristic premise).
* `frontSumAfter_eq_prefixSum`, `frontSumAfter_update`: `frontSumAfter` is z-lean's `prefixSum`,
  and the front round polynomial is `RoundDegree.roundFn`.
* `partialSum`: frozen `G06R2.R03.partialSum` (every field, every `G`), from
  `RoundDegree.roundFn_add_endpoints`.
* `target`    : the frozen closure `G06R2.R03.Target` (with its `[CharP F 2]`).

Reuse: z-lean `IOPKnowledge.RoundDegree` (`Deg`, `roundFn_deg`, `roundFn_add_endpoints`), integrated M01
(`Generic.cube_sufMask`, `sum_bitFin2`, `frontS`, `frontS_zero`). z-lean's sumcheck degree
lemmas are stated over CompPoly `CMvPolynomial`; the frozen targets are function-level
(`(Fin ℓ → F) → F`), so a bridge would cost more than the direct Mathlib proof (not imported).
No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2 G06R2 IOPKnowledge.RoundDegree
open scoped BigOperators

namespace Zook.Char2.Capstone.R03

-- the univariate degree predicate and its combinators live in z-lean `IOPKnowledge.RoundDegree`
export IOPKnowledge.RoundDegree (Deg)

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

/-- `frontSumAfter` is the library's running claim `prefixSum` -/
theorem frontSumAfter_eq_prefixSum {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (m : ℕ) :
    frontSumAfter G α m = prefixSum G α m := by
  unfold frontSumAfter prefixSum prefixCube cubePt
  rw [Finset.sum_filter]

/-- the Zook round polynomial `frontSumAfter G (α[j ↦ Y]) (j+1)` is the library's `roundFn` -/
theorem frontSumAfter_update {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : Fin ℓ) (Y : F) :
    frontSumAfter G (Function.update α j Y) (j.val + 1) = roundFn G j.val α Y := by
  unfold frontSumAfter roundFn prefixCube
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine congrArg G (funext fun i => ?_)
  unfold roundPt
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases hi : i.val < j.val
    · simp [hi, Function.update_of_ne hij, show i.val < j.val + 1 by omega]
    · simp [hi, hne, show ¬ i.val < j.val + 1 by omega]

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

/-! ## Univariate degree bookkeeping (z-lean `IOPKnowledge.RoundDegree`) -/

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

/-- a coordinate line `Y ↦ x[j ↦ Y]` has degree pattern `[i = j]` -/
theorem update_deg {ℓ : ℕ} (x : Fin ℓ → F) (j i : Fin ℓ) :
    Deg (lineDeg j i) (fun Y => Function.update x j Y i) := by
  by_cases hij : i = j
  · subst hij
    simp only [lineDeg, ite_true, Function.update_self]
    exact Deg.id
  · simp only [lineDeg, hij, ite_false, Function.update_of_ne hij]
    exact Deg.const _

/-- **round polynomial** (explicit `Polynomial`): `Y ↦ Σ_{b} Q(α_{<j}, Y, b)` has `natDegree ≤ 3`,
for every prefix `α` (zeros included) and every table/mask data. From `RoundDegree.roundFn_deg`. -/
theorem round_poly (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ) :
    ∃ p : Polynomial F, p.natDegree ≤ 3 ∧ ∀ Y,
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) = p.eval Y := by
  obtain ⟨p, hp, he⟩ := roundFn_deg (Qfront ℓ ε τ az bz cz M) (d := 3)
    (fun j x => qfront_deg3 _ j (update_deg x j) ε τ az bz cz M) j.isLt α
  exact ⟨p, hp, fun Y => by rw [frontSumAfter_update, he]⟩

/-- **R03.2** every front round polynomial has degree `≤ 3` (every field) -/
theorem degree3 : G06R2.R03.degree3 (F := F) := by
  intro ℓ ε τ az bz cz M α j
  exact Deg.coeffs (round_poly ℓ ε τ az bz cz M α j)

end RoundPoly

/-! ## R03.3 — the generic partial-sum identity (every field, every `G`) -/

section PartialSum
variable {F : Type} [Field F]

/-- **R03.3** `h_j(0) + h_j(1) = Σ_{previous}` for every `G`, prefix `α` and round `j` -/
theorem partialSum : G06R2.R03.partialSum (F := F) := by
  intro ℓ G α j
  rw [frontSumAfter_update, frontSumAfter_update, frontSumAfter_eq_prefixSum]
  exact roundFn_add_endpoints G j.isLt α

end PartialSum

/-! ## The frozen closure -/

/-- **frozen target** `G06R2.R03.Target` (characteristic two) -/
theorem target {F : Type} [Field F] [CharP F 2] : G06R2.R03.Target (F := F) :=
  ⟨sumQ, degree3, partialSum⟩

end Zook.Char2.Capstone.R03
