import IOPKnowledge.TableExtension
import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.M01
import IOPKnowledge.RoundDegree

/-!
# R03 — the chosen front sumcheck polynomial: Boolean sum, round degree, partial sums

Task R03 ("Identify chosen sumcheck polynomials and degree"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 3 (namespace `G06R2.R03`).

The polynomial is the ACTUAL chosen masked zero-check polynomial
`Qfront ℓ ε τ az bz cz M = ε·eq(τ,·)·(Ãz·B̃z - C̃z) + frontMask ℓ M`
(frozen `G06R2.Qfront`, `Zook.Char2.Bsm2.frontMask`), for ARBITRARY tables `az bz cz` and ARBITRARY
mask coins `M` (so for any decoded data, honest or not), and every challenge prefix `α`
(zero entries included).

Delivered.

* `frontSumAfter_add`, `frontSumAfter_zero`: `frontSumAfter` is additive in the polynomial and at
  `j = 0` is the full Boolean-cube sum.
* `mleEval_bits`: `mleEval T` interpolates `T` on the cube.
* `sum_eq_mleEval_comm`: `Σ_b eq(τ,b)·T(b) = T̃(τ)` (`eq` symmetric).
* `sum_frontMask`: `Σ_b frontMask(b) = µ̃ = coin M (3ℓ) = frontObsMu` for `ℓ ≥ 1` in every
  field (`cube_sufMask_gen` at prefix length 0; each `maskBasis` term sums to zero over `{0,1}`,
  so only the round-0 free sum coin survives).
* `sumQ`      : frozen `G06R2.R03.sumQ` (every field).
* `Deg n f`   : `f : F → F` is evaluation of a Mathlib `Polynomial F` of `natDegree ≤ n`; closure
  lemmas (`add`, `sub`, `mul`, `pow`, `sum`, `prod`, `ite`, `const_mul`, `mono`, `coeffs`) now live in
  z-lean `IOPKnowledge.RoundDegree` (S08) and are exported here.
* `lineDeg`, `update_deg`, `frontMask_deg3`: along any line that moves ONLY coordinate `j`
  (degree pattern `lineDeg j`), each coordinate is affine and `frontMask` has degree `≤ 3`.
* `round_poly`: every round function `Y ↦ frontSumAfter Q (α[j ↦ Y]) (j+1)` is a polynomial of
  `natDegree ≤ 3` — stated with an explicit `Polynomial F` (Schwartz–Zippel ready for R06).
* `frontSumAfter_eq_prefixSum`, `frontSumAfter_update`: `frontSumAfter` is z-lean's `prefixSum`,
  and the front round polynomial is `RoundDegree.roundFn`.
* `partialSum`: frozen `G06R2.R03.partialSum` (every field, every `G`), from
  `RoundDegree.roundFn_add_endpoints`.

Reuse: z-lean `IOPKnowledge.RoundDegree` (`Deg`, `roundFn_deg`, `roundFn_add_endpoints`), integrated M01
(`sum_bitFin2`, `frontUni_sum`, `frontMask_eq`) and `cube_sufMask_gen`
(z-lean `LinearCodes.SuffixMask`). z-lean's sumcheck degree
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
  simp only [frontSumAfter, ← Finset.sum_add_distrib, ite_add_ite, add_zero]

theorem mleEval_bits {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (b : Fin ℓ → Fin 2) :
    mleEval T (bitsF b) = T b := IOPKnowledge.TableExtension.mleEval_bits T b

theorem sum_eq_mleEval_comm {ℓ : ℕ} (T : (Fin ℓ → Fin 2) → F) (τ : Fin ℓ → F) :
    ∑ b, eqPoly τ (bitsF b) * T b = mleEval T τ := IOPKnowledge.TableExtension.sum_eq_mleEval_comm T τ

/-- `frontSumAfter` is the library's running claim `prefixSum` -/
theorem frontSumAfter_eq_prefixSum {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (m : ℕ) :
    frontSumAfter G α m = prefixSum G α m := by
  unfold frontSumAfter prefixSum prefixCube cubePt
  rw [Finset.sum_filter]

/-- at `j = 0` nothing is bound: the full Boolean-cube sum -/
theorem frontSumAfter_zero {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) :
    frontSumAfter G α 0 = ∑ b : Fin ℓ → Fin 2, G (bitsF b) :=
  (frontSumAfter_eq_prefixSum G α 0).trans (prefixSum_zero G α)

/-- the Zook round polynomial `frontSumAfter G (α[j ↦ Y]) (j+1)` is the library's `roundFn` -/
theorem frontSumAfter_update {ℓ : ℕ} (G : (Fin ℓ → F) → F) (α : Fin ℓ → F) (j : Fin ℓ) (Y : F) :
    frontSumAfter G (Function.update α j Y) (j.val + 1) = roundFn G j.val α Y := by
  unfold frontSumAfter roundFn prefixCube roundPt
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine congrArg G (funext fun i => ?_)
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : i.val < j.val
    · simp [hi, Function.update_of_ne hij, show i.val < j.val + 1 by omega]
    · simp [hi, Fin.val_ne_of_ne hij, show ¬ i.val < j.val + 1 by omega]

/-- **The ε-round claim is affine in `ε`** (every field, every `ℓ`, every table/mask data):
`Σ_b Q_ε(b) = ε · res̃(τ) + Σ_b frontMask(b)`; the intercept does not depend on `ε`. -/
theorem frontSum0_affine (ℓ : ℕ) (ε : F) (τ α : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) :
    frontSumAfter (Qfront ℓ ε τ az bz cz M) α 0 =
      ε * mleEval (fun b => az b * bz b - cz b) τ + frontSumAfter (frontMask ℓ M) α 0 := by
  have hsplit : Qfront ℓ ε τ az bz cz M =
      fun X => ε * (eqPoly τ X * (mleEval az X * mleEval bz X - mleEval cz X)) +
        frontMask ℓ M X := rfl
  rw [hsplit, frontSumAfter_add,
    frontSumAfter_zero (fun X => ε * (eqPoly τ X * (mleEval az X * mleEval bz X - mleEval cz X)))]
  congr 1
  simp_rw [mleEval_bits]
  rw [← sum_eq_mleEval_comm, Finset.mul_sum]

end Generic

/-! ## R03.1 — the Boolean sum of the chosen polynomial (every characteristic) -/

section SumQ
variable {F : Type} [Field F]

/-- `Σ_b frontMask(b) = µ̃` (`ℓ ≥ 1`): only the round-0 mask polynomial has a nonzero sum -/
theorem sum_frontMask (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (α : Fin ℓ → F) (M : Fin (3 * ℓ + 1) → F) :
    frontSumAfter (frontMask ℓ M) α 0 = frontObsMu ℓ M := by
  have hcube := LinearCodes.SuffixMask.cube_sufMask_gen (V := Fin 2) 0 (fun v => ((v : ℕ) : F))
    Zook.Char2.Capstone.M01.sum_bitFin2 0 α (fun j y => frontUni ℓ M j.val y)
    (fun jj hjj => by rw [Zook.Char2.Capstone.M01.frontUni_sum, ite_eq_right (by omega)])
  rw [Zook.Char2.Capstone.M01.frontMask_eq, show frontSumAfter _ α 0 = _ from hcube]
  simp only [Nat.not_lt_zero, ite_false, zero_add]
  rw [LinearCodes.SuffixMask.sum_ite_val_eq 0
    (fun jj : Fin ℓ => frontUni ℓ M jj.val 0 + frontUni ℓ M jj.val 1), dif_pos (by omega),
    Zook.Char2.Capstone.M01.frontUni_sum, if_pos rfl]
  rfl

/-- **R03.1** `Σ_b Q(b) = ε·res̃(τ) + µ̃` for the chosen `Q = Qfront` -/
theorem sumQ : G06R2.R03.sumQ (F := F) := by
  intro ℓ hℓ ε τ α az bz cz M
  rw [frontSum0_affine, sum_frontMask ℓ hℓ α M]

end SumQ

/-! ## Univariate degree bookkeeping (z-lean `IOPKnowledge.RoundDegree`) -/

/-! ## R03.2 — every front round polynomial has degree `≤ 3` (every field) -/

section Degree
variable {F : Type} [Field F]

/-- coordinate degree pattern of a line moving only coordinate `j` -/
def lineDeg {ℓ : ℕ} (j i : Fin ℓ) : ℕ := if i = j then 1 else 0

theorem sum_lineDeg {ℓ : ℕ} (j : Fin ℓ) (s : Finset (Fin ℓ)) :
    ∑ i ∈ s, lineDeg j i = if j ∈ s then 1 else 0 :=
  Finset.sum_ite_eq' s j (fun _ => 1)

variable {ℓ : ℕ} (P : F → Fin ℓ → F) (j : Fin ℓ) (hP : ∀ i, Deg (lineDeg j i) (fun Y => P Y i))
include hP

theorem frontMask_deg3 (M : Fin (3 * ℓ + 1) → F) : Deg 3 (fun Y => frontMask ℓ M (P Y)) := by
  unfold frontMask
  refine Deg.sum Finset.univ fun jj => ?_
  have hx := hP jj
  have hin : Deg (3 * lineDeg j jj) (fun Y => frontUni ℓ M jj.val (P Y jj)) := by
    unfold frontUni maskBasis
    refine Deg.add (Deg.sum Finset.univ fun e => Deg.const_mul _ ?_) ?_
    · by_cases he : e.val = 0
      · simp only [he, ite_true]
        exact Deg.sub ((Deg.const _).mono (Nat.zero_le _)) ((Deg.const_mul _ hx).mono (by omega))
      · simp only [he, ite_false]
        exact Deg.sub ((hx.pow (e.val + 1)).mono (Nat.mul_le_mul_right _ (by omega)))
          (hx.mono (by omega))
    · by_cases h0 : jj.val = 0
      · simp only [h0, ite_true]
        exact (Deg.const_mul _ hx).mono (by omega)
      · simp only [h0, ite_false]
        exact (Deg.const _).mono (Nat.zero_le _)
  have hsuf : Deg (∑ l ∈ Finset.univ.filter (fun l : Fin ℓ => jj.val < l.val), lineDeg j l)
      (fun Y => suffixProd (P Y) jj.val) := Deg.prod _ fun l => hP l
  refine (Deg.mul hin hsuf).mono ?_
  rw [sum_lineDeg]
  by_cases hj : jj = j
  · subst hj
    simp [lineDeg]
  · simp only [lineDeg, hj, ite_false, mul_zero, zero_add]
    split_ifs <;> omega

end Degree

section RoundPoly
variable {F : Type} [Field F]

/-- a coordinate line `Y ↦ x[j ↦ Y]` has degree pattern `[i = j]` -/
theorem update_deg {ℓ : ℕ} (x : Fin ℓ → F) (j i : Fin ℓ) :
    Deg (lineDeg j i) (fun Y => Function.update x j Y i) := by
  by_cases hij : i = j
  · subst hij
    simpa only [lineDeg, ite_true, Function.update_self] using Deg.id
  · simpa only [lineDeg, hij, ite_false, Function.update_of_ne hij] using Deg.const (x i)

/-- **round polynomial** (explicit `Polynomial`): `Y ↦ Σ_{b} Q(α_{<j}, Y, b)` has `natDegree ≤ 3`,
for every prefix `α` (zeros included) and every table/mask data. From `RoundDegree.roundFn_deg`. -/
theorem round_poly (ℓ : ℕ) (ε : F) (τ : Fin ℓ → F) (az bz cz : (Fin ℓ → Fin 2) → F)
    (M : Fin (3 * ℓ + 1) → F) (α : Fin ℓ → F) (j : Fin ℓ) :
    ∃ p : Polynomial F, p.natDegree ≤ 3 ∧ ∀ Y,
      frontSumAfter (Qfront ℓ ε τ az bz cz M) (Function.update α j Y) (j.val + 1) = p.eval Y := by
  have degree (i : Fin ℓ) (x : Fin ℓ → F) :
      Deg 3 (fun y => Qfront ℓ ε τ az bz cz M (Function.update x i y)) := by
    let table (T) := (IOPKnowledge.TableExtension.aff_mleEval T i).degree x
    exact Deg.add (Deg.const_mul ε (Deg.mul ((IOPKnowledge.TableExtension.aff_eqPoly τ i).degree x)
      (Deg.sub (Deg.mul (table az) (table bz)) ((table cz).mono (by omega)))))
      (frontMask_deg3 _ i (update_deg x i) M)
  obtain ⟨p, hp, he⟩ := roundFn_deg _ degree j.isLt α
  exact ⟨p, hp, fun Y => by rw [frontSumAfter_update, he]⟩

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

end Zook.Char2.Capstone.R03
