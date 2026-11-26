import Zook.Char2.Capstone.Work.R04
import Zook.Char2.Capstone.Field

/-!
# R05 — compressed round reconstruction in characteristic two

Task R05 ("Compressed round reconstruction in characteristic two"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2.R05`; every declaration carries an
explicit `[CharP F 2]` binder, and NO `Fintype F`). Rev 4 (coordinator, after this worker's rev-3
GF(2) counterexample): `R05.Target := front ∧ fold ∧ ((∃ a : F, a ≠ 0 ∧ a ≠ 1) → frontBij ∧ foldBij)`;
`frontBij` / `foldBij` unchanged.

The verifier receives a COMPRESSED message — front `(c0, c2, c3)`, fold `(c0, c2)` — and
reconstructs the linear coefficient from the running claim: `run = h(0) + h(1) = 2c0 + c1 + c2 (+ c3)
= c1 + c2 (+ c3)` in characteristic two, i.e. `c1 = run + c2 (+ c3)`. This is exactly the frozen
`frontStep` / `foldStep` (`InterfacesRev2`), and `R05.frontHat` / `R05.foldHat` are the same
formulas.

Delivered (namespace `Zook.Char2.Capstone.R05`).

1. **Reconstruction for ALL messages** (§1, every char-2 field, every `run`, every message,
   every challenge `Y` — `0` and `1` included):
   `frontHat_endpoints`, `foldHat_endpoints`, `frontStep_endpoints`, `foldStep_endpoints`,
   `frontStep_eq_frontHat`, `foldStep_eq_foldHat` (definitional), the explicit formulas
   `frontStep_zero/one`, `foldStep_zero/one`, the coefficient formulas `frontStep_eq_coeffs`,
   `foldStep_eq_coeffs` (any `c` with `c0 + Σc = run` and matching transmitted coefficients),
   degree certificates `frontStep_deg3`, `foldStep_deg2` (R03's `Deg`) and explicit Mathlib
   polynomials `frontStep_poly`, `foldStep_poly` (Schwartz–Zippel-ready for R06), and the frozen
   `front_holds : R05.front`, `fold_holds : R05.fold`.
2. **Compression bijection** (§2): uniqueness of the compressed message from FUNCTION values
   needs an evaluation point outside `{0, 1}`. `frontHat_inj`, `foldHat_inj`;
   `frontBij_of`, `foldBij_of`, `bij_of` under `∃ a : F, a ≠ 0 ∧ a ≠ 1`;
   and the exact characterisations `frontBij_iff`, `foldBij_iff`, `bij_iff` (the premise is
   necessary as well as sufficient).
3. **Frozen closure** (§3): `target : R05.Target` (rev 4) for EVERY char-2 field; instances
   `target_field128` (GF(2^128)) and `target_zmod2` (GF(2), where the bijection clause is vacuous).
4. **Documented controls** (§4): `not_frontBij_zmod2`, `not_foldBij_zmod2` — over `F = ZMod 2`
   the quadratic `Y² + Y` vanishes, so the compressed messages `(0,1,0)` and `(0,0,0)` (resp.
   `(0,1)` and `(0,0)`) both reconstruct the zero function with `run = 0`; `∃!` fails. This is why
   rev 4 puts the bijections under the field-size premise.

Reuse: Mathlib (`CharTwo`, `Polynomial`), integrated R03 (`Deg`), R04 (`frontStep_of_rep`,
`foldStep_of_rep`: re-derived here as a corollary check, `frontStep_of_rep'`). z-lean's sumcheck
package has no characteristic-two compressed-round lemma (searched `.lake/packages/sumcheck`); not
imported. No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open Zook.Char2.Bsm2
open G06R2
open Polynomial
open scoped BigOperators

namespace Zook.Char2.Capstone.R05

/-! ## 1. Reconstruction for arbitrary messages (characteristic two) -/

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

private theorem two_zero' : (2 : F) = 0 := CharTwo.two_eq_zero

/-- the verifier's step IS the reconstructed polynomial (definitional) -/
theorem frontStep_eq_frontHat (run : F) (msg : FrontMsg F) (Y : F) :
    frontStep run msg Y = R05.frontHat run msg Y := rfl

theorem foldStep_eq_foldHat (run : F) (msg : FoldMsg F) (Y : F) :
    foldStep run msg Y = R05.foldHat run msg Y := rfl

/-- every compressed front message reconstructs a cubic with endpoint sum `run` -/
theorem frontHat_endpoints (run : F) (msg : FrontMsg F) :
    R05.frontHat run msg 0 + R05.frontHat run msg 1 = run := by
  simp only [R05.frontHat]
  linear_combination (msg.1 + msg.2.1 + msg.2.2) * (two_zero' (F := F))

/-- every compressed fold message reconstructs a quadratic with endpoint sum `run` -/
theorem foldHat_endpoints (run : F) (msg : FoldMsg F) :
    R05.foldHat run msg 0 + R05.foldHat run msg 1 = run := by
  simp only [R05.foldHat]
  linear_combination (msg.1 + msg.2) * (two_zero' (F := F))

theorem frontStep_endpoints (run : F) (msg : FrontMsg F) :
    frontStep run msg 0 + frontStep run msg 1 = run := frontHat_endpoints run msg

theorem foldStep_endpoints (run : F) (msg : FoldMsg F) :
    foldStep run msg 0 + foldStep run msg 1 = run := foldHat_endpoints run msg

/-- zero challenge: the reconstructed value is the transmitted constant coefficient -/
theorem frontStep_zero (run : F) (msg : FrontMsg F) : frontStep run msg 0 = msg.1 := by
  simp [frontStep]

theorem foldStep_zero (run : F) (msg : FoldMsg F) : foldStep run msg 0 = msg.1 := by
  simp [foldStep]

/-- one challenge: the reconstructed value is `run + c0` -/
theorem frontStep_one (run : F) (msg : FrontMsg F) : frontStep run msg 1 = run + msg.1 := by
  simp only [frontStep]
  linear_combination (msg.2.1 + msg.2.2) * (two_zero' (F := F))

theorem foldStep_one (run : F) (msg : FoldMsg F) : foldStep run msg 1 = run + msg.1 := by
  simp only [foldStep]
  linear_combination msg.2 * (two_zero' (F := F))

/-- explicit coefficient formula: if `(c0, c2, c3)` were sent and `run = h(0) + h(1)` for
`h = Σ c_e Y^e`, the verifier's value at ANY challenge is `h(Y)` (`c1` recovered as
`run + c2 + c3`) -/
theorem frontStep_eq_coeffs (run : F) (msg : FrontMsg F) (c : Fin 4 → F)
    (hrun : c 0 + (c 0 + c 1 + c 2 + c 3) = run)
    (h0 : msg.1 = c 0) (h2 : msg.2.1 = c 2) (h3 : msg.2.2 = c 3) (Y : F) :
    frontStep run msg Y = ∑ e : Fin 4, c e * Y ^ (e : ℕ) := by
  simp only [frontStep, Fin.sum_univ_four, h0, h2, h3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [this]
  linear_combination Y * (-hrun) + (Y * (c 0 + c 2 + c 3)) * (two_zero' (F := F))

/-- explicit coefficient formula, fold stage (degree ≤ 2) -/
theorem foldStep_eq_coeffs (run : F) (msg : FoldMsg F) (c : Fin 3 → F)
    (hrun : c 0 + (c 0 + c 1 + c 2) = run)
    (h0 : msg.1 = c 0) (h2 : msg.2 = c 2) (Y : F) :
    foldStep run msg Y = ∑ e : Fin 3, c e * Y ^ (e : ℕ) := by
  simp only [foldStep, Fin.sum_univ_three, h0, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  linear_combination Y * (-hrun) + (Y * (c 0 + c 2)) * (two_zero' (F := F))

/-- R04's bridge is recovered from the explicit formula (consistency check with R04) -/
theorem frontStep_of_rep' (run : F) (msg : FrontMsg F) (h : F → F) (c1 : F)
    (hh : ∀ Y, h Y = msg.1 + c1 * Y + msg.2.1 * Y ^ 2 + msg.2.2 * Y ^ 3)
    (hrun : run = h 0 + h 1) (Y : F) : frontStep run msg Y = h Y :=
  Zook.Char2.Capstone.R04.frontStep_of_rep run msg h c1 hh hrun Y

theorem foldStep_of_rep' (run : F) (msg : FoldMsg F) (h : F → F) (c1 : F)
    (hh : ∀ Y, h Y = msg.1 + c1 * Y + msg.2 * Y ^ 2)
    (hrun : run = h 0 + h 1) (Y : F) : foldStep run msg Y = h Y :=
  Zook.Char2.Capstone.R04.foldStep_of_rep run msg h c1 hh hrun Y

/-- explicit polynomial (natDegree ≤ 3) of the reconstructed front round function -/
theorem frontStep_poly (run : F) (msg : FrontMsg F) :
    ∃ p : F[X], p.natDegree ≤ 3 ∧ ∀ Y, frontStep run msg Y = p.eval Y := by
  refine ⟨C msg.1 + C (run + msg.2.1 + msg.2.2) * X + C msg.2.1 * X ^ 2 + C msg.2.2 * X ^ 3,
    ?_, fun Y => by simp [frontStep]⟩
  have h1 : (C msg.1 : F[X]).natDegree ≤ 3 := by rw [natDegree_C]; omega
  have h2 : (C (run + msg.2.1 + msg.2.2) * X : F[X]).natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  have h3 : (C msg.2.1 * X ^ 2 : F[X]).natDegree ≤ 3 :=
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h4 : (C msg.2.2 * X ^ 3 : F[X]).natDegree ≤ 3 := natDegree_C_mul_X_pow_le _ _
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le h1 h2) h3) h4

/-- explicit polynomial (natDegree ≤ 2) of the reconstructed fold round function -/
theorem foldStep_poly (run : F) (msg : FoldMsg F) :
    ∃ p : F[X], p.natDegree ≤ 2 ∧ ∀ Y, foldStep run msg Y = p.eval Y := by
  refine ⟨C msg.1 + C (run + msg.2) * X + C msg.2 * X ^ 2, ?_, fun Y => by simp [foldStep]⟩
  have h1 : (C msg.1 : F[X]).natDegree ≤ 2 := by rw [natDegree_C]; omega
  have h2 : (C (run + msg.2) * X : F[X]).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  have h3 : (C msg.2 * X ^ 2 : F[X]).natDegree ≤ 2 := natDegree_C_mul_X_pow_le _ _
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h1 h2) h3

/-- degree certificate in R03's vocabulary -/
theorem frontStep_deg3 (run : F) (msg : FrontMsg F) :
    Zook.Char2.Capstone.R03.Deg 3 (frontStep run msg) := frontStep_poly run msg

theorem foldStep_deg2 (run : F) (msg : FoldMsg F) :
    Zook.Char2.Capstone.R03.Deg 2 (foldStep run msg) := foldStep_poly run msg

/-- **frozen `R05.front`** (every char-2 field, every message, every challenge) -/
theorem front_holds : R05.front (F := F) := fun run msg _ =>
  ⟨frontHat_endpoints run msg, rfl⟩

/-- **frozen `R05.fold`** -/
theorem fold_holds : R05.fold (F := F) := fun run msg _ =>
  ⟨foldHat_endpoints run msg, rfl⟩

/-! ## 2. The compression bijection -/

/-- with an evaluation point `a ∉ {0,1}`, the front reconstruction is injective in the message -/
theorem frontHat_inj {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (run : F) {m m' : FrontMsg F}
    (h : ∀ Y, R05.frontHat run m Y = R05.frontHat run m' Y) : m = m' := by
  obtain ⟨m0, m2, m3⟩ := m
  obtain ⟨n0, n2, n3⟩ := m'
  have e0 := h 0
  simp only [R05.frontHat] at e0
  simp at e0
  subst e0
  have ea := h a
  have eb := h (a + 1)
  simp only [R05.frontHat] at ea eb
  have hb0 : a + 1 ≠ 0 := by
    intro hb; apply ha1; linear_combination hb - (two_zero' (F := F))
  have k1 : a * (a + 1) * ((m2 - n2) + (m3 - n3) + (m3 - n3) * a) = 0 := by
    linear_combination ea + (m3 - n3) * a ^ 2 * (two_zero' (F := F))
  have k2 : (a + 1) * a * ((m2 - n2) + (m3 - n3) + (m3 - n3) * (a + 1)) = 0 := by
    linear_combination eb - ((m2 - n2) + (m3 - n3)) * (a + 1) * (two_zero' (F := F))
  have l1 : (m2 - n2) + (m3 - n3) + (m3 - n3) * a = 0 := by
    rcases mul_eq_zero.1 k1 with h | h
    · exact absurd h (mul_ne_zero ha0 hb0)
    · exact h
  have l2 : (m2 - n2) + (m3 - n3) + (m3 - n3) * (a + 1) = 0 := by
    rcases mul_eq_zero.1 k2 with h | h
    · exact absurd h (mul_ne_zero hb0 ha0)
    · exact h
  have d3 : m3 = n3 := by linear_combination l2 - l1
  subst d3
  have d2 : m2 = n2 := by linear_combination l1
  subst d2
  rfl

/-- with an evaluation point `a ∉ {0,1}`, the fold reconstruction is injective in the message -/
theorem foldHat_inj {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (run : F) {m m' : FoldMsg F}
    (h : ∀ Y, R05.foldHat run m Y = R05.foldHat run m' Y) : m = m' := by
  obtain ⟨m0, m2⟩ := m
  obtain ⟨n0, n2⟩ := m'
  have e0 := h 0
  simp only [R05.foldHat] at e0
  simp at e0
  subst e0
  have ea := h a
  simp only [R05.foldHat] at ea
  have hb0 : a + 1 ≠ 0 := by
    intro hb; apply ha1; linear_combination hb - (two_zero' (F := F))
  have k : a * (a + 1) * (m2 - n2) = 0 := by linear_combination ea
  have d2 : m2 - n2 = 0 := by
    rcases mul_eq_zero.1 k with h | h
    · exact absurd h (mul_ne_zero ha0 hb0)
    · exact h
  have : m2 = n2 := sub_eq_zero.1 d2
  subst this
  rfl

/-- R05.frontBij from an evaluation point outside `{0,1}` -/
theorem frontBij_of (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : R05.frontBij (F := F) := by
  obtain ⟨a, ha0, ha1⟩ := hF
  intro run c hc
  have hrep : ∀ Y, R05.frontHat run (c 0, c 2, c 3) Y = ∑ e : Fin 4, c e * Y ^ (e : ℕ) :=
    frontStep_eq_coeffs run (c 0, c 2, c 3) c hc rfl rfl rfl
  refine ⟨(c 0, c 2, c 3), hrep, fun m hm => ?_⟩
  exact frontHat_inj ha0 ha1 run (fun Y => (hm Y).trans (hrep Y).symm)

/-- R05.foldBij from an evaluation point outside `{0,1}` -/
theorem foldBij_of (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : R05.foldBij (F := F) := by
  obtain ⟨a, ha0, ha1⟩ := hF
  intro run c hc
  have hrep : ∀ Y, R05.foldHat run (c 0, c 2) Y = ∑ e : Fin 3, c e * Y ^ (e : ℕ) :=
    foldStep_eq_coeffs run (c 0, c 2) c hc rfl rfl
  refine ⟨(c 0, c 2), hrep, fun m hm => ?_⟩
  exact foldHat_inj ha0 ha1 run (fun Y => (hm Y).trans (hrep Y).symm)

/-- both bijections, for every char-2 field with an element outside `{0,1}` (i.e. `F ≠ GF(2)`) -/
theorem bij_of (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : R05.frontBij (F := F) ∧ R05.foldBij (F := F) :=
  ⟨frontBij_of hF, foldBij_of hF⟩

/-- over a char-2 field with only `0, 1`, `Y² + Y` vanishes everywhere -/
private theorem sq_add_self_of_small (hF : ¬ ∃ a : F, a ≠ 0 ∧ a ≠ 1) (Y : F) : Y ^ 2 + Y = 0 := by
  have hY : Y = 0 ∨ Y = 1 := by
    by_contra hc
    push Not at hc
    exact hF ⟨Y, hc.1, hc.2⟩
  rcases hY with rfl | rfl
  · simp
  · linear_combination (two_zero' (F := F))

/-- exact characterisation of `R05.frontBij` -/
theorem frontBij_iff : R05.frontBij (F := F) ↔ ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  refine ⟨fun hB => ?_, frontBij_of⟩
  by_contra hF
  obtain ⟨m, _, huniq⟩ := hB 0 (fun _ => 0) (by simp)
  have hz : ∀ Y, R05.frontHat 0 ((0 : F), (0 : F), (0 : F)) Y =
      ∑ e : Fin 4, (fun _ => (0 : F)) e * Y ^ (e : ℕ) := fun Y => by simp [R05.frontHat]
  have ho : ∀ Y, R05.frontHat 0 ((0 : F), (1 : F), (0 : F)) Y =
      ∑ e : Fin 4, (fun _ => (0 : F)) e * Y ^ (e : ℕ) := fun Y => by
    simp only [R05.frontHat, Finset.sum_const_zero, zero_mul, Finset.sum_const_zero]
    linear_combination sq_add_self_of_small hF Y
  have e1 := huniq _ hz
  have e2 := huniq _ ho
  have := congrArg (fun m : FrontMsg F => m.2.1) (e2.trans e1.symm)
  simp at this

/-- exact characterisation of `R05.foldBij` -/
theorem foldBij_iff : R05.foldBij (F := F) ↔ ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  refine ⟨fun hB => ?_, foldBij_of⟩
  by_contra hF
  obtain ⟨m, _, huniq⟩ := hB 0 (fun _ => 0) (by simp)
  have hz : ∀ Y, R05.foldHat 0 ((0 : F), (0 : F)) Y =
      ∑ e : Fin 3, (fun _ => (0 : F)) e * Y ^ (e : ℕ) := fun Y => by simp [R05.foldHat]
  have ho : ∀ Y, R05.foldHat 0 ((0 : F), (1 : F)) Y =
      ∑ e : Fin 3, (fun _ => (0 : F)) e * Y ^ (e : ℕ) := fun Y => by
    simp only [R05.foldHat, zero_mul, Finset.sum_const_zero]
    linear_combination sq_add_self_of_small hF Y
  have e1 := huniq _ hz
  have e2 := huniq _ ho
  have := congrArg (fun m : FoldMsg F => m.2) (e2.trans e1.symm)
  simp at this

/-- exact characterisation of the bijection clause: the rev-4 premise is necessary -/
theorem bij_iff : (R05.frontBij (F := F) ∧ R05.foldBij (F := F)) ↔ ∃ a : F, a ≠ 0 ∧ a ≠ 1 :=
  ⟨fun h => frontBij_iff.1 h.1, bij_of⟩

/-- **the frozen closure `G06R2.R05.Target` (rev 4)**, every field of characteristic two -/
theorem target : R05.Target (F := F) :=
  ⟨front_holds, fold_holds, bij_of⟩

/-- a char-2 field with more than two elements has an element outside `{0,1}` -/
theorem exists_ne_zero_one_of_card [Fintype F] (h : 2 < Fintype.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  classical
  by_contra hF
  push Not at hF
  have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [hF x hx]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have := this.trans (Finset.card_insert_le _ _)
  simp at this
  omega

end CharTwo

/-! ## 3. Instances of the frozen closure -/

/-- GF(2^128), where the bijection premise is discharged (`2^128 > 2`) -/
theorem target_field128 : R05.Target (F := Zook.Char2.Capstone.Field128) := target

/-- the field-size premise holds at GF(2^128), so both bijections hold there outright -/
theorem bij_field128 :
    R05.frontBij (F := Zook.Char2.Capstone.Field128) ∧ R05.foldBij (F := Zook.Char2.Capstone.Field128) :=
  bij_of (exists_ne_zero_one_of_card (by rw [Zook.Char2.Capstone.field128_fintype_card]; norm_num))

/-- GF(2): the closure holds (its bijection clause is vacuous there) -/
theorem target_zmod2 : R05.Target (F := ZMod 2) := target

/-! ## 4. Documented controls: the bijections fail over GF(2) -/

private theorem zmod2_small : ¬ ∃ a : ZMod 2, a ≠ 0 ∧ a ≠ 1 := by decide

theorem not_frontBij_zmod2 : ¬ R05.frontBij (F := ZMod 2) := fun h =>
  zmod2_small (frontBij_iff.1 h)

theorem not_foldBij_zmod2 : ¬ R05.foldBij (F := ZMod 2) := fun h =>
  zmod2_small (foldBij_iff.1 h)

end Zook.Char2.Capstone.R05
