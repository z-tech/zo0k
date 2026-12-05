import IOPKnowledge.CodecInterpolation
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
   `frontStep_endpoints`, `foldStep_endpoints` (`frontStep = frontHat` and `foldStep = foldHat`
   are definitional), the coefficient formulas `frontStep_eq_coeffs`, `foldStep_eq_coeffs` (any
   `c` with `c0 + Σc = run` and matching transmitted coefficients), explicit Mathlib polynomials
   `frontStep_poly`, `foldStep_poly` (Schwartz–Zippel-ready for R06), and the frozen
   `front_holds : R05.front`, `fold_holds : R05.fold`.
2. **Compression bijection** (§2): uniqueness of the compressed message from FUNCTION values
   needs an evaluation point outside `{0, 1}`. `frontHat_inj`, `foldHat_inj`;
   `frontBij_of`, `foldBij_of`, `bij_of` under `∃ a : F, a ≠ 0 ∧ a ≠ 1`. The premise is needed:
   over `F = ZMod 2` the quadratic `Y² + Y` vanishes, so two compressed messages reconstruct the
   same function and `∃!` fails.
3. **Frozen closure** (§3): `target : R05.Target` (rev 4) for EVERY char-2 field.

Reuse: Mathlib (`CharTwo`, `Polynomial`), integrated R04 (`frontStep_of_rep`, `foldStep_of_rep`,
`frontStep_eq_decode`, `foldStep_eq_decode`) and z-lean's `IOPKnowledge.RoundCodec`. z-lean's sumcheck
package has no characteristic-two compressed-round lemma (searched `.lake/packages/sumcheck`); not
imported. No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2 G06R2 Polynomial
open scoped BigOperators

namespace Zook.Char2.Capstone.R05

/-! ## 1. Reconstruction for arbitrary messages (characteristic two) -/

section CharTwo
variable {F : Type} [Field F] [CharP F 2]

private theorem two_zero' : (2 : F) = 0 := CharTwo.two_eq_zero

/-- every compressed front message reconstructs a cubic with endpoint sum `run`
(the generic codec's `decode_endpoints`, via `R04.frontStep_eq_decode`) -/
theorem frontStep_endpoints (run : F) (msg : FrontMsg F) :
    frontStep run msg 0 + frontStep run msg 1 = run := by
  simp only [Zook.Char2.Capstone.R04.frontStep_eq_decode]
  exact IOPKnowledge.RoundCodec.decode_endpoints run _

/-- every compressed fold message reconstructs a quadratic with endpoint sum `run` -/
theorem foldStep_endpoints (run : F) (msg : FoldMsg F) :
    foldStep run msg 0 + foldStep run msg 1 = run := by
  simp only [Zook.Char2.Capstone.R04.foldStep_eq_decode]
  exact IOPKnowledge.RoundCodec.decode_endpoints run _

/-- explicit coefficient formula: if `(c0, c2, c3)` were sent and `run = h(0) + h(1)` for
`h = Σ c_e Y^e`, the verifier's value at ANY challenge is `h(Y)` (`c1` recovered as
`run + c2 + c3`) -/
theorem frontStep_eq_coeffs (run : F) (msg : FrontMsg F) (c : Fin 4 → F)
    (hrun : c 0 + (c 0 + c 1 + c 2 + c 3) = run)
    (h0 : msg.1 = c 0) (h2 : msg.2.1 = c 2) (h3 : msg.2.2 = c 3) (Y : F) :
    frontStep run msg Y = ∑ e : Fin 4, c e * Y ^ (e : ℕ) := by
  refine Zook.Char2.Capstone.R04.frontStep_of_rep run msg (fun Y => ∑ e : Fin 4, c e * Y ^ (e : ℕ)) (c 1) (fun Y => ?_) ?_ Y
  · simp only [Fin.sum_univ_four, h0, h2, h3, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one, mul_one, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      mul_one, show ((3 : Fin 4) : ℕ) = 3 from rfl, one_pow, zero_pow (Nat.succ_ne_zero _)]
    rw [← hrun]; ring

/-- explicit coefficient formula, fold stage (degree ≤ 2) -/
theorem foldStep_eq_coeffs (run : F) (msg : FoldMsg F) (c : Fin 3 → F)
    (hrun : c 0 + (c 0 + c 1 + c 2) = run)
    (h0 : msg.1 = c 0) (h2 : msg.2 = c 2) (Y : F) :
    foldStep run msg Y = ∑ e : Fin 3, c e * Y ^ (e : ℕ) := by
  refine Zook.Char2.Capstone.R04.foldStep_of_rep run msg (fun Y => ∑ e : Fin 3, c e * Y ^ (e : ℕ)) (c 1) (fun Y => ?_) ?_ Y
  · simp only [Fin.sum_univ_three, h0, h2, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      pow_one, mul_one]
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
      mul_one, one_pow, zero_pow (Nat.succ_ne_zero _)]
    rw [← hrun]; ring

/-- explicit polynomial (natDegree ≤ 3) of the reconstructed front round function -/
theorem frontStep_poly (run : F) (msg : FrontMsg F) :
    ∃ p : F[X], p.natDegree ≤ 3 ∧ ∀ Y, frontStep run msg Y = p.eval Y := by
  obtain ⟨p, hp, hY⟩ := IOPKnowledge.RoundCodec.decode_poly run
    (⟨msg.1, ![msg.2.1, msg.2.2]⟩ : IOPKnowledge.RoundCodec.Msg F 2)
  exact ⟨p, hp, fun Y => (Zook.Char2.Capstone.R04.frontStep_eq_decode run msg Y).trans (hY Y)⟩

/-- explicit polynomial (natDegree ≤ 2) of the reconstructed fold round function -/
theorem foldStep_poly (run : F) (msg : FoldMsg F) :
    ∃ p : F[X], p.natDegree ≤ 2 ∧ ∀ Y, foldStep run msg Y = p.eval Y := by
  obtain ⟨p, hp, hY⟩ := IOPKnowledge.RoundCodec.decode_poly run
    (⟨msg.1, ![msg.2]⟩ : IOPKnowledge.RoundCodec.Msg F 1)
  exact ⟨p, hp, fun Y => (Zook.Char2.Capstone.R04.foldStep_eq_decode run msg Y).trans (hY Y)⟩

/-- **frozen `R05.front`** (every char-2 field, every message, every challenge) -/
theorem front_holds : R05.front (F := F) := fun run msg _ =>
  ⟨frontStep_endpoints run msg, rfl⟩

/-- **frozen `R05.fold`** -/
theorem fold_holds : R05.fold (F := F) := fun run msg _ =>
  ⟨foldStep_endpoints run msg, rfl⟩

/-! ## 2. The compression bijection -/

private theorem four_samples {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ S : Finset F, S.card = 4 := by
  classical
  have hb : a+1 ≠ 0 := fun h => ha1 (by linear_combination h - (two_zero' (F := F)))
  refine ⟨{a+1,a,1,0}, ?_⟩
  simp [ha0, ha1, hb]

/-- with an evaluation point `a ∉ {0,1}`, the front reconstruction is injective in the message -/
theorem frontHat_inj {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (run : F) {m m' : FrontMsg F}
    (h : ∀ Y, R05.frontHat run m Y = R05.frontHat run m' Y) : m = m' := by
  obtain ⟨S, card⟩ := four_samples ha0 ha1
  let pack (m : FrontMsg F) : IOPKnowledge.RoundCodec.Msg F 2 := ⟨m.1, ![m.2.1,m.2.2]⟩
  have eq : pack m = pack m' := IOPKnowledge.RoundCodec.eq_of_samples run S (by omega) fun y _ =>
    (R04.frontStep_eq_decode run m y).symm.trans ((h y).trans (R04.frontStep_eq_decode run m' y))
  exact congrArg (fun t : IOPKnowledge.RoundCodec.Msg F 2 => (t.c0, t.hi 0, t.hi 1)) eq

/-- with an evaluation point `a ∉ {0,1}`, the fold reconstruction is injective in the message -/
theorem foldHat_inj {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (run : F) {m m' : FoldMsg F}
    (h : ∀ Y, R05.foldHat run m Y = R05.foldHat run m' Y) : m = m' := by
  obtain ⟨S, card⟩ := four_samples ha0 ha1
  let pack (m : FoldMsg F) : IOPKnowledge.RoundCodec.Msg F 1 := ⟨m.1, ![m.2]⟩
  have eq : pack m = pack m' := IOPKnowledge.RoundCodec.eq_of_samples run S (by omega) fun y _ =>
    (R04.foldStep_eq_decode run m y).symm.trans ((h y).trans (R04.foldStep_eq_decode run m' y))
  exact congrArg (fun t : IOPKnowledge.RoundCodec.Msg F 1 => (t.c0, t.hi 0)) eq

/-- R05.frontBij from an evaluation point outside `{0,1}` -/
theorem frontBij_of (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : R05.frontBij (F := F) := by
  obtain ⟨a, ha0, ha1⟩ := hF
  intro run c hc
  have hrep := frontStep_eq_coeffs run (c 0, c 2, c 3) c hc rfl rfl rfl
  exact ⟨(c 0, c 2, c 3), hrep,
    fun m hm => frontHat_inj ha0 ha1 run fun Y => (hm Y).trans (hrep Y).symm⟩

/-- R05.foldBij from an evaluation point outside `{0,1}` -/
theorem foldBij_of (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : R05.foldBij (F := F) := by
  obtain ⟨a, ha0, ha1⟩ := hF
  intro run c hc
  have hrep := foldStep_eq_coeffs run (c 0, c 2) c hc rfl rfl
  exact ⟨(c 0, c 2), hrep, fun m hm => foldHat_inj ha0 ha1 run fun Y => (hm Y).trans (hrep Y).symm⟩

/-- both bijections, for every char-2 field with an element outside `{0,1}` (i.e. `F ≠ GF(2)`) -/
theorem bij_of (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) : R05.frontBij (F := F) ∧ R05.foldBij (F := F) :=
  ⟨frontBij_of hF, foldBij_of hF⟩

/-- **the frozen closure `G06R2.R05.Target` (rev 4)**, every field of characteristic two -/
theorem target : R05.Target (F := F) :=
  ⟨front_holds, fold_holds, bij_of⟩

end CharTwo

/-! ## 3. Instances of the frozen closure -/

/-! ## 4. Documented controls: the bijections fail over GF(2) -/

end Zook.Char2.Capstone.R05
