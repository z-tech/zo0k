import IOPKnowledge.CodecInterpolation
import Zook.Char2.Capstone.Work.R04
import Zook.Char2.Capstone.Field

/-!
# R05 — compressed round reconstruction in every field

Task R05 ("Compressed round reconstruction", originally in characteristic two), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2.R05`; NO `Fintype F`; the rev-3
`[CharP F 2]` binders were removed when the protocol was generalised to every field). Rev 4 (coordinator, after this worker's rev-3
GF(2) counterexample): `R05.Target := front ∧ fold ∧ ((∃ a : F, a ≠ 0 ∧ a ≠ 1) → frontBij ∧ foldBij)`;
`frontBij` / `foldBij` unchanged.

The verifier receives a COMPRESSED message — front `(c0, c2, c3)`, fold `(c0, c2)` — and
reconstructs the linear coefficient from the running claim: `run = h(0) + h(1) = 2c0 + c1 + c2 (+ c3)`,
i.e. `c1 = run - 2c0 - c2 (- c3)` (in characteristic two, `c1 = run + c2 (+ c3)`). This is exactly the frozen
`frontStep` / `foldStep` (`InterfacesRev2`), and `R05.frontHat` / `R05.foldHat` are the same
formulas.

Delivered (namespace `Zook.Char2.Capstone.R05`), for every field, every `run`, every
message and every challenge `Y` (`0` and `1` included): `frontStep_endpoints`,
`foldStep_endpoints` (`frontStep = frontHat` and `foldStep = foldHat` are definitional) and the
explicit Mathlib polynomials `frontStep_poly`, `foldStep_poly` (Schwartz–Zippel-ready for R06).
The frozen `R05.Target` is not proved here: the capstone does not use it.

Reuse: Mathlib `Polynomial`, integrated R04 (`frontStep_eq_decode`, `foldStep_eq_decode`) and
z-lean's `IOPKnowledge.RoundCodec`. z-lean's sumcheck
package has no compressed-round lemma (searched `.lake/packages/sumcheck`); not
imported. No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2 G06R2 Polynomial
open scoped BigOperators

namespace Zook.Char2.Capstone.R05

/-! ## 1. Reconstruction for arbitrary messages (every field) -/

section CharTwo
variable {F : Type} [Field F]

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

end CharTwo

end Zook.Char2.Capstone.R05
