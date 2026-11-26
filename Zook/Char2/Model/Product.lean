import Zook.Char2.Model.Relation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Product-triple linearization (completeness C3)

The algebraic identity behind the batched product check: with an honest triple
and the honest blinded response, the verifier's quadratic check collapses to a
linear one. Used in completeness (honest acceptance) and mirrored in soundness
(the one-root argument). -/
namespace Zook.Char2.Model
variable {F : Type} [Field F]

/-- For a general triple `w[l]·w[r] = w[o]` with blinder `ρ`, auxiliary
`π = ρ·w[r]` and response `z = ρ + t·w[l]`, the check linearizes:
`z·w[r] − π = t·w[o]`. -/
theorem productLinearize (wl wr wo rho t z pi : F)
    (hprod : wl * wr = wo) (hz : z = rho + t * wl) (hpi : pi = rho * wr) :
    z * wr - pi = t * wo := by
  subst hz hpi; rw [← hprod]; ring

/-- Squaring special case (`l = r`): with `σ = ρ²` and `z = ρ + t·x`, in
characteristic two the cross term `2·ρ·x` vanishes, so `z² − σ = t²·x²` — the
honest square response. -/
theorem squareLinearize [CharP F 2] (x rho t z sigma : F)
    (hsig : sigma = rho ^ 2) (hz : z = rho + t * x) :
    z ^ 2 - sigma = t ^ 2 * x ^ 2 := by
  subst hz hsig
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (rho * t * x) * h2

end Zook.Char2.Model
