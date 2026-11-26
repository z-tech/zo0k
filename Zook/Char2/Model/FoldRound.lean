import Zook.Char2.Model.Relation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-! # (c0,c2) round-message compression (completeness C5)

Each degree-2 folding-sumcheck round sends only `(c0, c2) = (h(0), leading)`.
In characteristic two the middle coefficient is recovered from the running
claim `running = h(0)+h(1)` via `c1 = running + c2`, so the two sent values plus
`running` pin down the whole round polynomial `h(X) = c0 + c1·X + c2·X²`. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F]

/-- With `running = h(0) + h(1) = (c0) + (c0 + c1 + c2)`, the middle coefficient
is `c1 = running + c2` (characteristic two). -/
theorem round_c1_recovery [CharP F 2] (c0 c1 c2 : F) :
    (c0 + (c0 + c1 + c2)) + c2 = c1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (c0 + c2) * h2

/-- The sent endpoint recovers `h(1)` from `running` and `c0 = h(0)`:
`h(1) = running + c0` in characteristic two. -/
theorem round_h1_recovery [CharP F 2] (c0 h1 : F) :
    (c0 + h1) + c0 = h1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination c0 * h2

end Zook.Char2.Model
