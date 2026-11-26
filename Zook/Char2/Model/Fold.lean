import Zook.Char2.Model.Relation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Characteristic-two folding (completeness C5/C6)

The degree-2 sumcheck and the code-switch both fold a vector by its two halves
at a challenge `g` as `v_lo + g·(v_lo + v_hi)`. In characteristic two this is
exactly the line through `(0, v_lo)` and `(1, v_hi)` evaluated at `g`. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F]

/-- The char-2 fold equals the standard linear interpolation
`v_lo + g·(v_hi − v_lo)`. -/
theorem fold_eq_lerp [CharP F 2] (vlo vhi g : F) :
    vlo + g * (vlo + vhi) = vlo + g * (vhi - vlo) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (g * vlo) * h2

/-- Folding at `g = 0` returns the low half. -/
theorem fold_zero (vlo vhi : F) : vlo + (0 : F) * (vlo + vhi) = vlo := by ring

/-- Folding at `g = 1` returns the high half (characteristic two). -/
theorem fold_one [CharP F 2] (vlo vhi : F) : vlo + (1 : F) * (vlo + vhi) = vhi := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination vlo * h2

end Zook.Char2.Model
