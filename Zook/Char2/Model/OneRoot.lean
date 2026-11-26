import Zook.Char2.Model.Relation
import Mathlib.Tactic.LinearCombination

/-! # One-root argument (soundness KS4)

The algebraic backbone of the challenge/batching soundness steps: a failed
constraint, viewed as a nonzero affine (or low-degree) function of the random
challenge, vanishes at only a bounded number of challenge values. Here is the
affine (degree-1) case, which the `t`, `η`, `λ`, `ζ` one-root arguments use. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F]

/-- A nonzero affine map `t ↦ a + b·t` (`b ≠ 0`) has at most one root: any two
roots coincide. (So a failed check survives the random challenge for ≤ 1 value.) -/
theorem affine_root_unique (a b y₁ y₂ : F) (hb : b ≠ 0)
    (h₁ : a + b * y₁ = 0) (h₂ : a + b * y₂ = 0) : y₁ = y₂ := by
  have hbe : b * y₁ = b * y₂ := by linear_combination h₁ - h₂
  exact mul_left_cancel₀ hb hbe

/-- Contrapositive form: if `b ≠ 0` and `y` is not the root `-(a/b)` then the
affine map does not vanish at `y`. -/
theorem affine_ne_zero_of_ne_root (a b y : F) (hb : b ≠ 0)
    (hy : y ≠ -(a / b)) : a + b * y ≠ 0 := by
  intro h
  apply hy
  have : b * y = b * (-(a / b)) := by
    rw [mul_neg, mul_div_cancel₀ a hb]; linear_combination h
  exact mul_left_cancel₀ hb this

end Zook.Char2.Model
