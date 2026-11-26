import Zook.Char2.Model.Relation
import Mathlib.Algebra.CharP.Lemmas

/-! # Frobenius additivity on sums (code 𝔽₂-linearity support)

In characteristic two, squaring is additive over finite sums:
`(∑ᵢ aᵢ)² = ∑ᵢ aᵢ²`. This underlies the LCH14 encoding being 𝔽₂-linear (so the
code is a linear code) and the membership squaring chain. -/
namespace Zook.Char2.Model
variable {F : Type} [Field F] [CharP F 2]

private instance : ExpChar F 2 := .prime Nat.prime_two

/-- `(∑ᵢ aᵢ)² = ∑ᵢ aᵢ²` in characteristic two. -/
theorem sum_sq {n : ℕ} (a : Fin n → F) : (∑ i, a i) ^ 2 = ∑ i, (a i) ^ 2 :=
  sum_pow_char 2 Finset.univ a

end Zook.Char2.Model
