import Mathlib.Algebra.Polynomial.Roots

/-! # Schwartz–Zippel backbone (soundness KS3)

A low-degree polynomial identity that fails holds at only a bounded number of
challenge values. This is the algebraic core of the product/square soundness
steps (degree 1 for the general product, degree 2 for the square) and of the
`t`/`η`/`λ`/`ζ` one-root arguments; chaining it into a per-round `κ_i` over the
uniform challenge distribution is part of the (research-grade) soundness proof. -/
namespace Zook.Char2.Model
open Polynomial
variable {F : Type} [Field F]

/-- A univariate polynomial over a field has at most `natDegree` roots. -/
theorem card_roots_le_natDegree (p : F[X]) :
    Multiset.card p.roots ≤ p.natDegree :=
  Polynomial.card_roots' p

/-- A polynomial of degree ≤ d has at most d roots — the count the product
(d = 1) and square (d = 2) one-root arguments use. -/
theorem card_roots_le_of_natDegree_le (p : F[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    Multiset.card p.roots ≤ d :=
  le_trans (Polynomial.card_roots' p) hd

end Zook.Char2.Model
