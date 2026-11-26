import Zook.Char2.Model.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Completeness-supporting algebra

Honest algebraic identities the completeness proof will reuse (the full honest
run accepting is gated on the prover/verifier construction). -/
namespace Zook.Char2.Model
open scoped BigOperators
variable {F : Type} [Field F] {n : Nat}

/-- **Mask linearity (completeness C4).** The masked vector `u = r + λ·w`
evaluates linearly against any public form `a`:
`⟨a, r + λ·w⟩ = ⟨a, r⟩ + λ·⟨a, w⟩`. -/
theorem maskLinearity (a r w : Fin n → F) (lam : F) :
    (∑ i, a i * (r i + lam * w i)) = (∑ i, a i * r i) + lam * (∑ i, a i * w i) := by
  have h1 : (∑ i, a i * (r i + lam * w i)) = ∑ i, (a i * r i + lam * (a i * w i)) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : (∑ i, lam * (a i * w i)) = lam * ∑ i, a i * w i := by rw [Finset.mul_sum]
  rw [h1, Finset.sum_add_distrib, h2]

end Zook.Char2.Model
