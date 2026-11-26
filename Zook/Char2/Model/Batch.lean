import Zook.Char2.Model.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # η-batch aggregation (completeness)

Batching many linear claims into one with verifier weights `η`: the batched
form `∑ₖ ηₖ·aₖ` paired with `w` expands to the double sum of weighted terms.
Combined with per-relation satisfaction this is what the honest run reduces the
many R1CS rows to a single checked form. -/
namespace Zook.Char2.Model
open scoped BigOperators
variable {F : Type} [Field F] {m n : ℕ}

/-- The batched form `∑ₖ ηₖ·aₖ` paired with `w` expands pointwise:
`⟨∑ₖ ηₖ·aₖ, w⟩ = ∑ᵢ ∑ₖ ηₖ·(aₖᵢ·wᵢ)`. -/
theorem batchAggregate_pointwise (eta : Fin m → F) (a : Fin m → Fin n → F)
    (w : Fin n → F) :
    (∑ i, (∑ k, eta k * a k i) * w i) = ∑ i, ∑ k, eta k * (a k i * w i) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

end Zook.Char2.Model
