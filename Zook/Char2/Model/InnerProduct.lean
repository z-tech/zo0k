import Zook.Char2.Model.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Inner-product bilinearity (completeness support)

The linear-form pairing `⟨a, w⟩ = ∑ᵢ aᵢ·wᵢ` is bilinear: additive and
homogeneous in each argument. These feed the batch/mask completeness identities
(`⟨a, r+λw⟩` splits, `⟨∑ηa, w⟩` aggregates). -/
namespace Zook.Char2.Model
open scoped BigOperators
variable {F : Type} [Field F] {n : ℕ}

/-- Additive in the witness: `⟨a, w₁+w₂⟩ = ⟨a,w₁⟩ + ⟨a,w₂⟩`. -/
theorem inner_add_right (a w₁ w₂ : Fin n → F) :
    (∑ i, a i * (w₁ i + w₂ i)) = (∑ i, a i * w₁ i) + (∑ i, a i * w₂ i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Homogeneous in the witness: `⟨a, c·w⟩ = c·⟨a,w⟩`. -/
theorem inner_smul_right (c : F) (a w : Fin n → F) :
    (∑ i, a i * (c * w i)) = c * (∑ i, a i * w i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Additive in the form: `⟨a₁+a₂, w⟩ = ⟨a₁,w⟩ + ⟨a₂,w⟩`. -/
theorem inner_add_left (a₁ a₂ w : Fin n → F) :
    (∑ i, (a₁ i + a₂ i) * w i) = (∑ i, a₁ i * w i) + (∑ i, a₂ i * w i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Zook.Char2.Model
