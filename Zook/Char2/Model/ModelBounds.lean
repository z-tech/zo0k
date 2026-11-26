import Review.ProofTargets
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # `Bounds`/`Budgets` packaging and the budget-sum arithmetic

Helpers toward the `BoundsValid` premise: build the `Bounds`/`Budgets` records
the `ProofTargets.Model` bundle needs, and the arithmetic that a sum of
per-round errors each bounded by `ε` is bounded by `rounds·ε` (so a per-round
`κ_i ≤ ε` gives the budget inequality `∑ κ_i ≤ rounds·ε`). -/
namespace Zook.Char2.Model
open ProofTargets

/-- Package per-round error / privacy / query functions into `Bounds`. -/
def mkBounds {Stmt : Type} (ke : Nat → Stmt → ℚ) (pe : Stmt → ℚ)
    (q : Nat → Stmt → Nat) : Bounds Stmt :=
  { knowledgeError := ke, privacyError := pe, queries := q }

/-- Package knowledge / privacy budget functions into `Budgets`. -/
def mkBudgets {Stmt : Type} (k p : Stmt → ℚ) : Budgets Stmt :=
  { knowledge := k, privacy := p }

/-- A sum of `rounds` per-round errors each `≤ ε` is `≤ rounds·ε`. -/
theorem sum_le_card_mul {rounds : ℕ} {ke : Fin rounds → ℚ} {ε : ℚ}
    (h : ∀ j, ke j ≤ ε) : (∑ j, ke j) ≤ rounds * ε := by
  calc (∑ j, ke j) ≤ ∑ _j : Fin rounds, ε := Finset.sum_le_sum (fun j _ => h j)
    _ = rounds * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Zook.Char2.Model
