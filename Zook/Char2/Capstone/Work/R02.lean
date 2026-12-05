import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R01
import Zook.Char2.Capstone.Work.I01

import IOPKnowledge.PolynomialTest

namespace Zook.Char2.Capstone.R02
open Finset MvPolynomial IOPContract IOPKnowledge.PolynomialTest
open Zook.Char2.Bsm2 Zook.Char2.Capstone.R1CSIndex

section Residual

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- The residual MLE has total degree `≤ ℓ = ell p q` (multilinear in `ℓ` variables). -/
theorem residualMLE_totalDegree_le (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) :
    (residualMLE cs x (pow2Witness w)).totalDegree ≤ ell p q :=
  totalDegree_le_of_degreeOf_le_one _
    (residualMLE_degreeOf_le cs x (pow2Witness w))

/-- **R02 (frozen target, rev 3).** Nonzero residual MLE ⇒ `Pr_τ[res̃(τ) = 0] ≤ ℓ/|F|`,
`τ` uniform on all of `Fin ℓ → F`. -/
theorem target : G06R2.R02.Target (F := F) (p := p) (q := q) := fun cs x w hne =>
  (prob_eval_eq_zero_le _ hne).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast residualMLE_totalDegree_le cs x w)
      (Nat.cast_nonneg _))

/-- Same bound from `¬ Sat` (R01 `satIff`: nonzero vector ⇔ nonzero MLE). -/
theorem prob_residual_le_of_not_sat (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (hns : ¬ cs.Sat x w) :
    prob (fun τ : Fin (ell p q) → F =>
        decide (MvPolynomial.eval τ (residualMLE cs x (pow2Witness w)) = 0)) ≤
      (ell p q : ℚ) / Fintype.card F :=
  target cs x w fun h => hns ((R01.satIff cs x w).mpr h)

end Residual

end Zook.Char2.Capstone.R02
