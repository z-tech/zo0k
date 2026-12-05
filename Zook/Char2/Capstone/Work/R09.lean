import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R02

/-!
# R09 — extracted witness and the original relation (round 1 = G04 `hsome`, on `wpart`)

Task R09 ("Extracted-source public-input and R1CS recovery"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (namespace `G06R2.R09`):

```
open Classical in
def Target (cs) (l0 : LevelShape) : Prop :=
  ∀ x V, ¬ cs.Sat x (wpart l0 q V) →
    prob (fun τ => decide (C1leaf cs x (wpart l0 q V) τ)) ≤ ℓ / |F|
```

Proof route. `C1leaf cs x w τ` is by definition `eval τ (residualMLE cs x (pow2Witness w)) = 0`;
`¬ Sat ⇒ residualMLE ≠ 0` is R01 `satIff`; the Schwartz–Zippel bound `ℓ/|F|` over the full coin
space `Fin ℓ → F` is R02 (`prob_residual_le_of_not_sat`). The only bridge is the `Decidable`
instance: the frozen target decides `C1leaf` classically, R02 through `DecidableEq F`
(`prob_congr_iff`, instance-independent).

Delivered (namespace `Zook.Char2.Capstone.R09`).

* `prob_C1leaf_le_of_not_sat` — the bound for an ARBITRARY committed witness `w : Fin q → F`
  (the `wpart` structure is not needed for the bound; field elements, no Boolean restriction),
  which is what the capstone consumes. `target` for the frozen `G06R2.R09.Target` is not
  assembled here.

No `sorry`, no `axiom`, no `native_decide`. No new hypotheses beyond the frozen premise `¬ Sat`.
-/

open Zook.Char2.Bsm2 G06R2 Zook.Char2.Capstone.R1CSIndex IOPContract Matrix
open scoped BigOperators

namespace Zook.Char2.Capstone.R09

section Prob
variable {Ω : Type} [Fintype Ω]

/-- `prob` of a decided predicate depends only on the predicate up to `↔`, for any instances. -/
theorem prob_congr_iff {P Q : Ω → Prop} {iP : ∀ ω, Decidable (P ω)} {iQ : ∀ ω, Decidable (Q ω)}
    (h : ∀ ω, P ω ↔ Q ω) :
    prob (fun ω => decide (P ω)) = prob (fun ω => decide (Q ω)) :=
  congrArg prob (funext fun ω => decide_eq_decide.mpr (h ω))

end Prob

section Bound
variable {F : Type} [Field F] [Fintype F] {p q : ℕ}

open Classical in
/-- R09 bound for an ARBITRARY committed witness `w` (arbitrary field values). -/
theorem prob_C1leaf_le_of_not_sat (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (w : Fin q → F) (hns : ¬ cs.Sat x w) :
    prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x w τ)) ≤
      (ell p q : ℚ) / Fintype.card F :=
  (prob_congr_iff (fun _ => Iff.rfl)).trans_le (R02.prob_residual_le_of_not_sat cs x w hns)

end Bound

end Zook.Char2.Capstone.R09
