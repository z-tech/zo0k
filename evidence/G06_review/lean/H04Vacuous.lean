import Bizook.Capstone.TargetsRev2
import Bizook.Capstone.Field

/-!
# G06 review — `H04.Target` is satisfiable by a model that is not Bizook (vacuity witness)

`G06R2.H04.Target mode model` takes the model family as a FREE argument (`ModelFamily128`) and
concludes only `Targets.capstoneFor (model P.toParams idx)`. Nothing ties `model` to
`mkModel P idx prover verifier (declaredLedger …)`, to the named extractor `E_B`, or to the named
simulator `simOf`.

The contract has no efficiency clause (`Review/IOPContract.lean`: "Running time is not
expressible"), so a one-round "satisfiability oracle" model (empty proof string; the verifier reads
nothing and outputs `decide (∃ w, Sat x w)`; the extractor searches the witness space) satisfies
the whole `Capstone` with all errors and budgets `0`. Hence `H04.Target mode satFamily` is a
THEOREM for every `mode`, independent of the Bizook construction.

Run: `lake env lean evidence/G06_review/lean/H04Vacuous.lean`
-/

open IOPContract Bizook.Bsm2 G06R2

namespace G06Review.H04Vacuous

open Bizook.Capstone

section Trivial
variable {F : Type} [Field F] [CharP F 2] {p q : ℕ}

theorem prob_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (b : Bool) :
    prob (fun _ : Ω => b) = if b then 1 else 0 := by
  cases b
  · simp [prob]
  · have h : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    simp [prob, h.ne']

/-- the "satisfiability oracle" candidate (data only) -/
noncomputable abbrev satModel (cs : Generic.ConstraintSystem F p q) : Generic.Candidate F cs := by
  classical
  exact
  { len := fun _ => 0
    Rand := fun _ => Unit
    Coins := Unit
    protocol :=
      { rounds := 1
        prover := fun _ _ _ _ _ => fun i => i.elim0
        verifier := fun x _ => .done (decide (∃ w, cs.Sat x w)) }
    coinsFinite := inferInstance
    coinsNonempty := inferInstance
    randomFinite := fun _ => inferInstance
    randomNonempty := fun _ => inferInstance
    relationDecidable := fun _ _ => Classical.dec _
    bounds := { knowledgeError := fun _ _ => 0, privacyError := fun _ => 0,
                queries := fun _ _ => 0 }
    budgets := { knowledge := fun _ => 0, privacy := fun _ => 0 } }

theorem satModel_capstone (cs : Generic.ConstraintSystem F p q) :
    Generic.Targets.capstoneFor (satModel cs) := by
  classical
  apply ProofTargets.Model.capstone_of_parts
  · -- completeness: the decision is `decide (∃ w, Sat x w)`, true on the relation
    intro x w hw
    have hex : ∃ w, cs.Sat x w := ⟨w, hw⟩
    simp [IOP.decision, Query.run, prob, hex]
  · -- knowledge soundness: extractor = witness search, state = "x is satisfiable"
    refine ⟨Unit, inferInstance, inferInstance,
      fun x _ _ => if h : ∃ w, cs.Sat x w then h.choose else 0,
      { afterVerifier := fun x i _ _ => decide (0 < i ∧ ∃ w, cs.Sat x w)
        afterProver := fun x i _ _ => decide (0 < i ∧ ∃ w, cs.Sat x w)
        empty := by intro x pf ρ; simp
        proverMoves := by intro x i pf ρ _ h s; simpa using h
        full := by
          intro x pf ρ h
          simp only [decide_eq_false_iff_not, not_and, not_exists] at h
          have h' := h (by show 0 < 1; omega)
          simp only [IOP.decision, Query.run, decide_eq_false_iff_not, not_exists]
          exact h' }, ?_⟩
    intro x n hn T _ _ Aux P₁ P₂
    by_cases h : ∃ w, cs.Sat x w
    · simp [condProb, h, h.choose_spec]
    · simp [condProb, h]
  · -- zero knowledge with error 0: the view is `(x, ρ, no answers)` and `ρ` is unique
    refine ⟨Unit, inferInstance, inferInstance, fun x _ => (x, fun _ => (), fun _ _ => none), ?_⟩
    intro x w _ test
    have hv : ∀ (c : Unit) (ρ : Seq (fun _ => Unit) 1),
        (IOP.view (satModel cs).protocol x w c ρ) = (x, fun _ => (), fun _ _ => none) := by
      intro c ρ
      simp only [IOP.view, Query.run]
    simp only [prob, hv]
    by_cases ht : test (x, fun _ => (), fun _ _ => none) = true
    · simp [ht]
    · simp [ht]
  · -- query bound 0
    intro x ρ pf j
    simp [Query.run]
  · -- bounds and budgets all zero
    intro x
    simp

end Trivial

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- **Vacuity witness.** For EVERY G-4 mode, `H04.Target` holds for a model family that ignores
`P` and is not the Bizook construction. -/
theorem h04_target_satisfied_by_satModel (mode : G4Mode) :
    H04.Target mode (fun {_p _q} _P idx => satModel (F := Field128) idx.denote) := by
  intro p q P idx _ _ _
  exact satModel_capstone idx.denote

end G06Review.H04Vacuous

#print axioms G06Review.H04Vacuous.satModel_capstone
#print axioms G06Review.H04Vacuous.h04_target_satisfied_by_satModel
