import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card
import Review.IOPContract

/-!
Regression for nonempty extractor randomness in the repaired IOP contract.
The intentionally unsound one-round verifier accepts an impossible relation.
The contract must assign it knowledge error at least one; it cannot certify zero
error. ContractAuditBefore.lean.txt records the old empty-randomness loophole.
This tests the specification, not security of the Zook.Char2 implementation.
-/
namespace Zook.Char2.ContractAudit
open IOPContract

abbrev Sym (_ : Nat) := Unit
abbrev Len (_ : Nat) := 0
abbrev Rand (_ : Nat) := Unit

def alwaysAccept : IOP Unit Unit Sym Len Rand Unit where
  rounds := 1
  prover := fun _ _ _ _ _ => fun i => Fin.elim0 i
  verifier := fun _ _ => .done true

def impossible (_ _ : Unit) : Prop := False
instance (x w : Unit) : Decidable (impossible x w) := inferInstanceAs (Decidable False)

/-- A nonempty uniform sample space gives probability one to the sure event. -/
theorem nonempty_uniform_true (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    prob (Ω := Ω) (fun _ => true) = 1 := by
  simp [prob]

/-- Always accepting an impossible relation forces knowledge error at least one. -/
theorem alwaysAccept_error_at_least_one {κ : Nat → Unit → ℚ}
    (h : alwaysAccept.KnowledgeSound impossible κ) : 1 ≤ κ 1 () := by
  obtain ⟨C, hC, hNonempty, E, st, sound⟩ := h
  letI : Fintype C := hC
  letI : Nonempty C := hNonempty
  have never (x w : Unit) : decide (impossible x w) = false := rfl
  let pf0 : Seq (ProofString Sym Len) 0 := fun j => Fin.elim0 j
  let rho0 : Seq Rand 0 := fun j => Fin.elim0 j
  let message : ProofString Sym Len 1 := fun i => Fin.elim0 i
  let pf1 := pf0.snoc message
  have before : st.afterProver () 0 pf1 rho0 = false :=
    st.proverMoves () 0 pf0 rho0 (by decide) (st.empty () pf0 rho0) message
  have after : ∀ rho : Seq Rand 1, st.afterVerifier () 1 pf1 rho = true := by
    intro rho
    cases hs : st.afterVerifier () 1 pf1 rho with
    | true => rfl
    | false =>
      have rejected := st.full () pf1 rho hs
      change true = false at rejected
      contradiction
  have bound := sound () 0 (by decide) Unit Unit
    (fun _ => (pf1, rho0, ()))
    (fun _ _ _ _ i => Fin.elim0 i)
  simpa [condProb, never, before, after] using bound

theorem alwaysAccept_not_zero_sound :
    ¬ alwaysAccept.KnowledgeSound impossible (fun _ _ => 0) := by
  intro h
  have bound := alwaysAccept_error_at_least_one h
  norm_num at bound

#print axioms alwaysAccept_error_at_least_one
#print axioms alwaysAccept_not_zero_sound
end Zook.Char2.ContractAudit
