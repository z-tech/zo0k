import Review.IOPContract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Shared proof-work interface for Zook and Zook.Char2.

These are typed goals, not security assumptions or completed protocol instances.
The relation and field-symbol alphabet are fixed by the Model type parameters.
An oracle array must occupy its actual positions, not one oversized symbol.
The budgets are mathematical IOP budgets; their concrete cryptographic and QROM
calibration is a separate obligation. No production Model is constructed here. -/
namespace ProofTargets
open IOPContract
open scoped BigOperators

structure Bounds (Stmt : Type) where
  knowledgeError : Nat → Stmt → ℚ
  privacyError : Stmt → ℚ
  queries : Nat → Stmt → Nat

structure Budgets (Stmt : Type) where
  knowledge : Stmt → ℚ
  privacy : Stmt → ℚ

/-- Protocol data only. No completeness, extraction or simulation evidence. -/
structure Model (F Stmt Wit : Type) (R : Stmt → Wit → Prop) where
  len : Nat → Nat
  Rand : Nat → Type
  Coins : Type
  protocol : IOP Stmt Wit (fun _ => F) len Rand Coins
  coinsFinite : Fintype Coins
  coinsNonempty : Nonempty Coins
  randomFinite : ∀ j, Fintype (Rand j)
  randomNonempty : ∀ j, Nonempty (Rand j)
  relationDecidable : ∀ x w, Decidable (R x w)
  bounds : Bounds Stmt
  budgets : Budgets Stmt

namespace Model
variable {F Stmt Wit : Type} {R : Stmt → Wit → Prop}

def Completeness (m : Model F Stmt Wit R) : Prop :=
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  m.protocol.Complete R

def KnowledgeSoundness (m : Model F Stmt Wit R) : Prop :=
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  m.protocol.KnowledgeSound R m.bounds.knowledgeError

def HonestVerifierZK (m : Model F Stmt Wit R) : Prop :=
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  m.protocol.ZeroKnowledge R m.bounds.privacyError

def QueryBound (m : Model F Stmt Wit R) : Prop :=
  m.protocol.QueryComplexity m.bounds.queries

/-- Excludes negative or vacuous error budgets; not a concrete security level. -/
def BoundsValid (m : Model F Stmt Wit R) : Prop :=
  ∀ x,
    (∀ j : Fin m.protocol.rounds, 0 ≤ m.bounds.knowledgeError (j.val + 1) x) ∧
    0 ≤ m.bounds.privacyError x ∧
    0 ≤ m.budgets.knowledge x ∧ m.budgets.knowledge x < 1 ∧
    0 ≤ m.budgets.privacy x ∧ m.budgets.privacy x < 1 ∧
    (∑ j : Fin m.protocol.rounds, m.bounds.knowledgeError (j.val + 1) x) ≤
      m.budgets.knowledge x ∧
    m.bounds.privacyError x ≤ m.budgets.privacy x

def Contract (m : Model F Stmt Wit R) : Prop :=
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  m.protocol.Fulfils R m.bounds.knowledgeError m.bounds.privacyError m.bounds.queries

/-- Intended mathematical IOP capstone for a SPECIFIC implemented Model. -/
def Capstone (m : Model F Stmt Wit R) : Prop :=
  m.Contract ∧ m.BoundsValid

/-- Mechanical assembly only. The substantive five premises must be proved for
the concrete protocol; this theorem supplies none of their security arguments. -/
theorem capstone_of_parts (m : Model F Stmt Wit R)
    (complete : m.Completeness) (sound : m.KnowledgeSoundness)
    (zk : m.HonestVerifierZK) (queries : m.QueryBound) (bounds : m.BoundsValid) :
    m.Capstone := by
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  exact ⟨⟨complete, sound, zk, queries⟩, bounds⟩

end Model
end ProofTargets
