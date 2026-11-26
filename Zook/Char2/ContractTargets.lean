import Review.ProofTargets
import Zook.Char2.Relation
import Mathlib.Algebra.CharP.Defs

/-! Fixed-relation target templates. NO concrete `Zook.Char2.model` exists yet.
The eventual implementation must construct that named model from the audited
packed frontend, and prove schedule/query-view agreement before its capstone.
An arbitrary witness to `Candidate` is not the requested implementation.
In particular, do not close the project with brute-force satisfiability, reveal
the witness as a giant oracle symbol, or assume Fulfils as a structure field.
-/
namespace Zook.Char2

abbrev Candidate (F : Type) [Field F] [CharP F 2] (n m : Nat) :=
  ProofTargets.Model F (Relation.Circuit F n m) (Fin n → F)
  (Relation.Holds (F := F) (n := n) (m := m))

namespace Targets
variable {F : Type} [Field F] [CharP F 2] {n m : Nat}

/-- C01-C05 become theorem statements about the named real `Zook.Char2.model` only
after its construction. These definitions are not existential existence goals. -/
def completenessFor (candidate : Candidate F n m) : Prop := candidate.Completeness
def knowledgeFor (candidate : Candidate F n m) : Prop := candidate.KnowledgeSoundness
def privacyFor (candidate : Candidate F n m) : Prop := candidate.HonestVerifierZK
def queriesFor (candidate : Candidate F n m) : Prop := candidate.QueryBound
def budgetsFor (candidate : Candidate F n m) : Prop := candidate.BoundsValid
def capstoneFor (candidate : Candidate F n m) : Prop := candidate.Capstone

end Targets
end Zook.Char2
