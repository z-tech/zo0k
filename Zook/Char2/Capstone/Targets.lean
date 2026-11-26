import Zook.Char2.Capstone.Field
import Review.ProofTargets
import Review.R1CS
import Zook.Char2.Capstone.GenericTargets

/-! GF128 specialization of the general characteristic-two R1CS target,
distinct from the historical Boolean frontend. See GenericTargets for the
main parameterized theorem interface; these names remain compatible.
These are data types and propositions, NOT a construction of Zook.Char2.model or
security proofs. The final theorem must instantiate this interface with the
named protocol frozen by the scaffold, not an arbitrary satisfiability solver.
Admissible size/code/error parameters must be stated separately and inhabited. -/
namespace Zook.Char2.Capstone

abbrev ConstraintSystem (publicVariables privateVariables : Nat) :=
  Zook.R1CS Field128 (Fin publicVariables) (Fin privateVariables)

abbrev Candidate {publicVariables privateVariables : Nat}
    (cs : ConstraintSystem publicVariables privateVariables) :=
  ProofTargets.Model Field128 (Fin publicVariables → Field128)
    (Fin privateVariables → Field128) cs.Sat

namespace Targets
variable {publicVariables privateVariables : Nat}
  {cs : ConstraintSystem publicVariables privateVariables}

def completenessFor (model : Candidate cs) : Prop := model.Completeness
def knowledgeFor (model : Candidate cs) : Prop := model.KnowledgeSoundness
def privacyFor (model : Candidate cs) : Prop := model.HonestVerifierZK
def queriesFor (model : Candidate cs) : Prop := model.QueryBound
def budgetsFor (model : Candidate cs) : Prop := model.BoundsValid
def capstoneFor (model : Candidate cs) : Prop := model.Capstone

end Targets
end Zook.Char2.Capstone
