import Review.ProofTargets
import Review.R1CS
import Mathlib.Algebra.CharP.Defs

/-! General characteristic-two R1CS target. The final named construction is
parameterized by field, code and admissible protocol parameters. Those data
must be supplied by the protocol specification; this file assumes no code
security theorem. GF128 remains a concrete corollary. Finiteness, field-size
and dimension requirements belong in the named model's admissibility premises.
Cost bounds are separate obligations: Model.Capstone does not imply them. -/
namespace Zook.Char2.Capstone.Generic

abbrev ConstraintSystem (F : Type) [Field F]
    (publicVariables privateVariables : Nat) :=
  Zook.R1CS F (Fin publicVariables) (Fin privateVariables)

abbrev Candidate (F : Type) [Field F] [CharP F 2]
    {publicVariables privateVariables : Nat}
    (cs : ConstraintSystem F publicVariables privateVariables) :=
  ProofTargets.Model F (Fin publicVariables → F)
    (Fin privateVariables → F) cs.Sat

namespace Targets
variable {F : Type} [Field F] [CharP F 2]
  {publicVariables privateVariables : Nat}
  {cs : ConstraintSystem F publicVariables privateVariables}

def completenessFor (model : Candidate F cs) : Prop := model.Completeness
def knowledgeFor (model : Candidate F cs) : Prop := model.KnowledgeSoundness
def privacyFor (model : Candidate F cs) : Prop := model.HonestVerifierZK
def queriesFor (model : Candidate F cs) : Prop := model.QueryBound
def budgetsFor (model : Candidate F cs) : Prop := model.BoundsValid
def capstoneFor (model : Candidate F cs) : Prop := model.Capstone

end Targets
end Zook.Char2.Capstone.Generic
