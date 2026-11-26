import Review.ProofTargets
import Review.R1CS

/-!
End goals for a future concrete Zook implementation of the existing R1CS
relation. These are unproved target definitions. In particular there is no
`protocol` value hidden here, and no result obtained by assuming its conclusion.
See Zook/HANDOFF.txt for the construction and reference-agreement prerequisites.
-/
namespace Zook.Targets

variable {F : Type} [Field F] {publicVariables privateVariables : Nat}

/-- The relation is fixed to the existing R1CS predicate, not supplied by a
candidate. Its dimensions remain exactly those in Review.R1CS. -/
abbrev R1CSCandidate (cs : R1CS F (Fin publicVariables) (Fin privateVariables)) :=
  ProofTargets.Model F (Fin publicVariables → F) (Fin privateVariables → F) cs.Sat

variable {cs : R1CS F (Fin publicVariables) (Fin privateVariables)}

/-- P01: honest presentations for this R1CS relation accept with probability one. -/
def CompletenessTarget (m : R1CSCandidate cs) : Prop :=
  ProofTargets.Model.Completeness m

/-- P02: round-by-round knowledge extraction for arbitrary malicious prover moves. -/
def KnowledgeSoundnessTarget (m : R1CSCandidate cs) : Prop :=
  ProofTargets.Model.KnowledgeSoundness m

/-- P03: simulate the complete honest-verifier view, including explicit messages. -/
def HonestVerifierZKTarget (m : R1CSCandidate cs) : Prop :=
  ProofTargets.Model.HonestVerifierZK m

/-- P04: bound the positions actually read from every field-symbol proof string. -/
def QueryBoundTarget (m : R1CSCandidate cs) : Prop :=
  ProofTargets.Model.QueryBound m

/-- P05: nonnegative losses and aggregate budgets strictly below one.
Cryptographic calibration and concrete quantum resource accounting remain separate. -/
def BoundsTarget (m : R1CSCandidate cs) : Prop :=
  ProofTargets.Model.BoundsValid m

/-- P06: the actual shared Fulfils contract AND useful aggregate bounds.
First supply the concrete model; this definition supplies no security evidence. -/
def CapstoneTarget (m : R1CSCandidate cs) : Prop :=
  ProofTargets.Model.Capstone m

end Zook.Targets
