/- G01: joint import of z-lean and ArkLib audit cones in ONE environment (name-clash check). -/
import SumcheckProtocol.Properties.Theorems.Completeness
import SumcheckProtocol.Properties.Theorems.Soundness
import LinearCodes.MCA.Case2Capstone
import LinearCodes.MCA.RS.MCABound
import ArkLib.ProofSystem.ConstraintSystem.R1CS
import ArkLib.ProofSystem.Spartan.Security
import ArkLib.ProofSystem.Spartan.Protocol
import ArkLib.ProofSystem.Sumcheck.Spec.General
import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.Append.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedNary
import ArkLib.OracleReduction.Composition.Sequential.OracleCompleteness
import ArkLib.OracleReduction.Composition.Sequential.General
import ArkLib.OracleReduction.Security.Basic
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.ProofSystem.ToyProblem.Spec.General
import ArkLib.ProofSystem.ToyProblem.Impl.IRS
import ArkLib.ProofSystem.ToyProblem.Spec.Completeness

#check @perfect_completeness
#check @Spartan.knowledgeSoundness
#check @LinearCodes.rs_MCA_caseA
#check @CodingTheory.rs_mcaError_le_in_johnson_range
