import ArkLib.ProofSystem.Spartan.Security
import ArkLib.ProofSystem.Sumcheck.Spec.General
import ArkLib.OracleReduction.Composition.Sequential.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.Append.GuardedRoundByRound
import ArkLib.OracleReduction.Composition.Sequential.GuardedNary
import ArkLib.OracleReduction.Composition.Sequential.OracleCompleteness
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds
import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.ProofSystem.ToyProblem.Impl.IRS
import Lean
open Lean Elab Command
elab "#dump_names " pfx:str : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := mods[idx.toNat]!
      if pfx.getString.splitOn "," |>.any (fun p => p ≠ "" && (m.toString.startsWith p)) then
        if !n.isInternal then out := out.push s!"{n}\t{m}"
  IO.FS.writeFile (System.FilePath.mk ("names_" ++ (pfx.getString.replace "," "_") ++ ".tsv")) (String.intercalate "\n" out.toList)
#dump_names "ArkLib,VCVio,PolyFun,QuantumFoundations,Cslib,ToMathlib"
