import Zook.Char2
import Lean
/-! Audit surface: project-owned constants reachable from the public capstone types through
definition bodies (never proofs), with module and source range. -/
open Lean Elab Command Meta

def ownedPrefixes : List String :=
  ["Zook", "Review", "Upstreaming", "IOPKnowledge", "SumcheckProtocol", "LinearCodes",
   "InteractiveProtocol", "Upstream", "VectorCommitment", "Kilian"]

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "?"
  | some idx => (env.header.moduleNames[idx.toNat]!).toString

run_cmd do
  let env ← getEnv
  let roots := #[``Zook.Char2.Capstone.H04All.corollary_profileAll,
                 ``Zook.Char2.Capstone.H04All.corollary_profileAll_both,
                 ``Zook.Char2.Capstone.H04All.capstone_profileAll128]
  let mut todo : List Name := []
  for r in roots do
    let some ci := env.find? r | throwError "missing {r}"
    todo := ci.type.getUsedConstants.toList ++ todo
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let m := modOf env n
    unless ownedPrefixes.any (fun p => m == p || m.startsWith (p ++ ".")) do continue
    let some ci := env.find? n | continue
    let next : Array Name := match ci with
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo d => d.value.getUsedConstants
      | .inductInfo d => d.ctors.toArray
      | _ => #[]
    let rng ← liftCoreM <| findDeclarationRanges? n
    let (a, b) := match rng with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let kind := match ci with
      | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | _ => "other"
    IO.println s!"{m}\t{n}\t{kind}\t{a}\t{b}"
    todo := (ci.type.getUsedConstants ++ next).toList ++ todo
