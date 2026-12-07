import Zook.Char2
import Lean
open Lean Elab Command Meta
def owned : List String := ["Zook", "Review", "Upstreaming"]
def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "?"
  | some idx => (env.header.moduleNames[idx.toNat]!).toString
def isOwnedMod (m : String) : Bool := owned.any (fun p => m == p || m.startsWith (p ++ "."))
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    unless isOwnedMod (modOf env n) do continue
    if n.isInternal then continue
    let hs := ci.type.getUsedConstants.filter fun c =>
      !c.isInternal && isOwnedMod (modOf env c) && !(env.isProjectionFn c) &&
      (match env.find? c with | some (.defnInfo _) => true | _ => false)
    out := out.push s!"{n}\t{",".intercalate (hs.toList.map toString)}"
  IO.FS.writeFile "/private/tmp/claude-502/s/145348163798/scratchpad/auto/hints.tsv" ("\n".intercalate out.toList)
