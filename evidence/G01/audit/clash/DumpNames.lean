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
