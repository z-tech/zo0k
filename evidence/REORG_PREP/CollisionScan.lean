import Bizook
import Zook
import Review
import Upstreaming
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut out := ""
  for (n, _) in env.constants.map₁.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      let r := m.getRoot
      if r == `Bizook || r == `Zook || r == `Review || r == `Upstreaming || r == `G06R2 then
        out := out ++ s!"{m}\t{n}\n"
    | none => pure ()
  IO.FS.writeFile "/private/tmp/rp/allconsts.tsv" out
