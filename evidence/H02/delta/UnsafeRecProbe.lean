import Bizook
import Lean
open Lean Elab Command

/-- a plain structurally recursive definition, for comparison -/
def probeF : Nat → Nat
  | 0 => 0
  | n + 1 => probeF n + 1

elab "#probe" : command => do
  let env ← getEnv
  for n in [`probeF._unsafe_rec, `Bizook.Capstone.V04.levelFix._unsafe_rec,
            `Bizook.Capstone.V04.expSearch._unsafe_rec, `Bizook.Capstone.V04All.fixLevel._unsafe_rec,
            `Bizook.Capstone.V04All.fixLevel] do
    match env.find? n with
    | some (.defnInfo v) => logInfo m!"{n}: defn safety={repr v.safety} implementedBy?={Lean.Compiler.getImplementedBy? env n}"
    | some (.opaqueInfo _) => logInfo m!"{n}: opaque"
    | some _ => logInfo m!"{n}: other"
    | none => logInfo m!"{n}: NOT PRESENT"
  -- does the kernel definition of fixLevel mention _unsafe_rec?
  match env.find? `Bizook.Capstone.V04All.fixLevel with
  | some (.defnInfo v) => logInfo m!"fixLevel value mentions _unsafe_rec: {v.value.getUsedConstants.any (fun c => (toString c).contains "_unsafe_rec")}"
  | _ => pure ()
#probe
