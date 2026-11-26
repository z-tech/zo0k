import Upstream.Probability.FiberConditioning
import LinearCodes.Probability.UniformMask
import LinearCodes.Probability.SequentialSimulation
import InteractiveProtocol.Bridges.SeedProb

/-! Enumerate every non-internal constant declared in the four upstream-prep modules and
report its kind and transitive axioms (`Lean.collectAxioms`, the same walk as `#print axioms`).
Run from the z-lean clone root: `lake env lean <this file>`. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mods : Array Name := #[`Upstream.Probability.FiberConditioning,
    `LinearCodes.Probability.UniformMask, `LinearCodes.Probability.SequentialSimulation,
    `InteractiveProtocol.Bridges.SeedProb]
  let mut bad : Nat := 0
  let mut total : Nat := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError m!"module {m} not loaded"
    let names := (env.header.moduleData[idx.toNat]!.constNames).qsort Name.lt
    let mut lines : Array String := #[]
    for n in names do
      if n.isInternal then continue
      let some ci := env.find? n | continue
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "AXIOM"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
      if kind == "rec" || kind == "ctor" then continue
      let axs ← liftCoreM (collectAxioms n)
      total := total + 1
      if kind == "AXIOM" || axs.any (fun a => !allowed.contains a) then bad := bad + 1
      lines := lines.push s!"  {kind} {n} : {axs.toList}"
    logInfo m!"MODULE {m} ({lines.size} decls)\n{String.intercalate "\n" lines.toList}"
  logInfo s!"TOTAL {total} decls; OUTSIDE [propext, Classical.choice, Quot.sound]: {bad}"
