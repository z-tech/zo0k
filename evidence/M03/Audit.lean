import Bizook.Capstone.Work.M03

/-! M03 audit: `#check` and transitive `#print axioms` of every M03 declaration, plus a SYNTACTIC
no-search check of the simulator's code (see the end of the file for exactly what it checks). -/

open Bizook.Capstone.M03

#check @SimRand
#check @SimView
#check @instFintypeSimRand
#check @instNonemptySimCoins
#check @instNonemptyChals
#check @instNonemptySimRand
#check @card_simRand_pos
#check @card_simRand
#check @prob_chals
#check @simSteps
#check @sim
#check @target
#check @sim_eq_steps
#check @sim_total
#check @sim_stmt
#check @sim_chals
#check @sim_answers
#check @sim_canon
#check @coreOf_virtual
#check @virtual_hidden
#check @sim_eq_projectView
#check @Bizook.Capstone.M03.support
#check @chalPrefix
#check @reachablePrefix
#check @support_stmt
#check @sim_chals_surjective
#check @reachablePrefix_eq_univ

#print axioms SimRand
#print axioms SimView
#print axioms instFintypeSimRand
#print axioms instNonemptySimCoins
#print axioms instNonemptyChals
#print axioms instNonemptySimRand
#print axioms card_simRand_pos
#print axioms card_simRand
#print axioms prob_chals
#print axioms simSteps
#print axioms sim
#print axioms target
#print axioms sim_eq_steps
#print axioms sim_total
#print axioms sim_stmt
#print axioms sim_chals
#print axioms sim_answers
#print axioms sim_canon
#print axioms coreOf_virtual
#print axioms virtual_hidden
#print axioms sim_eq_projectView
#print axioms Bizook.Capstone.M03.support
#print axioms chalPrefix
#print axioms reachablePrefix
#print axioms support_stmt
#print axioms sim_chals_surjective
#print axioms reachablePrefix_eq_univ

/-! ### Syntactic no-search check of the simulator's code

Starting from the VALUE of `Bizook.Capstone.M03.sim`, collect every constant used, expanding the
values of all project definitions (prefixes `Bizook`, `G06R2`, `IOPContract`, `Zook`,
`LinearCodes`, `Upstreaming`); library (Mathlib/core) constants are recorded but not expanded.
Reported: (a) any constant mentioning a satisfiability predicate or its decision procedure
(`Sat`, `satDecidable`); (b) any choice operator (`Classical.choice/choose/epsilon/
indefiniteDescription/arbitrary`, `Exists.choose`, `Fintype.choose`, `Finset.choose`);
(c) every constant whose name mentions `Fintype`/`Finite`/`univ`/`decidableExists`/
`decidableForall` (enumeration machinery), and (d) the carrier TYPE of every `Finset.univ` /
`Pi.instFintype` occurrence in the expanded project code: the only enumerations are index types
`Fin n` and the public Boolean cube `Fin ℓ → Fin 2` (multilinear evaluation of the PUBLIC matrices,
`G06R2.mleEval`/`G06R2.rW`); none ranges over `F`-valued functions (a witness space).
This is evidence that `sim`'s own code (with `Psi := M02.psi`) runs no search; it is NOT a
complexity proof (B01/H02), and it does not cover the free `verifier` slot (P01). -/

open Lean Meta Elab Command in
elab "#m03_closure" : command => do
  let env ← getEnv
  let inScope (n : Name) : Bool :=
    [`Bizook, `G06R2, `IOPContract, `Zook, `LinearCodes, `Upstreaming].any (·.isPrefixOf n)
  let mut todo : List Name := [`Bizook.Capstone.M03.sim]
  let mut seen : NameSet := {}
  let mut expanded : Nat := 0
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if inScope n then
        match env.find? n with
        | some ci =>
          match ci.value? (allowOpaque := true) with
          | some v =>
            expanded := expanded + 1
            for c in v.getUsedConstants do
              if !seen.contains c then todo := c :: todo
          | none => pure ()
        | none => pure ()
  let all := seen.toList.map toString
  let satHits := all.filter fun s => (s.splitOn "Sat").length > 1 || (s.splitOn "satDecidable").length > 1
  let choiceNames := ["Classical.choice", "Classical.choose", "Classical.epsilon",
    "Classical.indefiniteDescription", "Classical.arbitrary", "Exists.choose", "Fintype.choose",
    "Finset.choose"]
  let choiceHits := all.filter fun s => choiceNames.contains s
  let enumHits := all.filter fun s => ["Fintype", "Finite", "univ", "decidableExists",
    "decidableForall"].any fun k => (s.splitOn k).length > 1
  -- (d) carrier types of enumerations
  let mut carriers : Array String := #[]
  for n in seen.toList do
    if inScope n then
      if let some ci := env.find? n then
        if let some v := ci.value? (allowOpaque := true) then
          let mut stack : List Expr := [v]
          while !stack.isEmpty do
            match stack with
            | [] => pure ()
            | e :: rest =>
              stack := rest
              let args := e.getAppArgs
              if (e.isAppOf `Finset.univ && 1 ≤ args.size) || (e.isAppOf `Pi.instFintype && 2 ≤ args.size) then
                let a0 ← liftTermElabM <| PrettyPrinter.ppExpr (args.getD 0 (mkConst `Nat))
                let a1 ← liftTermElabM <| PrettyPrinter.ppExpr (args.getD 1 (mkConst `Nat))
                let tyStr := if e.isAppOf `Finset.univ then toString a0
                  else "Pi " ++ toString a0 ++ " → " ++ toString a1
                let entry := s!"{n}: {e.getAppFn.constName!} @ {tyStr}"
                if !carriers.contains entry then carriers := carriers.push entry
              match e with
              | .app f a => stack := f :: a :: stack
              | .lam _ t b _ => stack := t :: b :: stack
              | .forallE _ t b _ => stack := t :: b :: stack
              | .letE _ t v b _ => stack := t :: v :: b :: stack
              | .mdata _ b => stack := b :: stack
              | .proj _ _ b => stack := b :: stack
              | _ => pure ()
  logInfo m!"(d) enumeration carriers in project code:\n{String.intercalate "\n" carriers.toList}"
  logInfo m!"constants reached: {all.length}; project definitions expanded: {expanded}\n\
    (a) satisfiability predicate / decision procedure: {satHits}\n\
    (b) choice operators: {choiceHits}\n\
    (c) enumeration-related constants (inspect): {enumHits.toArray.qsort (· < ·)}"

#m03_closure
