import Bizook

/-!
# H02 delta — print the Lean SPEC v3.4 rule (`V04All.genAt`, `lamAll`, `allRule`) on the grid

`k = 6 … 24` (`p = 64`, `q = 2^k − 64`) × `λ_q = 101 … 129`, and the selected rule output per `k`.
Compared line by line with `rule_grid.py` (the SPEC generator `g03_params.sm_profile(…, rule="dpmu")`
/ `sm_budgeted_both`, unmodified). Display only (the proofs are `gridAll` / `rule_eq_allTable`).
Run: `lake env lean <repo>/evidence/H02/delta/RuleGrid.lean`
-/

open Bizook.Bsm2 G06R2 Bizook.Capstone

namespace H02DeltaRule

def showLevel (l : LevelShape) : String :=
  s!"({l.μ},{l.body},{l.κ},{l.carried},{(l.n : ℕ)},{l.rad},{l.t})"

def showShape (sh : Shape) : String :=
  String.intercalate ";" (sh.levels.map showLevel) ++
    s!" | W2=({sh.aux.κ2},{(sh.aux.n2 : ℕ)},{sh.aux.rad2},{sh.aux.t2})"

def showOut : V04All.Out Shape → String
  | .ok sh => showShape sh
  | .no => "NONE"
  | .abort => "ABORT"

def gridLines : List String :=
  (List.range 19).flatMap fun i =>
    let k := i + 6
    (List.range 29).map fun j =>
      let lam := 101 + j
      s!"grid k={k} lam={lam} {showOut (V04All.genAt lam 64 (2 ^ k - 64))}"

def ruleLines : List String :=
  (List.range 19).map fun i =>
    let k := i + 6
    match V04All.lamAll 64 (2 ^ k - 64) with
    | some lam => s!"rule k={k} lam={lam} {showShape (V04All.allRule 64 (2 ^ k - 64))}"
    | none => s!"rule k={k} lam=NONE noShape={decide (V04All.allRule 64 (2 ^ k - 64) = V04All.noShape)}"

end H02DeltaRule

#eval IO.println (String.intercalate "\n" (H02DeltaRule.gridLines ++ H02DeltaRule.ruleLines))
