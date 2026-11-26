import Bizook.Capstone.Work.V04

/-!
# V04 evidence: the Lean SM-R rule printed in the format of `smr_rule_crosscheck.py`

`grid k λ`: the shape `smrAt λ 64 (2^k − 64)` if it is RS-admissible, else `NONE`;
`rule mode k`: `lamOf mode` and `smrRule mode 64 (2^k − 64)` if RS-admissible, else `- NONE`.
Compared line by line with the SPEC generator's output (`diff`, see CLOSURE.txt). Display only:
the Lean facts are the kernel theorems of `Bizook/Capstone/Work/V04.lean`.
-/

open Bizook.Bsm2 G06R2 Bizook.Capstone.V04

def fmtLevel (l : LevelShape) : String :=
  s!"({l.μ},{l.body},{l.κ},{l.carried},{(l.n : ℕ)},{l.rad},{l.t})"

def fmtShape (sh : Shape) : String :=
  String.intercalate ";" (sh.levels.map fmtLevel) ++
    s!";({sh.aux.κ2},{(sh.aux.n2 : ℕ)},{sh.aux.rad2},{sh.aux.t2})"

def fmtAdm (k : ℕ) (sh : Shape) : String :=
  if decide (RS.RSAdmissible 64 (2 ^ k - 64) sh) then fmtShape sh else "NONE"

def modeName : G4Mode → String
  | .factor1 => "factor1"
  | .columnUnion => "columnUnion"

def lines : List String :=
  ((List.range 19).flatMap fun i => (List.range 29).map fun j =>
      s!"grid {i + 6} {101 + j} {fmtAdm (i + 6) (smrAt (101 + j) 64 (2 ^ (i + 6) - 64))}") ++
  ([G4Mode.factor1, .columnUnion].flatMap fun mode => (List.range 19).map fun i =>
    let k := i + 6
    let sh := smrRule mode 64 (2 ^ k - 64)
    if decide (RS.RSAdmissible 64 (2 ^ k - 64) sh) then
      s!"rule {modeName mode} {k} {lamOf mode 64 (2 ^ k - 64)} {fmtShape sh}"
    else s!"rule {modeName mode} {k} - NONE")

#eval IO.println (String.intercalate "\n" lines)
