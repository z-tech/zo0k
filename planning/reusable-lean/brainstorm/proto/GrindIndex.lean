import Zook.Char2.Capstone.Work.I06
/-! Prototype W04: can one `grind` call replace the index `have` blocks of the I06 steps? -/
open IOPContract Zook.Char2.Bsm2 G06R2
namespace Proto
open Zook.Char2.Capstone Zook.Char2.Capstone.I06
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the index facts of `step_gamma`, each by the same one-liner -/
macro "idx" : tactic => `(tactic| grind [blindIdx_eq_last, stageBase_ge, foldIdx, Shape.S,
  List.length_pos_iff, blind_lt_rounds])

example (hne : sh.levels ≠ []) (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) :
    n + 1 = foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := by idx
example (hne : sh.levels ≠ []) (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) :
    stageBase (ell p q) sh (sh.S - 1) ≤ n + 1 := by idx
example (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) : n + 2 < roundsOf p q sh := by
  have := blind_lt_rounds (p := p) (q := q) (sh := sh); omega
example (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) : n + 2 < roundsOf p q sh := by
  grind [blind_lt_rounds]
example (hne : sh.levels ≠ []) : 0 < sh.S := by idx
example (hne : sh.levels ≠ []) (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) :
    n + 1 ≠ roundsOf p q sh := by grind [blind_lt_rounds]
-- fold-step index facts
example {s j' : ℕ} (hs : s < sh.S) (hj : j' + 1 ≤ (sh.levelAt s).μ) (n : ℕ)
    (hn : n + 2 = foldIdx (ell p q) sh s (j' + 1)) :
    n + 1 = foldIdx (ell p q) sh s j' ∧ stageBase (ell p q) sh s ≤ n + 1 := by
  grind [foldIdx, stageBase_ge]
end Proto
