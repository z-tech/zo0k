import Zook.Char2.Capstone.InterfacesRev2

/-!
# V02a — the frozen per-round error ledger, DECLARED (data only)

Producer of the declaration `κ = declaredLedger ca ca2 q sh` that G06's `V02.decl`
(`TargetsRev2.lean`, `V02.decl P ca ca2 κ := κ = declaredLedger ca ca2 q P.shape`) names and that
P05 passes to the frozen `mkModel` as its `κ : Ledger F p`.  Imports ONLY the frozen interface
`InterfacesRev2` (not `TargetsRev2`, S06 or V02), so P05 can build the named model without the
semantic cycle P05 -> V02 -> S06 -> P05.

**Declaration only.**  Nothing here proves nonnegativity, `dom`, `just`, `sumEq` or any budget
inequality (those are V02 / V03).  No field of any structure is a `Prop`; no security conclusion.

**Which SPEC v3.3 §8.3 column is DECLARED.**  The G06 draft's V02 target declares the PROFILE
column (the looser, contract-facing "profile ledger, used in §13": fold `(n_s + 2)/|F|`,
switch `(1 − δ_s)^{t_s} + 1/|F|`, blinders `(n_{S−1} + n2 + 1)/|F|` — in terms of CA counts
`(ca_{S−1}(1) + ca2 + 1)/|F|`, terminal `max((1 − δ)^t, (1 − δ2)^{t2})`).  `declaredLedger` is
exactly that column.  The PROVED case-split column (`max(e_s, 2)/|F|`, `(A/n)^t (1 − 1/|F|) + 1/|F|`,
…) is declared as `kappaCaseSplit` only as REFERENCE data, because V02.dom / V02.just compare the
two; it is NOT the declared ledger.

**Parameters.**  The CA counts are a PARAMETER `ca : CACounts` (`ca l w` = correlated-agreement
count of level `l`'s code at width `w`) and `ca2 : ℕ` (for `W2`, width 1).  G-4 (factor-1 versus
column-union) is just the choice of `ca`: `caFactor1` / `caColumnUnion` below.  The counts are
discharged later by C03/C06 (`CodeHyps ... ca ca2`), never here.

Definitions are statement-for-statement the frozen `G06R2.kappaProfile / kappaCaseSplit /
declaredLedger / caOf`; `evidence/V02a/FrozenCheck.lean` proves each agrees with the frozen
one by `rfl`.
-/

namespace Zook.Char2
namespace Bsm2
namespace V02a

/-- CA counts: `ca l w` = correlated-agreement count of level `l` at width `w` (a PARAMETER). -/
abbrev CACounts : Type := LevelShape → ℕ → ℕ

/-- Ledger type: per-round knowledge error, a function of the round index and the statement.
(Same type as the frozen slot `G06R2.Ledger F p`.) -/
abbrev Ledger (F : Type) (p : ℕ) : Type := ℕ → (Fin p → F) → ℚ

/-- G-4, factor 1: `ε_s = n_s / |F|` at every width (ArkLib `mcaError_interleaved_eq`). -/
def caFactor1 : CACounts := fun l _ => (l.n : ℕ)

/-- G-4, column-union fallback: `e_s(w) = w · n_s`. -/
def caColumnUnion : CACounts := fun l w => w * (l.n : ℕ)

/-- agreement bound `A = n − rad − 1` -/
def agreeA (n rad : ℕ) : ℕ := n - rad - 1

/-- SPEC v3.3 §8.3 PROFILE column (the declared one), per round kind. -/
def kappaProfile (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : RoundKind → ℚ
  | .commitW1 _ _ => (ℓ : ℚ) / cardF
  | .maskSum => 1 / cardF
  | .front _ => 3 / cardF
  | .commitW2 _ => 2 / cardF
  | .gadget => 2 / cardF
  | .fold s j => ((ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - j)) : ℚ) + 2) / cardF
  | .switch s _ _ _ => (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / cardF
  | .blinders _ => ((ca sh.last 1 + ca2 + 1 : ℕ) : ℚ) / cardF
  | .terminal _ _ _ _ _ => max ((1 - sh.last.δ) ^ sh.last.t) ((1 - sh.δ2) ^ sh.aux.t2)
  | .barrier => 0

/-- SPEC v3.3 §8.3 PROVED (case-split) column: REFERENCE data for V02.dom / V02.just,
NOT the declared ledger. -/
def kappaCaseSplit (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ) : RoundKind → ℚ
  | .commitW1 _ _ => (ℓ : ℚ) / cardF
  | .maskSum => 1 / cardF
  | .front _ => 3 / cardF
  | .commitW2 _ => 2 / cardF
  | .gadget => 2 / cardF
  | .fold s j => (max (ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - j))) 2 : ℕ) / (cardF : ℚ)
  | .switch s _ _ _ =>
      ((agreeA (sh.levelAt s).n (sh.levelAt s).rad : ℚ) / ((sh.levelAt s).n : ℕ)) ^ (sh.levelAt s).t *
        (1 - 1 / (cardF : ℚ)) + 1 / (cardF : ℚ)
  | .blinders _ => (max (max (ca sh.last 1) ca2) 1 : ℕ) / (cardF : ℚ)
  | .terminal _ _ _ _ _ =>
      max (((agreeA sh.last.n sh.last.rad : ℚ) / (sh.last.n : ℕ)) ^ sh.last.t)
        (((agreeA sh.aux.n2 sh.aux.rad2 : ℚ) / (sh.aux.n2 : ℕ)) ^ sh.aux.t2)
  | .barrier => 0

/-- **The declared per-round knowledge-error ledger** `κ_r` (statement-independent rows; round
`0` and the barrier row are `0`).  Rational; nonnegativity is NOT asserted here (V02). -/
def declaredLedger {F : Type} [Fintype F] {p : ℕ} (ca : CACounts) (ca2 : ℕ) (q : ℕ) (sh : Shape) :
    Ledger F p :=
  fun r _ => kappaProfile ca ca2 sh (ell p q) (Fintype.card F) (roundKind (ell p q) sh r)

/-- The declared privacy error: identically `privacyBudget = 0` (HVZK is exact; frozen `mkModel`). -/
def declaredPrivacy {F : Type} {p : ℕ} : (Fin p → F) → ℚ := fun _ => privacyBudget

/-- The declared query bounds (the frozen interface `queries`). -/
def declaredQueries {F : Type} (p q : ℕ) (sh : Shape) : ℕ → (Fin p → F) → ℕ :=
  queries p q sh

/-- The declared `Bounds` record exactly as the frozen `mkModel` builds it (data only). -/
def declaredBounds {F : Type} [Fintype F] {p : ℕ} (ca : CACounts) (ca2 : ℕ) (q : ℕ) (sh : Shape) :
    ProofTargets.Bounds (Fin p → F) where
  knowledgeError := declaredLedger ca ca2 q sh
  privacyError := declaredPrivacy
  queries := declaredQueries p q sh

/-- the ledger rows do not depend on the statement (definitional) -/
theorem declaredLedger_stmt_indep {F : Type} [Fintype F] {p : ℕ} (ca : CACounts) (ca2 q : ℕ)
    (sh : Shape) (r : ℕ) (x x' : Fin p → F) :
    declaredLedger ca ca2 q sh r x = declaredLedger ca ca2 q sh r x' := rfl

end V02a
end Bsm2
end Zook.Char2
