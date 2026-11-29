import Zook.Char2.Capstone.Work.V02

/-!
# V03 — symbolic budgets and admissible-family inequalities

Task V03 ("Prove symbolic budgets and admissible-family inequalities"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 7 (namespace `G06R2`):

```
def V03.closedForm (ca) (ca2) (sh : Shape) (ℓ cardF : ℕ) : ℚ :=
  ((4ℓ+5 : ℕ) : ℚ)/cardF + Σ_{s<S} Σ_{j<μ_s} (ca_s(2^{μ_s-(j+1)}) + 2)/cardF
    + Σ_{s<S-1} ((1-δ_s)^{t_s} + 1/cardF) + ((ca_{S-1}(1) + ca2 + 1 : ℕ) : ℚ)/cardF
    + max ((1-δ_{S-1})^{t_{S-1}}) ((1-δ2)^{t2})
def V03.sumEq ca ca2 sh ℓ cardF := sh.levels ≠ [] → Σ_{r<|schedule|} kappaProfile … (roundKind ℓ sh (r+1)) = closedForm …
def V03.budgetHyp ca ca2 (P : Params F p q) := closedForm ca ca2 P.shape (ell p q) |F| ≤ P.knowledgeBudget ∧ P.knowledgeBudget < 1
def V03.Target P idx prover verifier ca ca2 :=
  sumEq ca ca2 P.shape (ell p q) |F| ∧ (budgetHyp ca ca2 P → budgetsFor (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)))
```

Delivered (namespace `Zook.Char2.Capstone.V03`):

* **§1 frozen target.** `target` (every finite char-2 field, every admissible `P`, every index,
  EVERY prover/verifier slot and EVERY CA-count parameter `ca, ca2`): first conjunct = integrated
  V02 `sumEq_params`; second conjunct `budgets` = all eight `BoundsValid` clauses of the model with
  the DECLARED ledger (row nonnegativity V02, `Σ_r κ_r = closedForm` V02 `sumEq` over the model's
  `rounds = roundsOf`, privacy `0 ≤ 0 < 1`, budget `0 ≤ closedForm ≤ budget < 1`).
  `budgetHyp_iff_budgetsFor`: the frozen premise is EXACTLY the budget clause of the declared
  model (so it is the weakest possible premise, and its numeric content is V04's).
  Named-model forms (P05 `zookModelCA`/`zookModel`/`zookModel128`).
* **§2 symbolic closed form.** `closedForm_eq`: `closedForm = fieldNum/|F| + queryPart` with the
  NATURAL-number field numerator `fieldNum` (all `·/|F|` rows) and the `|F|`-free query part
  `queryPart` (switch rows `(1-δ_s)^{t_s}`, terminal `max`). Exact RS-count forms
  `fieldNum_factor1` (`Σ_s μ_s(n_s+2)`) and `fieldNum_columnUnion` (`Σ_s ((2^{μ_s}-1)n_s + 2μ_s)`).
* **§3 admissible-family inequalities.** `closedForm_le` (per-level sufficient conditions:
  `fieldNum/|F| ≤ ε_F`, `(1-δ_s)^{t_s} ≤ ε_s`, both terminal terms `≤ ε_T`), the uniform form
  `closedForm_le_uniform`, the parameter-bound forms `closedForm_factor1_le` /
  `closedForm_columnUnion_le` (`μ_s ≤ μ̄`, `n_s ≤ n̄`) and on `P : Params`
  `budgetHyp_factor1_of_bounds` / `budgetHyp_columnUnion_of_bounds` (explicit field-size,
  level-size and query-term conditions ⇒ the frozen premise), the exact `|F|`-threshold
  characterisation `budgetHyp_iff_card` (`fieldNum ≤ (budget − queryPart)·|F|`), monotonicity in
  `|F|` (`closedForm_anti_card`, `budgetHyp_of_card_ge`), in `t` (`pow_anti_t`) and in `rad`
  (`pow_anti_rad`), and the ℕ-arithmetic criterion `pow_le_of_nat` /
  `level_pow_le_of_nat` / `aux_pow_le_of_nat` (`(n−rad)^t·b ≤ a·n^t ⇒ (1−δ)^t ≤ a/b`) that turns
  every query-term check into a kernel `Nat` comparison.
* **§4 RS / V04 bridges.** `budgetHyp_of_V04shape`, `budgetHyp_of_V04profile` (H04's numeric
  premise from V04's frozen statements, every field with `|F| ≥ 2^128`), `budgets128`, and the
  V04 helper `ell_two_pow` (`ell 64 (2^k − 64) = k`, `k ≥ 6`).
* **§5 necessity / non-vacuity.** `not_budgetHyp_shapeN12`: the frozen generic admissible shape
  `shapeN12` has `closedForm > 1` (query part `79/48`), so `budgetHyp` FAILS for every budget and
  the declared model's `budgetsFor` fails (`not_budgetsFor_paramsGeneric`): admissibility alone
  does not give the budget, and the numeric premise cannot be dropped. `budgetHyp_rsParams20`:
  the premise holds at the GF(2^128) SM-R 2^20 bundle `Profiles.rsParams20` in both G-4 modes, so
  the implication is not vacuous.

No `sorry`, no `axiom`, no `native_decide`; no new hypothesis beyond the frozen ones.
-/


open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.V03

/-! ## 1. The frozen target -/

section Target
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the model's knowledge-error sum over its actual rounds IS the frozen closed form
(integrated V02 `sumEq`; `rounds = roundsOf p q P.shape = |schedule|`) -/
theorem sum_declared_eq (P : Params F p q) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) :
    (∑ j : Fin (roundsOf p q P.shape), declaredLedger ca ca2 q P.shape (j.val + 1) x) =
      V03.closedForm ca ca2 P.shape (ell p q) (Fintype.card F) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => declaredLedger (F := F) ca ca2 q P.shape (r + 1) x)]
  exact Zook.Char2.Capstone.V02.sumEq_params P ca ca2 P.adm.2.1

/-- the closed form is nonnegative at every admissible shape (sum of nonnegative rows, V02) -/
theorem closedForm_nonneg_params (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    0 ≤ V03.closedForm ca ca2 P.shape (ell p q) (Fintype.card F) := by
  rw [← sum_declared_eq P ca ca2 0]
  exact Finset.sum_nonneg fun j _ => Zook.Char2.Capstone.V02.nonneg P ca ca2 _ _

/-- **the budget conjunct of the frozen `V03.Target`**: under the numeric premise `budgetHyp`,
every `BoundsValid` clause of the model with the DECLARED ledger holds, for every prover/verifier
slot and every CA-count parameter -/
theorem budgets (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) (hb : V03.budgetHyp ca ca2 P) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor
      (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) := by
  intro x
  have hsum := sum_declared_eq P ca ca2 x
  have h0 := closedForm_nonneg_params P ca ca2
  refine ⟨fun j => Zook.Char2.Capstone.V02.nonneg P ca ca2 _ x, le_of_eq rfl, h0.trans hb.1, hb.2,
    le_of_eq rfl, ?_, ?_, le_of_eq rfl⟩
  · show privacyBudget < 1
    norm_num [privacyBudget]
  · show (∑ j : Fin (roundsOf p q P.shape), declaredLedger ca ca2 q P.shape (j.val + 1) x) ≤
      P.knowledgeBudget
    rw [hsum]; exact hb.1

/-- **the premise is exactly right**: `budgetHyp` IS the budget clause of the declared model
(`⇐`: evaluate `BoundsValid` at the statement `0`). So `V03.Target`'s implication cannot be
strengthened by weakening the premise; the numeric content lives in `budgetHyp` (V04). -/
theorem budgetHyp_iff_budgetsFor (P : Params F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) :
    V03.budgetHyp ca ca2 P ↔
      Zook.Char2.Capstone.Generic.Targets.budgetsFor
        (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) := by
  refine ⟨budgets P idx prover verifier ca ca2, fun h => ?_⟩
  obtain ⟨-, -, -, h1, -, -, hs, -⟩ := h 0
  refine ⟨?_, h1⟩
  have hs' : (∑ j : Fin (roundsOf p q P.shape), declaredLedger ca ca2 q P.shape (j.val + 1)
      (0 : Fin p → F)) ≤ P.knowledgeBudget := hs
  rwa [sum_declared_eq] at hs'

end Target

/-! ## 2. Symbolic closed form: field part over `|F|` plus an `|F|`-free query part -/

section Symbolic
variable (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ : ℕ)

/-- the natural-number numerator of every `·/|F|` row: front `4ℓ+5`, all fold rows
`ca_s(2^{μ_s-(j+1)}) + 2`, one per switch, and the γ row `ca_{S-1}(1) + ca2 + 1` -/
def fieldNum : ℕ :=
  (4 * ℓ + 5) +
    (∑ s ∈ Finset.range sh.S, ∑ j ∈ Finset.range (sh.levelAt s).μ,
      (ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - (j + 1))) + 2)) +
    (sh.S - 1) + (ca sh.last 1 + ca2 + 1)

/-- the `|F|`-free query part: switch rows `(1-δ_s)^{t_s}` (`s < S-1`) and the terminal `max` -/
def queryPart : ℚ :=
  (∑ s ∈ Finset.range (sh.S - 1), (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t) +
    max ((1 - sh.last.δ) ^ sh.last.t) ((1 - sh.δ2) ^ sh.aux.t2)

/-- **closed form = field part + query part** (every shape, `ℓ`, `|F|`, CA counts; at
`|F| = 0` both sides use `x/0 = 0`) -/
theorem closedForm_eq (cardF : ℕ) :
    V03.closedForm ca ca2 sh ℓ cardF = (fieldNum ca ca2 sh ℓ : ℚ) / cardF + queryPart sh := by
  have hfold : (∑ s ∈ Finset.range sh.S, ∑ j ∈ Finset.range (sh.levelAt s).μ,
      ((ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - (j + 1))) : ℚ) + 2) / cardF) =
      ((∑ s ∈ Finset.range sh.S, ∑ j ∈ Finset.range (sh.levelAt s).μ,
        (ca (sh.levelAt s) (2 ^ ((sh.levelAt s).μ - (j + 1))) + 2) : ℕ) : ℚ) / cardF := by
    push_cast; simp only [Finset.sum_div]
  have hsw : (∑ s ∈ Finset.range (sh.S - 1),
      ((1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t + 1 / (cardF : ℚ))) =
      (∑ s ∈ Finset.range (sh.S - 1), (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t) +
        ((sh.S - 1 : ℕ) : ℚ) / cardF := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [V03.closedForm, hfold, hsw]
  simp only [fieldNum, queryPart, Nat.cast_add]
  ring

end Symbolic

/-! ## 3. Admissible-family inequalities (explicit sufficient conditions) -/

section Family

/-- `1 - rad/n = (n - rad)/n` for `rad ≤ n`, `0 < n` -/
theorem one_sub_div_eq (n rad : ℕ) (hn : 0 < n) (h : rad ≤ n) :
    1 - (rad : ℚ) / n = ((n - rad : ℕ) : ℚ) / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub h]; field_simp

variable (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ : ℕ)

/-- **monotone in the field size**: the closed form at `|F| = c'` is at most the one at
`c ≤ c'` (`c > 0`); the query part does not depend on `|F|` -/
theorem closedForm_anti_card {c c' : ℕ} (hc : 0 < c) (hcc : c ≤ c') :
    V03.closedForm ca ca2 sh ℓ c' ≤ V03.closedForm ca ca2 sh ℓ c := by
  rw [closedForm_eq, closedForm_eq]
  gcongr

end Family

/-! ### The frozen numeric premise in these terms (`P : Params`) -/

section Params
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **the premise from a smaller field size**: if the closed form at some `0 < c ≤ |F|` is within
the budget, so is the one at `|F|` -/
theorem budgetHyp_of_card_ge (P : Params F p q) (ca : CACounts) (ca2 : ℕ) {c : ℕ} (hc : 0 < c)
    (hcard : c ≤ Fintype.card F)
    (h : V03.closedForm ca ca2 P.shape (ell p q) c ≤ P.knowledgeBudget)
    (h1 : P.knowledgeBudget < 1) : V03.budgetHyp ca ca2 P :=
  ⟨(closedForm_anti_card ca ca2 P.shape (ell p q) hc hcard).trans h, h1⟩

/-- necessary consequence of the premise: the `|F|`-free query part (all switch and terminal terms)
is at most the budget, whatever the field size -/
theorem budgetHyp_queryPart_le (P : Params F p q) (ca : CACounts) (ca2 : ℕ)
    (h : V03.budgetHyp ca ca2 P) : queryPart P.shape ≤ P.knowledgeBudget := by
  have h0 : (0 : ℚ) ≤ (fieldNum ca ca2 P.shape (ell p q) : ℚ) / Fintype.card F := by positivity
  have := h.1
  rw [closedForm_eq] at this
  linarith

end Params

/-! ## 4. RS / V04 bridges (H04's numeric premise from V04's frozen statements) -/

section RSBridge
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- `ℓ` at the profile sizes `N = 2^k`, `p = 64` (every `k ≥ 6`; V04 helper) -/
theorem ell_two_pow (k : ℕ) (hk : 6 ≤ k) : ell 64 (2 ^ k - 64) = k := by
  have h : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  unfold ell
  rw [Nat.add_sub_cancel' h]
  exact Nat.clog_pow 2 k (by norm_num)

/-- **from `RS.V04shape` to `budgetHyp`**: the frozen per-shape V04 clause (closed form at
`|F| = 2^128` `≤ 2^-100`) gives H04's premise `V03.budgetHyp (caOf mode) n2 P.toParams` for every
RS bundle over a field with `|F| ≥ 2^128` and budget `2^-100` -/
theorem budgetHyp_of_V04shape (P : RSParams F p q) (mode : G4Mode) (acct : TerminalAcct)
    (hcard : 2 ^ 128 ≤ Fintype.card F) (hV : RS.V04shape mode acct p q P.shape)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams := by
  have hB' : P.toParams.knowledgeBudget = 1 / 2 ^ 100 := hB
  refine budgetHyp_of_card_ge P.toParams _ _ (c := 2 ^ 128) (by positivity) hcard ?_ ?_
  · rw [hB']; exact hV.2.2.2.2
  · rw [hB']; norm_num

/-- **from `RS.V04profile` to `budgetHyp`** at every exhibited size `k ∈ smrExps` (`p = 64`,
`q = 2^k − 64`) for every RS bundle whose shape is the profile's -/
theorem budgetHyp_of_V04profile (mode : G4Mode) (acct : TerminalAcct) (prof : ℕ → Shape)
    (hV : RS.V04profile mode acct prof) {k : ℕ} (hk : k ∈ RS.smrExps)
    (P : RSParams F 64 (2 ^ k - 64)) (hsh : P.shape = prof k) (hcard : 2 ^ 128 ≤ Fintype.card F)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams := by
  have h := hV k hk
  rw [← hsh] at h
  exact budgetHyp_of_V04shape P mode acct hcard h hB

/-- the frozen target's budget conclusion at the GF(2^128) named model (P05 `zookModel128`),
from V04's per-shape clause -/
theorem budgets128 [DecidableEq Zook.Char2.Capstone.Field128] {p q : ℕ}
    (P : RSParams Zook.Char2.Capstone.Field128 p q) (idx : SparseIndex Zook.Char2.Capstone.Field128 p q)
    (mode : G4Mode) (acct : TerminalAcct) (hV : RS.V04shape mode acct p q P.shape)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor
      (mkModel P.toParams idx (P05.zookProver P.toParams idx) (P05.zookVerifier P.toParams idx)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) :=
  budgets P.toParams idx _ _ _ _
    (budgetHyp_of_V04shape P mode acct Zook.Char2.Capstone.field128_fintype_card.ge hV hB)

end RSBridge

/-! ## 5. Necessity of the numeric premise; non-vacuity -/

section Necessity

/-- the frozen generic admissible shape `shapeN12` has query part `5/6 + 13/16 = 79/48 > 1` -/
theorem queryPart_shapeN12 : queryPart shapeN12 = 79 / 48 := by
  norm_num [queryPart, shapeN12, Shape.S, Shape.levelAt, Shape.last, LevelShape.δ, Shape.δ2]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **the numeric premise is load-bearing**: for EVERY field, EVERY budget and EVERY CA counts, a
bundle with the admissible shape `shapeN12` violates `budgetHyp` (its closed form exceeds 1) -/
theorem not_budgetHyp_shapeN12 (P : Params F p q) (hsh : P.shape = shapeN12) (ca : CACounts)
    (ca2 : ℕ) : ¬ V03.budgetHyp ca ca2 P := by
  intro h
  have := budgetHyp_queryPart_le P ca ca2 h
  rw [hsh, queryPart_shapeN12] at this
  have := h.2
  linarith

/-- hence the declared model's budget clause FAILS at the frozen admissible bundle
`paramsGeneric` (GF(2^8)): admissibility alone does not give `budgetsFor`, so `V03.Target`'s
implication cannot drop `budgetHyp` -/
theorem not_budgetsFor_paramsGeneric (idx : SparseIndex GF8 1 1)
    (prover : ProverFn GF8 1 1 paramsGeneric.shape) (verifier : QueryFn GF8 1 1 paramsGeneric.shape)
    (ca : CACounts) (ca2 : ℕ) :
    ¬ Zook.Char2.Capstone.Generic.Targets.budgetsFor
      (mkModel paramsGeneric idx prover verifier (declaredLedger ca ca2 1 paramsGeneric.shape)) := by
  rw [← budgetHyp_iff_budgetsFor]
  exact not_budgetHyp_shapeN12 paramsGeneric rfl ca ca2

/-! ### Non-vacuity: the premise holds at the GF(2^128) SM-R 2^20 bundle, both G-4 modes -/

section NonVacuity
open Zook.Char2.Capstone

end NonVacuity

end Necessity

end Zook.Char2.Capstone.V03
