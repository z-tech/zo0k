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
  Named-model forms (P05 `bizookModelCA`/`bizookModel`/`bizookModel128`).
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

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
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

/-- **FROZEN `G06R2.V03.Target`** for every finite char-2 field, every admissible `P`, every
sparse index, every prover/verifier slot and every CA-count parameter (both G-4 modes) -/
theorem target (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) :
    G06R2.V03.Target P idx prover verifier ca ca2 :=
  ⟨Zook.Char2.Capstone.V02.sumEq_params P ca ca2, budgets P idx prover verifier ca ca2⟩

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

/-- the frozen target at the P05 named slots (P00 prover, P01 verifier) -/
theorem target_named (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    G06R2.V03.Target P idx (P05.bizookProver P idx) (P05.bizookVerifier P idx) ca ca2 :=
  target P idx _ _ ca ca2

/-- the budget clause of the P05 named model, every CA-count parameter -/
theorem budgets_namedCA (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hb : V03.budgetHyp ca ca2 P) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor (P05.bizookModelCA P idx ca ca2) :=
  budgets P idx _ _ ca ca2 hb

/-- the budget clause of the P05 named model at a G-4 mode (`ca = caOf mode`, `ca2 = n2`) -/
theorem budgets_named (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (hb : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor (P05.bizookModel P idx mode) :=
  budgets P idx _ _ _ _ hb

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

/-- `Σ_{j<μ} 2^{μ-(j+1)} = 2^μ - 1` (column-union fold counts) -/
theorem sum_pow_two_sub (μ : ℕ) : ∑ j ∈ Finset.range μ, 2 ^ (μ - (j + 1)) = 2 ^ μ - 1 := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [Finset.sum_range_succ', show μ + 1 - (0 + 1) = μ by omega]
    have h : ∀ j ∈ Finset.range μ, 2 ^ (μ + 1 - (j + 1 + 1)) = 2 ^ (μ - (j + 1)) := by
      intro j _; congr 1; omega
    rw [Finset.sum_congr rfl h, ih, pow_succ]
    have := Nat.one_le_two_pow (n := μ)
    omega

/-- **factor 1** (`ca = caOf .factor1`, `e_s = n_s`): `fieldNum = 4ℓ+5 + Σ_s μ_s(n_s+2) + (S-1) +
(n_{S-1} + ca2 + 1)` -/
theorem fieldNum_factor1 :
    fieldNum (caOf .factor1) ca2 sh ℓ =
      (4 * ℓ + 5) + (∑ s ∈ Finset.range sh.S, (sh.levelAt s).μ * ((sh.levelAt s).n + 2)) +
        (sh.S - 1) + ((sh.last.n : ℕ) + ca2 + 1) := by
  simp [fieldNum, caOf, caCount, Finset.sum_const, Finset.card_range]

/-- **column-union fallback** (`ca = caOf .columnUnion`, `e_s(w) = w·n_s`):
`fieldNum = 4ℓ+5 + Σ_s ((2^{μ_s}-1)n_s + 2μ_s) + (S-1) + (n_{S-1} + ca2 + 1)` -/
theorem fieldNum_columnUnion :
    fieldNum (caOf .columnUnion) ca2 sh ℓ =
      (4 * ℓ + 5) +
        (∑ s ∈ Finset.range sh.S,
          ((2 ^ (sh.levelAt s).μ - 1) * ((sh.levelAt s).n : ℕ) + 2 * (sh.levelAt s).μ)) +
        (sh.S - 1) + ((sh.last.n : ℕ) + ca2 + 1) := by
  have hin : ∀ s, (∑ j ∈ Finset.range (sh.levelAt s).μ,
      (2 ^ ((sh.levelAt s).μ - (j + 1)) * ((sh.levelAt s).n : ℕ) + 2)) =
      (2 ^ (sh.levelAt s).μ - 1) * ((sh.levelAt s).n : ℕ) + 2 * (sh.levelAt s).μ := by
    intro s
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_pow_two_sub, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  simp only [fieldNum, caOf, caCount, one_mul]
  rw [Finset.sum_congr rfl (fun s _ => hin s)]

end Symbolic

/-! ## 3. Admissible-family inequalities (explicit sufficient conditions) -/

section Family

/-- the last level is the level at index `S - 1` (also for the empty list: both are `default`) -/
theorem last_eq_levelAt (sh : Shape) : sh.last = sh.levelAt (sh.S - 1) := by
  unfold Shape.last Shape.levelAt Shape.S
  rcases List.eq_nil_or_concat sh.levels with h | ⟨L, b, h⟩
  · rw [h]; rfl
  · rw [h]; simp

/-- `1 - rad/n = (n - rad)/n` for `rad ≤ n`, `0 < n` -/
theorem one_sub_div_eq (n rad : ℕ) (hn : 0 < n) (h : rad ≤ n) :
    1 - (rad : ℚ) / n = ((n - rad : ℕ) : ℚ) / n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub h]; field_simp

/-- **ℕ criterion for a query term**: `(n−rad)^t · b ≤ a · n^t ⇒ (1 − rad/n)^t ≤ a/b` (a kernel
`Nat` comparison; V04 discharges each switch/terminal term this way) -/
theorem pow_le_of_nat (n rad t a b : ℕ) (hn : 0 < n) (h : rad ≤ n) (hb : 0 < b)
    (hnat : (n - rad) ^ t * b ≤ a * n ^ t) : (1 - (rad : ℚ) / n) ^ t ≤ (a : ℚ) / b := by
  rw [one_sub_div_eq n rad hn h, div_pow, div_le_div_iff₀ (by positivity) (by exact_mod_cast hb)]
  exact_mod_cast hnat

/-- the ℕ criterion at a level (`δ = rad/n`) -/
theorem level_pow_le_of_nat (l : LevelShape) (a b : ℕ) (h : l.rad ≤ l.n) (hb : 0 < b)
    (hnat : ((l.n : ℕ) - l.rad) ^ l.t * b ≤ a * (l.n : ℕ) ^ l.t) :
    (1 - l.δ) ^ l.t ≤ (a : ℚ) / b :=
  pow_le_of_nat l.n l.rad l.t a b l.n.pos h hb hnat

/-- the ℕ criterion at `W2` (`δ2 = rad2/n2`) -/
theorem aux_pow_le_of_nat (sh : Shape) (a b : ℕ) (h : sh.aux.rad2 ≤ sh.aux.n2) (hb : 0 < b)
    (hnat : ((sh.aux.n2 : ℕ) - sh.aux.rad2) ^ sh.aux.t2 * b ≤ a * (sh.aux.n2 : ℕ) ^ sh.aux.t2) :
    (1 - sh.δ2) ^ sh.aux.t2 ≤ (a : ℚ) / b :=
  pow_le_of_nat sh.aux.n2 sh.aux.rad2 sh.aux.t2 a b sh.aux.n2.pos h hb hnat

/-- `0 ≤ 1 − rad/n ≤ 1` for `rad ≤ n` -/
theorem one_sub_div_mem (n rad : ℕ) (h : rad ≤ n) :
    0 ≤ 1 - (rad : ℚ) / n ∧ 1 - (rad : ℚ) / n ≤ 1 := by
  refine ⟨?_, by have : (0 : ℚ) ≤ (rad : ℚ) / n := by positivity
                 linarith⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · rw [one_sub_div_eq n rad hn h]; positivity

/-- **monotone in the query count**: more queries never increase `(1−δ)^t` -/
theorem pow_anti_t (n rad : ℕ) (h : rad ≤ n) {t t' : ℕ} (htt : t ≤ t') :
    (1 - (rad : ℚ) / n) ^ t' ≤ (1 - (rad : ℚ) / n) ^ t :=
  pow_le_pow_of_le_one (one_sub_div_mem n rad h).1 (one_sub_div_mem n rad h).2 htt

/-- **monotone in the radius**: a larger decoding radius never increases `(1−δ)^t` -/
theorem pow_anti_rad (n t : ℕ) {rad rad' : ℕ} (h' : rad' ≤ n) (hr : rad ≤ rad') :
    (1 - (rad' : ℚ) / n) ^ t ≤ (1 - (rad : ℚ) / n) ^ t := by
  apply pow_le_pow_left₀ (one_sub_div_mem n rad' h').1
  have : (rad : ℚ) / n ≤ (rad' : ℚ) / n := by
    apply div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  linarith

variable (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ : ℕ)

/-- **per-level sufficient conditions** for the query part -/
theorem queryPart_le (εs : ℕ → ℚ) (εT : ℚ)
    (hs : ∀ s < sh.S - 1, (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t ≤ εs s)
    (hT : (1 - sh.last.δ) ^ sh.last.t ≤ εT) (hT2 : (1 - sh.δ2) ^ sh.aux.t2 ≤ εT) :
    queryPart sh ≤ (∑ s ∈ Finset.range (sh.S - 1), εs s) + εT :=
  add_le_add (Finset.sum_le_sum fun s hs' => hs s (Finset.mem_range.1 hs')) (max_le hT hT2)

/-- **admissible-family inequality, per-level form**: if the field part is `≤ ε_F`, the switch
term of every level `s < S−1` is `≤ ε_s`, and both terminal terms are `≤ ε_T`, then
`closedForm ≤ ε_F + Σ_s ε_s + ε_T` -/
theorem closedForm_le (cardF : ℕ) (εF : ℚ) (εs : ℕ → ℚ) (εT : ℚ)
    (hF : (fieldNum ca ca2 sh ℓ : ℚ) / cardF ≤ εF)
    (hs : ∀ s < sh.S - 1, (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t ≤ εs s)
    (hT : (1 - sh.last.δ) ^ sh.last.t ≤ εT) (hT2 : (1 - sh.δ2) ^ sh.aux.t2 ≤ εT) :
    V03.closedForm ca ca2 sh ℓ cardF ≤ εF + (∑ s ∈ Finset.range (sh.S - 1), εs s) + εT := by
  rw [closedForm_eq, add_assoc]
  exact add_le_add hF (queryPart_le sh εs εT hs hT hT2)

/-- **uniform form**: one query-term bound `ε_q` for every level and `W2`, and the field size
condition `fieldNum ≤ ε_F·|F|`, give `closedForm ≤ ε_F + S·ε_q` (S ≥ 1 levels) -/
theorem closedForm_le_uniform (cardF : ℕ) (hc : 0 < cardF) (hS : sh.levels ≠ []) (εF εq : ℚ)
    (hF : (fieldNum ca ca2 sh ℓ : ℚ) ≤ εF * cardF)
    (hq : ∀ s < sh.S, (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t ≤ εq)
    (hq2 : (1 - sh.δ2) ^ sh.aux.t2 ≤ εq) :
    V03.closedForm ca ca2 sh ℓ cardF ≤ εF + sh.S * εq := by
  have hSpos : 0 < sh.S := List.length_pos_iff.2 hS
  have hF' : (fieldNum ca ca2 sh ℓ : ℚ) / cardF ≤ εF := by
    rw [div_le_iff₀ (by exact_mod_cast hc)]; exact hF
  have hT : (1 - sh.last.δ) ^ sh.last.t ≤ εq := by
    rw [last_eq_levelAt]; exact hq _ (by omega)
  have h := closedForm_le ca ca2 sh ℓ cardF εF (fun _ => εq) εq hF'
    (fun s hs => hq s (by omega)) hT hq2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have : ((sh.S - 1 : ℕ) : ℚ) + 1 = sh.S := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  calc V03.closedForm ca ca2 sh ℓ cardF ≤ εF + ((sh.S - 1 : ℕ) : ℚ) * εq + εq := h
    _ = εF + (((sh.S - 1 : ℕ) : ℚ) + 1) * εq := by ring
    _ = εF + sh.S * εq := by rw [this]

/-- **monotone in the field size**: the closed form at `|F| = c'` is at most the one at
`c ≤ c'` (`c > 0`); the query part does not depend on `|F|` -/
theorem closedForm_anti_card {c c' : ℕ} (hc : 0 < c) (hcc : c ≤ c') :
    V03.closedForm ca ca2 sh ℓ c' ≤ V03.closedForm ca ca2 sh ℓ c := by
  rw [closedForm_eq, closedForm_eq]
  gcongr

/-- the parameter-bound field numerator at factor 1: `μ_s ≤ μ̄`, `n_s ≤ n̄` (`s < S`) give
`fieldNum ≤ 4ℓ+5 + S·(μ̄(n̄+2) + 1) + n̄ + ca2 + 1` -/
theorem fieldNum_factor1_le (hS : sh.levels ≠ []) (μbar nbar : ℕ)
    (hμ : ∀ s < sh.S, (sh.levelAt s).μ ≤ μbar) (hn : ∀ s < sh.S, ((sh.levelAt s).n : ℕ) ≤ nbar) :
    fieldNum (caOf .factor1) ca2 sh ℓ ≤ 4 * ℓ + 5 + sh.S * (μbar * (nbar + 2) + 1) + nbar + ca2 + 1 := by
  have hSpos : 0 < sh.S := List.length_pos_iff.2 hS
  have hsum : (∑ s ∈ Finset.range sh.S, (sh.levelAt s).μ * (((sh.levelAt s).n : ℕ) + 2)) ≤
      sh.S * (μbar * (nbar + 2)) := by
    have := Finset.sum_le_card_nsmul (Finset.range sh.S)
      (fun s => (sh.levelAt s).μ * (((sh.levelAt s).n : ℕ) + 2)) (μbar * (nbar + 2))
      (fun s hs => Nat.mul_le_mul (hμ s (Finset.mem_range.1 hs))
        (Nat.add_le_add_right (hn s (Finset.mem_range.1 hs)) 2))
    simpa using this
  have hlast : (sh.last.n : ℕ) ≤ nbar := by rw [last_eq_levelAt]; exact hn _ (by omega)
  have h1 : sh.S - 1 ≤ sh.S := Nat.sub_le _ _
  rw [fieldNum_factor1, Nat.mul_succ]
  omega

/-- the parameter-bound field numerator under the column-union fallback:
`fieldNum ≤ 4ℓ+5 + S·((2^μ̄−1)n̄ + 2μ̄ + 1) + n̄ + ca2 + 1` -/
theorem fieldNum_columnUnion_le (hS : sh.levels ≠ []) (μbar nbar : ℕ)
    (hμ : ∀ s < sh.S, (sh.levelAt s).μ ≤ μbar) (hn : ∀ s < sh.S, ((sh.levelAt s).n : ℕ) ≤ nbar) :
    fieldNum (caOf .columnUnion) ca2 sh ℓ ≤
      4 * ℓ + 5 + sh.S * ((2 ^ μbar - 1) * nbar + 2 * μbar + 1) + nbar + ca2 + 1 := by
  have hSpos : 0 < sh.S := List.length_pos_iff.2 hS
  have hsum : (∑ s ∈ Finset.range sh.S,
      ((2 ^ (sh.levelAt s).μ - 1) * ((sh.levelAt s).n : ℕ) + 2 * (sh.levelAt s).μ)) ≤
      sh.S * ((2 ^ μbar - 1) * nbar + 2 * μbar) := by
    have := Finset.sum_le_card_nsmul (Finset.range sh.S)
      (fun s => (2 ^ (sh.levelAt s).μ - 1) * ((sh.levelAt s).n : ℕ) + 2 * (sh.levelAt s).μ)
      ((2 ^ μbar - 1) * nbar + 2 * μbar)
      (fun s hs => by
        have h1 := hμ s (Finset.mem_range.1 hs)
        have h2 := hn s (Finset.mem_range.1 hs)
        have h3 : 2 ^ (sh.levelAt s).μ ≤ 2 ^ μbar := Nat.pow_le_pow_right (by norm_num) h1
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le_sub_right h3 1) h2)
          (Nat.mul_le_mul_left 2 h1))
    simpa using this
  have hlast : (sh.last.n : ℕ) ≤ nbar := by rw [last_eq_levelAt]; exact hn _ (by omega)
  have h1 : sh.S - 1 ≤ sh.S := Nat.sub_le _ _
  rw [fieldNum_columnUnion, Nat.mul_succ]
  omega

/-- **admissible-family inequality, RS factor 1, parameter bounds**: for every shape with `S ≥ 1`
levels, `μ_s ≤ μ̄`, `n_s ≤ n̄`, every query term `≤ ε_q` (levels and `W2`), and `|F| > 0`:
`closedForm ≤ (4ℓ+5 + S(μ̄(n̄+2)+1) + n̄ + ca2 + 1)/|F| + S·ε_q` -/
theorem closedForm_factor1_le (cardF : ℕ) (hc : 0 < cardF) (hS : sh.levels ≠ []) (μbar nbar : ℕ)
    (hμ : ∀ s < sh.S, (sh.levelAt s).μ ≤ μbar) (hn : ∀ s < sh.S, ((sh.levelAt s).n : ℕ) ≤ nbar)
    (εq : ℚ) (hq : ∀ s < sh.S, (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t ≤ εq)
    (hq2 : (1 - sh.δ2) ^ sh.aux.t2 ≤ εq) :
    V03.closedForm (caOf .factor1) ca2 sh ℓ cardF ≤
      ((4 * ℓ + 5 + sh.S * (μbar * (nbar + 2) + 1) + nbar + ca2 + 1 : ℕ) : ℚ) / cardF +
        sh.S * εq := by
  apply closedForm_le_uniform _ _ _ _ cardF hc hS _ εq _ hq hq2
  rw [div_mul_cancel₀ _ (by exact_mod_cast hc.ne')]
  exact_mod_cast fieldNum_factor1_le ca2 sh ℓ hS μbar nbar hμ hn

/-- **admissible-family inequality, RS column-union fallback, parameter bounds** -/
theorem closedForm_columnUnion_le (cardF : ℕ) (hc : 0 < cardF) (hS : sh.levels ≠ [])
    (μbar nbar : ℕ) (hμ : ∀ s < sh.S, (sh.levelAt s).μ ≤ μbar)
    (hn : ∀ s < sh.S, ((sh.levelAt s).n : ℕ) ≤ nbar)
    (εq : ℚ) (hq : ∀ s < sh.S, (1 - (sh.levelAt s).δ) ^ (sh.levelAt s).t ≤ εq)
    (hq2 : (1 - sh.δ2) ^ sh.aux.t2 ≤ εq) :
    V03.closedForm (caOf .columnUnion) ca2 sh ℓ cardF ≤
      ((4 * ℓ + 5 + sh.S * ((2 ^ μbar - 1) * nbar + 2 * μbar + 1) + nbar + ca2 + 1 : ℕ) : ℚ) /
        cardF + sh.S * εq := by
  apply closedForm_le_uniform _ _ _ _ cardF hc hS _ εq _ hq hq2
  rw [div_mul_cancel₀ _ (by exact_mod_cast hc.ne')]
  exact_mod_cast fieldNum_columnUnion_le ca2 sh ℓ hS μbar nbar hμ hn

end Family

/-! ### The frozen numeric premise in these terms (`P : Params`) -/

section Params
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **exact `|F|`-threshold characterisation** of the frozen premise: `budgetHyp` holds iff the
field numerator is at most `(budget − queryPart)·|F|` and the budget is `< 1`. In particular the
query part must stay below the budget, and then every field with
`|F| ≥ fieldNum / (budget − queryPart)` meets it. -/
theorem budgetHyp_iff_card (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    V03.budgetHyp ca ca2 P ↔
      (fieldNum ca ca2 P.shape (ell p q) : ℚ) ≤
          (P.knowledgeBudget - queryPart P.shape) * Fintype.card F ∧
        P.knowledgeBudget < 1 := by
  have hc : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  unfold V03.budgetHyp
  rw [closedForm_eq, ← le_sub_iff_add_le, div_le_iff₀ hc]

/-- **sufficient conditions on `P`** (per-level form): field size, per-level query terms and a
sum condition give the frozen numeric premise -/
theorem budgetHyp_of_bounds (P : Params F p q) (ca : CACounts) (ca2 : ℕ) (εF : ℚ) (εs : ℕ → ℚ)
    (εT : ℚ) (hF : (fieldNum ca ca2 P.shape (ell p q) : ℚ) ≤ εF * Fintype.card F)
    (hs : ∀ s < P.shape.S - 1, (1 - (P.shape.levelAt s).δ) ^ (P.shape.levelAt s).t ≤ εs s)
    (hT : (1 - P.shape.last.δ) ^ P.shape.last.t ≤ εT)
    (hT2 : (1 - P.shape.δ2) ^ P.shape.aux.t2 ≤ εT)
    (hB : εF + (∑ s ∈ Finset.range (P.shape.S - 1), εs s) + εT ≤ P.knowledgeBudget)
    (h1 : P.knowledgeBudget < 1) : V03.budgetHyp ca ca2 P := by
  have hc : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine ⟨le_trans ?_ hB, h1⟩
  exact closedForm_le ca ca2 P.shape (ell p q) _ εF εs εT
    (by rw [div_le_iff₀ hc]; exact hF) hs hT hT2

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

/-- **admissible-family inequality on `P`, RS factor 1** (`ca = caOf .factor1`, `ca2 = n2`): if
every level has `μ_s ≤ μ̄`, `n_s ≤ n̄`, every query term (levels and `W2`) is `≤ ε_q`, the field
is large enough, `4ℓ+5 + S(μ̄(n̄+2)+1) + n̄ + n2 + 1 ≤ ε_F·|F|`, and `ε_F + S·ε_q ≤ budget < 1`,
then the frozen numeric premise holds -/
theorem budgetHyp_factor1_of_bounds (P : Params F p q) (μbar nbar : ℕ)
    (hμ : ∀ s < P.shape.S, (P.shape.levelAt s).μ ≤ μbar)
    (hn : ∀ s < P.shape.S, ((P.shape.levelAt s).n : ℕ) ≤ nbar) (εF εq : ℚ)
    (hq : ∀ s < P.shape.S, (1 - (P.shape.levelAt s).δ) ^ (P.shape.levelAt s).t ≤ εq)
    (hq2 : (1 - P.shape.δ2) ^ P.shape.aux.t2 ≤ εq)
    (hF : ((4 * ell p q + 5 + P.shape.S * (μbar * (nbar + 2) + 1) + nbar + P.shape.aux.n2 + 1 : ℕ) : ℚ)
      ≤ εF * Fintype.card F)
    (hB : εF + P.shape.S * εq ≤ P.knowledgeBudget) (h1 : P.knowledgeBudget < 1) :
    V03.budgetHyp (caOf .factor1) P.shape.aux.n2 P := by
  refine ⟨le_trans ?_ hB, h1⟩
  apply closedForm_le_uniform _ _ _ _ _ Fintype.card_pos P.adm.2.1 εF εq _ hq hq2
  exact le_trans (by exact_mod_cast fieldNum_factor1_le _ P.shape (ell p q) P.adm.2.1 μbar nbar hμ hn) hF

/-- **admissible-family inequality on `P`, RS column-union fallback** -/
theorem budgetHyp_columnUnion_of_bounds (P : Params F p q) (μbar nbar : ℕ)
    (hμ : ∀ s < P.shape.S, (P.shape.levelAt s).μ ≤ μbar)
    (hn : ∀ s < P.shape.S, ((P.shape.levelAt s).n : ℕ) ≤ nbar) (εF εq : ℚ)
    (hq : ∀ s < P.shape.S, (1 - (P.shape.levelAt s).δ) ^ (P.shape.levelAt s).t ≤ εq)
    (hq2 : (1 - P.shape.δ2) ^ P.shape.aux.t2 ≤ εq)
    (hF : ((4 * ell p q + 5 + P.shape.S * ((2 ^ μbar - 1) * nbar + 2 * μbar + 1) + nbar +
        P.shape.aux.n2 + 1 : ℕ) : ℚ) ≤ εF * Fintype.card F)
    (hB : εF + P.shape.S * εq ≤ P.knowledgeBudget) (h1 : P.knowledgeBudget < 1) :
    V03.budgetHyp (caOf .columnUnion) P.shape.aux.n2 P := by
  refine ⟨le_trans ?_ hB, h1⟩
  apply closedForm_le_uniform _ _ _ _ _ Fintype.card_pos P.adm.2.1 εF εq _ hq hq2
  exact le_trans
    (by exact_mod_cast fieldNum_columnUnion_le _ P.shape (ell p q) P.adm.2.1 μbar nbar hμ hn) hF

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

/-- the frozen target's budget conclusion at the GF(2^128) named model (P05 `bizookModel128`),
from V04's per-shape clause -/
theorem budgets128 [DecidableEq Zook.Char2.Capstone.Field128] {p q : ℕ}
    (P : RSParams Zook.Char2.Capstone.Field128 p q) (idx : SparseIndex Zook.Char2.Capstone.Field128 p q)
    (mode : G4Mode) (acct : TerminalAcct) (hV : RS.V04shape mode acct p q P.shape)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor
      (mkModel P.toParams idx (P05.bizookProver P.toParams idx) (P05.bizookVerifier P.toParams idx)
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

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- **non-vacuity**: `budgetHyp` holds at the frozen GF(2^128) SM-R 2^20 RS bundle
`Profiles.rsParams20` (budget `2^-100`), both G-4 modes (closed form `2^-100.645` / `2^-100.618`;
exact rationals, kernel `decide`) -/
theorem budgetHyp_rsParams20 (mode : G4Mode) :
    V03.budgetHyp (caOf mode) Profiles.rsParams20.shape.aux.n2 Profiles.rsParams20.toParams := by
  refine budgetHyp_of_card_ge _ _ _ (c := 2 ^ 128) (by positivity) field128_fintype_card.ge ?_
    (show (1 : ℚ) / 2 ^ 100 < 1 by norm_num)
  show V03.closedForm (caOf mode) 1024 Profiles.smr20 (ell 64 (2 ^ 20 - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100
  rw [Profiles.ell_20]
  cases mode <;> decide +kernel

/-- hence the budget clause of the GF(2^128) named model (P05 `bizookModel128`) at SM-R 2^20 holds
UNCONDITIONALLY, every sparse index, both G-4 modes -/
theorem budgets_rsParams20 (idx : SparseIndex Field128 64 (2 ^ 20 - 64)) (mode : G4Mode) :
    Zook.Char2.Capstone.Generic.Targets.budgetsFor (P05.bizookModel128 Profiles.rsParams20 idx mode) :=
  budgets_named Profiles.rsParams20.toParams idx mode (budgetHyp_rsParams20 mode)

end NonVacuity

end Necessity

end Zook.Char2.Capstone.V03
