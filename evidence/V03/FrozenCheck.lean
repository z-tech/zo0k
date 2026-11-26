import Bizook.Capstone.Work.V03

/-! V03 frozen check (TargetsRev2 rev 7, sha f892871d…). Each `example` restates a FROZEN type
and closes it with a delivered V03 theorem (namespace `Bizook.Capstone.V03`).

1. `G06R2.V03.Target` for every admissible `P`, index, prover/verifier slot and CA counts; its
   body unfolded BY HAND (sumEq ∧ (budgetHyp → all eight `BoundsValid` clauses of
   `mkModel … (declaredLedger …)`)); H00's form of the premise; the premise is exactly the budget
   clause (`budgetHyp ↔ budgetsFor`).
2. Named-slot forms (P05) and both G-4 modes.
3. Symbolic closed form, admissible-family inequalities and the exact |F| threshold.
4. RS/V04 bridges: `RS.V04shape` / `RS.V04profile` ⇒ H04's `V03.budgetHyp`.
5. Necessity (admissible `shapeN12`/`paramsGeneric`: premise false for every budget, budget clause
   false) and non-vacuity (GF(2^128) SM-R 2^20, both modes).
6. V04 FEASIBILITY (not V04's closure): the budget conjunct of `RS.V04shape` at every exhibited
   size k ∈ smrExps, both G-4 tables, by kernel `decide` after `ell_two_pow`; the SM-R 2^24
   factor-1 shape FAILS 2^-100 under the column-union ledger (2^-99.827), as known. -/

open IOPContract Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
  (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ)

/-! ### 1. The frozen target -/

/-- **frozen `V03.Target`** -/
example : G06R2.V03.Target P idx prover verifier ca ca2 :=
  Bizook.Capstone.V03.target P idx prover verifier ca ca2

/-- the frozen body, by hand: sum identity ∧ (numeric premise → every `BoundsValid` clause) -/
example :
    (P.shape.levels ≠ [] →
      (∑ r ∈ Finset.range (schedule (ell p q) P.shape).length,
        kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape (r + 1))) =
        V03.closedForm ca ca2 P.shape (ell p q) (Fintype.card F)) ∧
    ((V03.closedForm ca ca2 P.shape (ell p q) (Fintype.card F) ≤ P.knowledgeBudget ∧
        P.knowledgeBudget < 1) →
      ∀ x : Fin p → F,
        (∀ j : Fin (roundsOf p q P.shape), 0 ≤ declaredLedger ca ca2 q P.shape (j.val + 1) x) ∧
        0 ≤ privacyBudget ∧ 0 ≤ P.knowledgeBudget ∧ P.knowledgeBudget < 1 ∧
        0 ≤ privacyBudget ∧ privacyBudget < 1 ∧
        (∑ j : Fin (roundsOf p q P.shape), declaredLedger ca ca2 q P.shape (j.val + 1) x) ≤
          P.knowledgeBudget ∧
        privacyBudget ≤ privacyBudget) :=
  Bizook.Capstone.V03.target P idx prover verifier ca ca2

/-- the budget conjunct alone, at the frozen `budgetsFor` -/
example (hb : V03.budgetHyp ca ca2 P) :
    Bizook.Capstone.Generic.Targets.budgetsFor
      (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) :=
  Bizook.Capstone.V03.budgets P idx prover verifier ca ca2 hb

/-- the first conjunct is the integrated V02 `sumEq_params` -/
example : V03.sumEq ca ca2 P.shape (ell p q) (Fintype.card F) :=
  (Bizook.Capstone.V03.target P idx prover verifier ca ca2).1

/-- the premise is EXACTLY the budget clause of the declared model -/
example : V03.budgetHyp ca ca2 P ↔
    Bizook.Capstone.Generic.Targets.budgetsFor
      (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)) :=
  Bizook.Capstone.V03.budgetHyp_iff_budgetsFor P idx prover verifier ca ca2

/-- Σ over the model's actual rounds = closed form; closed form ≥ 0 (admissible P) -/
example (x : Fin p → F) :
    (∑ j : Fin (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)).protocol.rounds,
      (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)).bounds.knowledgeError
        (j.val + 1) x) = V03.closedForm ca ca2 P.shape (ell p q) (Fintype.card F) :=
  Bizook.Capstone.V03.sum_declared_eq P ca ca2 x
example : 0 ≤ V03.closedForm ca ca2 P.shape (ell p q) (Fintype.card F) :=
  Bizook.Capstone.V03.closedForm_nonneg_params P ca ca2

/-- H00 feeds the SAME premise `V03.budgetHyp ca ca2 P` to the SAME model: its capstone's
`BoundsValid` half is exactly V03's conclusion -/
example (hb : V03.budgetHyp ca ca2 P) :
    (mkModel P idx prover verifier (declaredLedger ca ca2 q P.shape)).BoundsValid :=
  Bizook.Capstone.V03.budgets P idx prover verifier ca ca2 hb

/-! ### 2. Named slots (P05) and both G-4 modes -/

example : G06R2.V03.Target P idx (Bizook.Capstone.P05.bizookProver P idx)
    (Bizook.Capstone.P05.bizookVerifier P idx) ca ca2 :=
  Bizook.Capstone.V03.target_named P idx ca ca2
example (hb : V03.budgetHyp ca ca2 P) :
    Bizook.Capstone.Generic.Targets.budgetsFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2) :=
  Bizook.Capstone.V03.budgets_namedCA P idx ca ca2 hb
example (mode : G4Mode) (hb : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Bizook.Capstone.Generic.Targets.budgetsFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  Bizook.Capstone.V03.budgets_named P idx mode hb
example (mode : G4Mode) : G06R2.V03.Target P idx prover verifier (caOf mode) P.shape.aux.n2 :=
  Bizook.Capstone.V03.target P idx prover verifier _ _

/-! ### 3. Symbolic closed form and admissible-family inequalities -/

example (sh : Shape) (ℓ cardF : ℕ) :
    V03.closedForm ca ca2 sh ℓ cardF =
      (Bizook.Capstone.V03.fieldNum ca ca2 sh ℓ : ℚ) / cardF + Bizook.Capstone.V03.queryPart sh :=
  Bizook.Capstone.V03.closedForm_eq ca ca2 sh ℓ cardF

/-- exact |F| threshold for the frozen premise -/
example : V03.budgetHyp ca ca2 P ↔
    (Bizook.Capstone.V03.fieldNum ca ca2 P.shape (ell p q) : ℚ) ≤
        (P.knowledgeBudget - Bizook.Capstone.V03.queryPart P.shape) * Fintype.card F ∧
      P.knowledgeBudget < 1 :=
  Bizook.Capstone.V03.budgetHyp_iff_card P ca ca2

/-- the factor-1 parameter-family premise discharge produces the frozen premise -/
example (μbar nbar : ℕ) (hμ : ∀ s < P.shape.S, (P.shape.levelAt s).μ ≤ μbar)
    (hn : ∀ s < P.shape.S, ((P.shape.levelAt s).n : ℕ) ≤ nbar) (εF εq : ℚ)
    (hq : ∀ s < P.shape.S, (1 - (P.shape.levelAt s).δ) ^ (P.shape.levelAt s).t ≤ εq)
    (hq2 : (1 - P.shape.δ2) ^ P.shape.aux.t2 ≤ εq)
    (hF : ((4 * ell p q + 5 + P.shape.S * (μbar * (nbar + 2) + 1) + nbar + P.shape.aux.n2 + 1 : ℕ) : ℚ)
      ≤ εF * Fintype.card F)
    (hB : εF + P.shape.S * εq ≤ P.knowledgeBudget) (h1 : P.knowledgeBudget < 1) :
    V03.budgetHyp (caOf .factor1) P.shape.aux.n2 P :=
  Bizook.Capstone.V03.budgetHyp_factor1_of_bounds P μbar nbar hμ hn εF εq hq hq2 hF hB h1

end Frozen

/-! ### 4. RS / V04 bridges (H04's premise) -/

section Bridges
open Bizook.Capstone
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

example (P : RSParams F p q) (mode : G4Mode) (acct : TerminalAcct)
    (hcard : 2 ^ 128 ≤ Fintype.card F) (hV : RS.V04shape mode acct p q P.shape)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  V03.budgetHyp_of_V04shape P mode acct hcard hV hB

example (mode : G4Mode) (acct : TerminalAcct) (prof : ℕ → Shape)
    (hV : RS.V04profile mode acct prof) {k : ℕ} (hk : k ∈ RS.smrExps)
    (P : RSParams F 64 (2 ^ k - 64)) (hsh : P.shape = prof k) (hcard : 2 ^ 128 ≤ Fintype.card F)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  V03.budgetHyp_of_V04profile mode acct prof hV hk P hsh hcard hB

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- at Field128 with H04's own premise form: `V04shape` ⇒ H04's premise -/
example (P : RSParams Field128 p q) (mode : G4Mode) (hV : RS.V04shape mode {} p q P.shape)
    (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  V03.budgetHyp_of_V04shape P mode {} field128_fintype_card.ge hV hB

end Bridges

/-! ### 5. Necessity and non-vacuity -/

section Necessity
open Bizook.Capstone

/-- admissible bundle (frozen `paramsGeneric`, GF(2^8), shape `shapeN12`) where the premise fails
for every CA counts, and the declared model's budget clause fails -/
example : Adm 1 1 paramsGeneric.shape := paramsGeneric.adm
example (ca : CACounts) (ca2 : ℕ) : ¬ V03.budgetHyp ca ca2 paramsGeneric :=
  V03.not_budgetHyp_shapeN12 paramsGeneric rfl ca ca2
example (idx : SparseIndex GF8 1 1) (prover : ProverFn GF8 1 1 paramsGeneric.shape)
    (verifier : QueryFn GF8 1 1 paramsGeneric.shape) (ca : CACounts) (ca2 : ℕ) :
    ¬ Bizook.Capstone.Generic.Targets.budgetsFor
      (mkModel paramsGeneric idx prover verifier (declaredLedger ca ca2 1 paramsGeneric.shape)) :=
  V03.not_budgetsFor_paramsGeneric idx prover verifier ca ca2

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- the premise holds at GF(2^128) SM-R 2^20, both modes; the named model's budget clause holds -/
example (mode : G4Mode) :
    V03.budgetHyp (caOf mode) Profiles.rsParams20.shape.aux.n2 Profiles.rsParams20.toParams :=
  V03.budgetHyp_rsParams20 mode
example (idx : SparseIndex Field128 64 (2 ^ 20 - 64)) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.budgetsFor (P05.bizookModel128 Profiles.rsParams20 idx mode) :=
  V03.budgets_rsParams20 idx mode

end Necessity

/-! ### 6. V04 FEASIBILITY (budget conjunct of `RS.V04shape` only; NOT V04's closure) -/

section Feasibility
open Bizook.Capstone

/-- factor-1 table: closed form at |F| = 2^128 ≤ 2^-100 for every exhibited size -/
example : ∀ k ∈ RS.smrExps,
    V03.closedForm (caOf .factor1) (Profiles.smrProfile k).aux.n2 (Profiles.smrProfile k)
      (ell 64 (2 ^ k - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100 := by
  intro k hk
  simp only [RS.smrExps, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (rw [V03.ell_two_pow _ (by norm_num)]; decide +kernel)

/-- column-union table (`smrProfileFb`, 2^24 → `smr24fb`) -/
example : ∀ k ∈ RS.smrExps,
    V03.closedForm (caOf .columnUnion) (Profiles.smrProfileFb k).aux.n2 (Profiles.smrProfileFb k)
      (ell 64 (2 ^ k - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100 := by
  intro k hk
  simp only [RS.smrExps, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (rw [V03.ell_two_pow _ (by norm_num)]; decide +kernel)

/-- KNOWN numeric fact (SPEC §13.1): the factor-1 2^24 shape `smr24` (λ_q = 102) FAILS 2^-100
under the column-union ledger (2^-99.827), so the fallback table must use `smr24fb` -/
example : ¬ V03.closedForm (caOf .columnUnion) Profiles.smr24.aux.n2 Profiles.smr24
    (ell 64 (2 ^ 24 - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100 := by
  rw [V03.ell_two_pow _ (by norm_num)]; decide +kernel

/-- the ℕ criterion for one query term (smr24 level 0: n = 2^22, rad = 1572788, t = 151):
`(n−rad)^t · 2^101 ≤ n^t`, i.e. `(1−δ_0)^{t_0} ≤ 2^-101` -/
example : (1 - (Profiles.smr24.levelAt 0).δ) ^ (Profiles.smr24.levelAt 0).t ≤ (1 : ℕ) / ((2 ^ 101 : ℕ) : ℚ) :=
  V03.level_pow_le_of_nat _ 1 (2 ^ 101) (by decide) (by positivity) (by decide +kernel)

end Feasibility
