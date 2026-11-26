import Zook.Char2.Capstone.Work.R09
import Zook.Char2.Capstone.Work.R06
import Zook.Char2.Capstone.Work.I02
import Zook.Char2.Capstone.Work.I04

/-!
# S02 — row randomization and front sumcheck stage certificates (Review rounds `1 .. ℓ+2`)

Task S02 ("Certify row and sumcheck security stages"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 6 (namespace `G06R2`):

```
def S02.Target (P : Params F p q) (cs) (b : CodeFam F) (κ : Ledger F p) : Prop :=
  ∀ x r, 1 ≤ r → r ≤ ell p q + 2 → LeafCert P cs b x (roundKind (ell p q) P.shape r) (κ r x)
```

`κ` is the SLOT produced by V02a (`V02.decl P ca ca2 κ := κ = declaredLedger ca ca2 q P.shape`).
The target is NOT true for an arbitrary `κ` (`not_target_zero`: the zero ledger fails round 2
because R06's ε bound is attained), so it is proved for the producer's ledger and, more generally,
for every ledger whose S02 rows dominate the proved values.

Contents (namespace `Zook.Char2.Capstone.S02`).

1. **Per-kind leaf certificates** (§1), each an existing integrated theorem at the exact frozen
   `LeafCert` row, every (malicious) prefix object universally quantified, challenges over the full
   coin type (zero counted, denominator `|F|`):
   * `leafCert_commitW1` (τ, `ℓ/|F|`): R09 (R01 `satIff` + R02 Schwartz–Zippel);
   * `leafCert_maskSum`  (ε, `1/|F|`): R06.1 (`eps_holds`; R03 affine identity);
   * `leafCert_front`    (α_j, `j ≥ 1`, `3/|F|`): R06.2 (`alpha_holds`; R03 degree 3, R05 char-2
     compressed reconstruction, R04 partial sums).
2. **Round indices and the frozen target** (§2): `s02_rounds` (I02 `roundKind_one/two/front`: the
   rounds `1 .. ℓ+2` are exactly τ, ε, α_1..α_ℓ), `target_of_rows` (any dominating ledger),
   **`target`** (FROZEN target at `declaredLedger ca ca2 q P.shape`), `target_of_decl` (any `κ`
   with `V02.decl`), `target_caseSplit` (the proved case-split column: the S02 part of `V02.just`).
3. **Adapters** (§3–§4): `prob_mono`, `prob_comp_equiv`, the challenge-type equivalences
   (`asField_equiv`, `asTau_equiv`; I02 `chalLaws` content), and the R00 view facts: truncation
   (`D1_trunc`, `Qp_trunc`, …), `alpha_update` (the fresh `α_{i+1}` is the only new coordinate),
   `claimAt_front`, and the deterministic **bad-event inclusion** `alpha_incl`.
4. **Chain-level stage certificates** (§5) for the R00 claim family `R00.chain cs b verifier`
   (the `ClaimFamily` slot producer) in the exact I06 shapes:
   * `round1` / `round1_declared`: `I06.Round1` (τ). Premises `hDC` (C07 decoder completeness) and
     level-0 `hU` (C02), used only to identify the named extractor's `D_B` with the analysis
     decoding `D1` (I04 `db_agree`);
   * `roundStep_eps` (`I06.RoundStep C κ 0`, round 2), `roundStep_alpha` (`n = i+1`, round
     `i+3`), `roundSteps` / `roundSteps_declared` (`∀ n ≤ ℓ`), `chain_s02` (both).
   Each proof: `¬C_{r−1}(prefix) ∧ C_r(prefix, ρ_r)` ⇒ the component event at the fresh challenge
   with every other object read from the prefix view (fixed before the challenge); the fresh
   challenge is transported to `F` / `F^ℓ` along the frozen `RoundKind.Chal` equivalence.
5. **I01 lift** (§6): `condProb_chainBad_le` — a chain step gives
   `Pr[chainBad (n+1) | C (n+1) = false] ≤ κ (n+2) x` on `T × Rand (n+2) × E` for ANY prefix map.
6. **Indexed family** (§7): `cert_tau`, `cert_eps`, `cert_alpha j` (the `ℓ + 2` members of G06.md
   §9's S02 family), and `not_target_zero`.

No `sorry`, no `axiom`, no `native_decide`. No hypothesis is a security conclusion: the frozen
target needs NO premise; the chain-level round-1 step needs `C07.DC` and level-0 `U` (producers
C07, C02), the ledger rows are definitional for V02a's ledger.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.S02

/-! ## 1. Per-kind leaf certificates -/

section Leaf
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **τ row** (`LeafCert .commitW1`): R09 (R01 `satIff` + R02 Schwartz–Zippel) at `ℓ/|F|`. -/
theorem leafCert_commitW1 (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (cells ℓ' : ℕ) {κr : ℚ}
    (hκ : (ell p q : ℚ) / Fintype.card F ≤ κr) :
    LeafCert P cs b x (.commitW1 cells ℓ') κr := by
  intro V hns
  exact (R09.prob_C1leaf_le_of_not_sat cs x _ hns).trans hκ

/-- **ε row** (`LeafCert .maskSum`): R06.1 at `1/|F|`. -/
theorem leafCert_maskSum (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) {κr : ℚ} (hκ : 1 / (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x .maskSum κr := by
  intro h1 τ α az bz cz M μt hres
  exact (Zook.Char2.Capstone.R06.eps_holds (ell p q) h1 τ α az bz cz M μt hres).trans hκ

/-- **α_j row** (`LeafCert (.front j)`, `j ≥ 1`): R06.2 at `3/|F|`. -/
theorem leafCert_front (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (j : ℕ) (hj : 1 ≤ j) {κr : ℚ}
    (hκ : 3 / (Fintype.card F : ℚ) ≤ κr) :
    LeafCert P cs b x (.front j) κr := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  intro h ε τ az bz cz M α run msg hne
  exact (Zook.Char2.Capstone.R06.alpha_holds (ell p q) ⟨i + 1 - 1, h⟩ ε τ az bz cz M α run msg hne).trans hκ

end Leaf

/-! ## 2. Round indices of the S02 family and the frozen target -/

section Rounds
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the S02 rounds `1 .. ℓ+2` are exactly `τ` (round 1), `ε` (round 2) and `α_j` (round `j+2`,
`1 ≤ j ≤ ℓ`), by the integrated I02 index lemmas -/
theorem s02_rounds (ℓ : ℕ) (sh : Shape) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ ℓ + 2) :
    (r = 1 ∧ roundKind ℓ sh r = .commitW1 (sh.level0.n * sh.level0.m) ℓ) ∨
      (r = 2 ∧ roundKind ℓ sh r = .maskSum) ∨
      (∃ j, 1 ≤ j ∧ j ≤ ℓ ∧ r = j + 2 ∧ roundKind ℓ sh r = .front j) := by
  rcases (show r = 1 ∨ r = 2 ∨ ∃ j, 1 ≤ j ∧ j ≤ ℓ ∧ r = j + 2 by
    rcases Nat.lt_or_ge r 3 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨r - 2, by omega, by omega, by omega⟩)) with rfl | rfl | ⟨j, hj1, hj2, rfl⟩
  · exact Or.inl ⟨rfl, roundKind_one ℓ sh⟩
  · exact Or.inr (Or.inl ⟨rfl, I02.roundKind_two ℓ sh⟩)
  · refine Or.inr (Or.inr ⟨j, hj1, hj2, rfl, ?_⟩)
    rw [show j + 2 = 2 + j by omega]
    exact I02.roundKind_front ℓ sh hj1 hj2

/-- **S02 from row values**: every ledger `κ` whose S02 rows dominate the PROVED values
(`ℓ/|F|` at round 1, `1/|F|` at round 2, `3/|F|` at rounds `j+2`) satisfies the frozen target.
The three row hypotheses are numeric; for the declared ledger they hold by definition
(`target`, producer V02a / `V02.decl`). -/
theorem target_of_rows (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (κ : Ledger F p)
    (hτ : ∀ x, (ell p q : ℚ) / Fintype.card F ≤ κ 1 x)
    (hε : ∀ x, 1 / (Fintype.card F : ℚ) ≤ κ 2 x)
    (hα : ∀ x j, 1 ≤ j → j ≤ ell p q → 3 / (Fintype.card F : ℚ) ≤ κ (j + 2) x) :
    G06R2.S02.Target P cs b κ := by
  intro x r h1 h2
  rcases s02_rounds (ell p q) P.shape r h1 h2 with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨j, hj1, hj2, rfl, hk⟩
  · rw [hk]; exact leafCert_commitW1 P cs b x _ _ (hτ x)
  · rw [hk]; exact leafCert_maskSum P cs b x (hε x)
  · rw [hk]; exact leafCert_front P cs b x j hj1 (hα x j hj1 hj2)

/-- the declared ledger's S02 rows (V02a / frozen `declaredLedger`) -/
theorem declared_row_tau (sh : Shape) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) :
    declaredLedger ca ca2 q sh 1 x = (ell p q : ℚ) / Fintype.card F := by
  simp only [declaredLedger, roundKind_one, kappaProfile]

theorem declared_row_eps (sh : Shape) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) :
    declaredLedger ca ca2 q sh 2 x = 1 / (Fintype.card F : ℚ) := by
  simp only [declaredLedger, I02.roundKind_two, kappaProfile]

theorem declared_row_alpha (sh : Shape) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ ell p q) :
    declaredLedger ca ca2 q sh (j + 2) x = 3 / (Fintype.card F : ℚ) := by
  simp only [declaredLedger, show j + 2 = 2 + j by omega, I02.roundKind_front _ sh hj1 hj2,
    kappaProfile]

/-- **FROZEN `G06R2.S02.Target` at the declared ledger** (the slot `κ` substituted by its producer
V02a: `declaredLedger ca ca2 q P.shape`), for every admissible `P`, constraint system `cs`, code
family `b` and CA counts. -/
theorem target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S02.Target P cs b (declaredLedger ca ca2 q P.shape) :=
  target_of_rows P cs b _ (fun x => (declared_row_tau P.shape ca ca2 x).ge)
    (fun x => (declared_row_eps P.shape ca ca2 x).ge)
    (fun x j hj1 hj2 => (declared_row_alpha P.shape ca ca2 x j hj1 hj2).ge)

/-- the frozen target for any ledger satisfying the frozen declaration `V02.decl` (producer V02a) -/
theorem target_of_decl (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) (κ : Ledger F p) (hdecl : V02.decl P ca ca2 κ) :
    G06R2.S02.Target P cs b κ := by
  rw [hdecl]; exact target P cs b ca ca2

/-- the frozen target at the PROVED (case-split) column: the S02 part of `V02.just` -/
theorem target_caseSplit (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S02.Target P cs b
      (fun r _ => kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r)) :=
  target_of_rows P cs b _
    (fun _ => by simp only [roundKind_one, kappaCaseSplit, le_refl])
    (fun _ => by simp only [I02.roundKind_two, kappaCaseSplit, le_refl])
    (fun _ j hj1 hj2 => by
      simp only [show j + 2 = 2 + j by omega, I02.roundKind_front _ _ hj1 hj2, kappaCaseSplit, le_refl])

end Rounds

/-! ## 3. Probability and challenge-view adapters -/

section ProbAdapters

/-- monotonicity of `prob` under event inclusion -/
theorem prob_mono {Ω : Type} [Fintype Ω] {E E' : Ω → Bool} (h : ∀ ω, E ω = true → E' ω = true) :
    prob E ≤ prob E' := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω

/-- `prob` is invariant under relabelling the uniform sample space by a bijection -/
theorem prob_comp_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Bool) :
    prob (fun ω => E (e ω)) = prob E := by
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_false {Ω : Type} [Fintype Ω] : prob (fun _ : Ω => false) = 0 := by
  simp [prob]

/-- an impossible event has probability `0`, hence is bounded by any nonnegative row -/
theorem prob_le_of_false {Ω : Type} [Fintype Ω] {E : Ω → Bool} (h : ∀ ω, E ω = false) {κ : ℚ}
    (hκ : 0 ≤ κ) : prob E ≤ κ := by
  calc prob E ≤ prob (fun _ : Ω => false) := prob_mono fun ω hω => by rw [h ω] at hω; exact hω
    _ = 0 := prob_false
    _ ≤ κ := hκ

variable {F : Type}

/-- field-challenge rounds (`ε`, `α_j`): the challenge type IS `F` and `asField` reads it -/
theorem asField_equiv (k : RoundKind) (hk : k = .maskSum ∨ ∃ j, k = .front j) :
    ∃ e : k.Chal F ≃ F, ∀ c, ChalView.asField k c = some (e c) := by
  rcases hk with rfl | ⟨j, rfl⟩ <;> exact ⟨Equiv.refl _, fun _ => rfl⟩

/-- the `τ` round: the challenge type IS `F^ℓ` and `asTau` reads it -/
theorem asTau_equiv (k : RoundKind) (ℓ : ℕ) (hk : ∃ a, k = .commitW1 a ℓ) :
    ∃ e : k.Chal F ≃ (Fin ℓ → F), ∀ c, ChalView.asTau k c = some ⟨ℓ, e c⟩ := by
  obtain ⟨a, rfl⟩ := hk
  exact ⟨Equiv.refl _, fun _ => rfl⟩

/-- the last entry of `ρ.snoc r` is `r` -/
theorem snoc_last {α : ℕ → Type} {n : ℕ} (ρ : Seq α n) (r : α (n + 1)) (h : n < n + 1) :
    ρ.snoc r ⟨n, h⟩ = r := by
  simp [Seq.snoc, Fin.snoc]

end ProbAdapters

/-! ## 4. Transcript-view facts for the R00 claim chain (rounds `1 .. ℓ+2`) -/

section ViewFacts
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the cells of a prefix view: a function of the proof strings only (never of challenges) -/
def pfCell {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j) : ℕ → ℕ → F :=
  fun r i => if h : 0 < r ∧ r ≤ j then R00.cellD (pf ⟨r - 1, by omega⟩) i else 0

theorem viewOf_cell {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) : (R00.viewOf pf ρ).cell = pfCell pf := rfl

/-- challenges after the prefix read as `0` -/
theorem viewOf_fch_gt {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (r : ℕ) (h : j < r) : (R00.viewOf pf ρ).fch r = 0 := by
  have hr : ¬ (0 < r ∧ r ≤ j) := by omega
  simp [R00.viewOf, hr]

/-- the fresh challenge of the last round of a `snoc` prefix -/
theorem fch_fresh {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 1))
    (ρ : Seq (Rand F p q sh) n) (r : Rand F p q sh (n + 1)) :
    (R00.viewOf pf (ρ.snoc r)).fch (n + 1) =
      (ChalView.asField (roundKind (ell p q) sh (n + 1)) r).getD 0 := by
  rw [R00.fch_viewOf pf (ρ.snoc r) n (Nat.lt_succ_self n), snoc_last]

theorem trunc_cell (V : R00.TView F p q sh) (m r i : ℕ) (h1 : 0 < r) (h2 : r ≤ m) :
    (V.trunc m).cell r i = V.cell r i := by
  simp [R00.TView.trunc, h1, h2]

theorem trunc_fch (V : R00.TView F p q sh) (m r : ℕ) (h1 : 0 < r) (h2 : r ≤ m) :
    (V.trunc m).fch r = V.fch r := by
  simp [R00.TView.trunc, h1, h2]

theorem trunc_fch_gt (V : R00.TView F p q sh) (m r : ℕ) (h : m < r) : (V.trunc m).fch r = 0 := by
  have hr : ¬ (0 < r ∧ r ≤ m) := by omega
  simp [R00.TView.trunc, hr]

theorem trunc_tau (V : R00.TView F p q sh) (m : ℕ) (h : 0 < m) : (V.trunc m).tau = V.tau := by
  simp [R00.TView.trunc, h]

/-- the analysis decoding `D1` reads only round 1 -/
theorem D1_trunc (V : R00.TView F p q sh) (b : CodeFam F) (m : ℕ) (h : 1 ≤ m) :
    R00.D1 (V.trunc m) b = R00.D1 V b := by
  have hW : R00.W1w (V.trunc m) = R00.W1w V := by
    funext y c
    exact trunc_cell V m 1 _ Nat.one_pos h
  simp only [R00.D1, hW]

theorem eps_trunc (V : R00.TView F p q sh) (m : ℕ) (h : 2 ≤ m) : R00.eps (V.trunc m) = R00.eps V :=
  trunc_fch V m 2 (by omega) h

theorem muT_trunc (V : R00.TView F p q sh) (m : ℕ) (h : 2 ≤ m) : R00.muT (V.trunc m) = R00.muT V :=
  trunc_cell V m 2 0 (by omega) h

/-- `Q'` reads only `ε` (round 2), `τ` (round 1) and the decoded `W1` -/
theorem Qp_trunc (V : R00.TView F p q sh) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (V1 : Fin sh.level0.m → Fin sh.level0.K → F) (m : ℕ) (h : 2 ≤ m) :
    R00.Qp (V.trunc m) cs x V1 = R00.Qp V cs x V1 := by
  simp only [R00.Qp, eps_trunc V m h, trunc_tau V m (by omega)]

omit [Fintype F] [DecidableEq F] in
/-- the front running claim reads only messages and challenges of earlier rounds -/
theorem frontRun_congr {ℓ : ℕ} (μ : F) (m m' : Fin ℓ → FrontMsg F) (α α' : Fin ℓ → F) :
    ∀ k, (∀ i : Fin ℓ, i.val < k → m i = m' i) → (∀ i : Fin ℓ, i.val < k → α i = α' i) →
      frontRun μ m α k = frontRun μ m' α' k
  | 0, _, _ => rfl
  | k + 1, hm, hα => by
    have ih := frontRun_congr μ m m' α α' k (fun i hi => hm i (by omega)) (fun i hi => hα i (by omega))
    simp only [frontRun]
    split_ifs with h
    · rw [ih, hm ⟨k, h⟩ (by simp), hα ⟨k, h⟩ (by simp)]
    · exact ih

/-- the challenge vector `α` of a view of prefix length `i+3` is the truncated one with the
fresh `α_{i+1}` (round `i+3`) written at coordinate `i` -/
theorem alpha_update (V : R00.TView F p q sh) (i : ℕ) (hi : i < ell p q)
    (hout : ∀ r, i + 3 < r → V.fch r = 0) :
    R00.alpha V = Function.update (R00.alpha (V.trunc (i + 2))) ⟨i, hi⟩ (V.fch (i + 3)) := by
  funext k
  by_cases hk : k = ⟨i, hi⟩
  · subst hk
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hk]
    have hk' : k.val ≠ i := fun h => hk (Fin.ext h)
    simp only [R00.alpha]
    rcases Nat.lt_or_gt_of_ne hk' with hlt | hgt
    · rw [trunc_fch V (i + 2) (k.val + 3) (by omega) (by omega)]
    · rw [trunc_fch_gt V (i + 2) (k.val + 3) (by omega), hout _ (by omega)]

/-- the R00 front claim after round `i + 2` (`i = 0`: the `ε` round, `maskSum`; `i ≥ 1`: the
`α_i` round, `front i`) -/
def frontClaim (V : R00.TView F p q sh) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (i : ℕ) : Prop :=
  ∃ V1, R00.D1 V b = some V1 ∧
    frontSumAfter (R00.Qp V cs x V1) (R00.alpha V) i = frontRun (R00.muT V) (R00.fmsg V) (R00.alpha V) i

theorem claimAt_front (V : R00.TView F p q sh) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (i : ℕ) (hi : i ≤ ell p q) :
    R00.claimAt V cs b x (i + 2) ↔ frontClaim V cs b x i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact R00.claimAt_of_kind V cs b x (I02.roundKind_two (ell p q) sh)
  · have hk : roundKind (ell p q) sh (i + 2) = .front i := by
      rw [show i + 2 = 2 + i by omega]; exact I02.roundKind_front _ _ hpos hi
    exact R00.claimAt_of_kind V cs b x hk

/-- **bad-event inclusion, `α_{i+1}` round** (deterministic): if the claim after round `i+3`
holds, then the R06.2 component event holds at the fresh `α_{i+1}`, with EVERY other object
(decoded `W1`, tables, mask coins, `ε`, `τ`, earlier `α`, running claim, compressed message)
read from the truncated prefix view, i.e. fixed before the challenge. -/
theorem alpha_incl (V : R00.TView F p q sh) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (i : ℕ) (hi : i < ell p q)
    (hout : ∀ r, i + 3 < r → V.fch r = 0) (h : frontClaim V cs b x (i + 1)) :
    ∃ V1, R00.D1 (V.trunc (i + 2)) b = some V1 ∧
      frontSumAfter (R00.Qp (V.trunc (i + 2)) cs x V1)
          (Function.update (R00.alpha (V.trunc (i + 2))) ⟨i, hi⟩ (V.fch (i + 3))) (i + 1) =
        frontStep (frontRun (R00.muT (V.trunc (i + 2))) (R00.fmsg (V.trunc (i + 2)))
            (R00.alpha (V.trunc (i + 2))) i)
          (V.cell (i + 3) 0, V.cell (i + 3) 1, V.cell (i + 3) 2) (V.fch (i + 3)) := by
  obtain ⟨V1, hD, heq⟩ := h
  refine ⟨V1, by rw [D1_trunc V b _ (by omega)]; exact hD, ?_⟩
  rw [Qp_trunc V cs x V1 _ (by omega), ← alpha_update V i hi hout, heq,
    R00.frontRun_succ _ _ _ i hi, muT_trunc V _ (by omega)]
  congr 1
  apply frontRun_congr
  · intro k hk
    simp only [R00.fmsg]
    rw [trunc_cell V _ _ _ (by omega) (by omega), trunc_cell V _ _ _ (by omega) (by omega),
      trunc_cell V _ _ _ (by omega) (by omega)]
  · intro k hk
    simp only [R00.alpha]
    rw [trunc_fch V _ _ (by omega) (by omega)]

end ViewFacts

/-! ## 5. Chain-level stage certificates for the R00 claim family (I06 form, rounds `1 .. ℓ+2`) -/

section ChainSteps
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

theorem lt_roundsOf (p q : ℕ) (sh : Shape) (r : ℕ) (h : r ≤ ell p q + 2) : r < roundsOf p q sh := by
  have := I02.length_schedule_eq (ell p q) sh
  simp only [roundsOf]
  omega

open Classical in
/-- **τ stage at the chain level** (`I06.Round1` for R00's claim family): if the named extractor's
`D_B` output does not satisfy the relation, the round-1 claim `C1leaf(wpart D1(W1))(τ)` holds with
probability `≤ κ 1 x ≥ ℓ/|F|` over the actual `Rand 1 = F^ℓ`.
Hypotheses (named producers): `hDC` decoder completeness (C07), `hU` level-0 U (C02; RS:
`I04.level0_u_rs`) — both only to identify `D_B` with the analysis decoding (I04 `db_agree`);
`hτ` the declared row (V02a). -/
theorem round1 (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (hDC : C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol) (hU : (levelCode b sh.level0).U)
    (verifier : QueryFn F p q sh) (κ : Ledger F p)
    (hτ : ∀ x, (ell p q : ℚ) / Fintype.card F ≤ κ 1 x) :
    I06.Round1 cs b decCol (R00.chain cs b verifier) κ := by
  intro x pf ρ hns
  obtain ⟨e, he⟩ := asTau_equiv (F := F) (roundKind (ell p q) sh 1) (ell p q) ⟨_, roundKind_one _ _⟩
  have hne1 : (1 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (R00.one_lt_roundsOf p q sh)
  have hD : ∀ r, R00.D1 (R00.viewOf pf (ρ.snoc r)) b =
      decSpec b sh.level0.n sh.level0.K sh.level0.m sh.level0.rad (firstWordOf (pf ⟨0, Nat.succ_pos 0⟩)) := by
    intro r
    rw [R00.D1, R00.W1w_viewOf pf (ρ.snoc r) (Nat.succ_pos 0)]
  have htau : ∀ r, (R00.viewOf pf (ρ.snoc r)).tau = e r := fun r =>
    R00.tau_viewOf pf (ρ.snoc r) (Nat.succ_pos 0) (e r) (by rw [snoc_last]; exact he r)
  have hclaim : ∀ r, R00.chain cs b verifier 1 x pf (ρ.snoc r) = true →
      ∃ V1, decSpec b sh.level0.n sh.level0.K sh.level0.m sh.level0.rad
          (firstWordOf (pf ⟨0, Nat.succ_pos 0⟩)) = some V1 ∧ C1leaf cs x (wpart sh.level0 q V1) (e r) := by
    intro r hr
    rw [R00.chain_of_ne cs b verifier hne1] at hr
    obtain ⟨V1, h1, h2⟩ := (R00.claimAt_of_kind _ cs b x (roundKind_one _ _)).mp hr
    exact ⟨V1, (hD r) ▸ h1, (htau r) ▸ h2⟩
  have hκ0 : 0 ≤ κ 1 x := le_trans (by positivity) (hτ x)
  cases hdec : decSpec b sh.level0.n sh.level0.K sh.level0.m sh.level0.rad
      (firstWordOf (pf ⟨0, Nat.succ_pos 0⟩)) with
  | none =>
    refine prob_le_of_false (fun r => ?_) hκ0
    cases hC : R00.chain cs b verifier 1 x pf (ρ.snoc r)
    · rfl
    · obtain ⟨V1, h1, _⟩ := hclaim r hC
      rw [hdec] at h1
      cases h1
  | some V1 =>
    have hsat : ¬ cs.Sat x (wpart sh.level0 q V1) := by
      have h := hns
      rw [I04.db_agree b decCol hDC hU x, hdec] at h
      exact h
    calc prob (fun r : Rand F p q sh 1 => R00.chain cs b verifier 1 x pf (ρ.snoc r))
        ≤ prob (fun r : Rand F p q sh 1 => decide (C1leaf cs x (wpart sh.level0 q V1) (e r))) :=
          prob_mono fun r hr => by
            obtain ⟨V1', h1, h2⟩ := hclaim r hr
            rw [hdec] at h1
            cases h1
            exact decide_eq_true h2
      _ = prob (fun τ : Fin (ell p q) → F => decide (C1leaf cs x (wpart sh.level0 q V1) τ)) :=
          prob_comp_equiv e (fun τ => decide (C1leaf cs x (wpart sh.level0 q V1) τ))
      _ ≤ (ell p q : ℚ) / Fintype.card F := R09.prob_C1leaf_le_of_not_sat cs x _ hsat
      _ ≤ κ 1 x := hτ x

/-- **ε stage at the chain level** (`I06.RoundStep C κ 0`, Review round 2): a false round-1 claim
(`res̃(τ) ≠ 0` at the decoded `W1`, via R01) survives the fresh `ε` with probability `≤ 1/|F|`
(R06 affine count; `ε` over ALL of `F`, zero counted). No `1 ≤ ℓ` needed. -/
theorem roundStep_eps (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (κ : Ledger F p) (hε : ∀ x, 1 / (Fintype.card F : ℚ) ≤ κ 2 x) :
    I06.RoundStep (R00.chain cs b verifier) κ 0 := by
  intro _ x pf ρ hfalse
  have hne1 : (0 + 1 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (R00.one_lt_roundsOf p q sh)
  have hne2 : (0 + 2 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (lt_roundsOf p q sh 2 (by omega))
  set V' := R00.viewOf (pf.take (0 + 1) (Nat.le_succ _)) ρ with hV'def
  have hV' : ∀ r, V' = (R00.viewOf pf (ρ.snoc r)).trunc (0 + 1) := fun r => R00.viewOf_take_snoc pf ρ r
  obtain ⟨e, he⟩ := asField_equiv (F := F) (roundKind (ell p q) sh (0 + 2))
    (Or.inl (I02.roundKind_two (ell p q) sh))
  have hfresh : ∀ r, (R00.viewOf pf (ρ.snoc r)).fch 2 = e r := by
    intro r
    rw [fch_fresh pf ρ r, he r, Option.getD_some]
  have hbefore : ¬ R00.claimAt V' cs b x 1 := by
    intro h
    rw [← R00.chain_of_ne cs b verifier hne1] at h
    rw [h] at hfalse
    exact Bool.noConfusion hfalse
  have hκ0 : 0 ≤ κ (0 + 2) x := le_trans (by positivity) (hε x)
  -- every object of the claim after round 2 except `ε` is read from the round-1 view `V'`
  have hincl : ∀ r, R00.chain cs b verifier (0 + 2) x pf (ρ.snoc r) = true →
      ∃ V1, R00.D1 V' b = some V1 ∧
        frontSumAfter (Qfront (ell p q) (e r) V'.tau (rowTable cs x (wpart sh.level0 q V1) .A)
          (rowTable cs x (wpart sh.level0 q V1) .B) (rowTable cs x (wpart sh.level0 q V1) .C)
          (frontMaskOf sh.level0 q (ell p q) V1)) (R00.alpha V') 0 = pfCell pf 2 0 := by
    intro r hr
    rw [R00.chain_of_ne cs b verifier hne2] at hr
    obtain ⟨V1, h1, h2⟩ := (claimAt_front _ cs b x 0 (Nat.zero_le _)).mp hr
    refine ⟨V1, by rw [hV' r, D1_trunc _ b _ le_rfl]; exact h1, ?_⟩
    have htau : V'.tau = (R00.viewOf pf (ρ.snoc r)).tau := by
      rw [hV' r, trunc_tau _ _ Nat.one_pos]
    rw [htau, ← hfresh r,
      R00.frontSumAfter_congr _ (R00.alpha V') (R00.alpha (R00.viewOf pf (ρ.snoc r))) 0
        (fun i hi => absurd hi (Nat.not_lt_zero _))]
    exact h2
  cases hD : R00.D1 V' b with
  | none =>
    refine prob_le_of_false (fun r => ?_) hκ0
    cases hC : R00.chain cs b verifier (0 + 2) x pf (ρ.snoc r)
    · rfl
    · obtain ⟨V1, h1, _⟩ := hincl r hC
      rw [hD] at h1
      cases h1
  | some V1 =>
    have hres : mleEval (fun b' => rowTable cs x (wpart sh.level0 q V1) .A b' *
        rowTable cs x (wpart sh.level0 q V1) .B b' + rowTable cs x (wpart sh.level0 q V1) .C b') V'.tau ≠ 0 := by
      intro h0
      apply hbefore
      exact (R00.claimAt_of_kind V' cs b x (roundKind_one _ _)).mpr
        ⟨V1, hD, (R01.C1leaf_iff_mle_charTwo cs x _ _).mpr h0⟩
    let G : F → Bool := fun ε => decide (frontSumAfter (Qfront (ell p q) ε V'.tau
      (rowTable cs x (wpart sh.level0 q V1) .A) (rowTable cs x (wpart sh.level0 q V1) .B)
      (rowTable cs x (wpart sh.level0 q V1) .C) (frontMaskOf sh.level0 q (ell p q) V1))
      (R00.alpha V') 0 = pfCell pf 2 0)
    calc prob (fun r : Rand F p q sh (0 + 2) => R00.chain cs b verifier (0 + 2) x pf (ρ.snoc r))
        ≤ prob (fun r : Rand F p q sh (0 + 2) => G (e r)) :=
          prob_mono fun r hr => by
            obtain ⟨V1', h1, h2⟩ := hincl r hr
            rw [hD] at h1
            cases h1
            exact decide_eq_true h2
      _ = prob G := prob_comp_equiv e G
      _ ≤ (1 : ℕ) / (Fintype.card F : ℚ) :=
          Zook.Char2.Capstone.R06.prob_le_of_card _ 1
            (Zook.Char2.Capstone.R06.card_eps_le (ell p q) V'.tau (R00.alpha V') _ _ _ _ _ hres _
              fun ε hε => of_decide_eq_true hε)
      _ ≤ κ (0 + 2) x := by simpa using hε x

/-- **α stage at the chain level** (`I06.RoundStep C κ (i+1)`, Review round `i+3`, challenge
`α_{i+1}`): a false running claim after round `i+2` survives the fresh `α_{i+1}` with probability
`≤ 3/|F|` (R06.2, characteristic two), for EVERY (malicious) compressed message. -/
theorem roundStep_alpha (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (κ : Ledger F p) (i : ℕ) (hi : i < ell p q)
    (hα : ∀ x, 3 / (Fintype.card F : ℚ) ≤ κ (i + 3) x) :
    I06.RoundStep (R00.chain cs b verifier) κ (i + 1) := by
  intro _ x pf ρ hfalse
  have hne1 : (i + 1 + 1 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (lt_roundsOf p q sh _ (by omega))
  have hne2 : (i + 1 + 2 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (lt_roundsOf p q sh _ (by omega))
  set V' := R00.viewOf (pf.take (i + 1 + 1) (Nat.le_succ _)) ρ with hV'def
  have hV' : ∀ r, V' = (R00.viewOf pf (ρ.snoc r)).trunc (i + 1 + 1) :=
    fun r => R00.viewOf_take_snoc pf ρ r
  have hkind : roundKind (ell p q) sh (i + 1 + 2) = .front (i + 1) := by
    rw [show i + 1 + 2 = 2 + (i + 1) by omega]
    exact I02.roundKind_front _ _ (by omega) (by omega)
  obtain ⟨e, he⟩ := asField_equiv (F := F) (roundKind (ell p q) sh (i + 1 + 2)) (Or.inr ⟨i + 1, hkind⟩)
  have hfresh : ∀ r, (R00.viewOf pf (ρ.snoc r)).fch (i + 3) = e r := by
    intro r
    show (R00.viewOf pf (ρ.snoc r)).fch (i + 1 + 1 + 1) = e r
    rw [fch_fresh pf ρ r, he r, Option.getD_some]
  have hbefore : ¬ frontClaim V' cs b x i := by
    intro h
    have h' := (claimAt_front V' cs b x i (by omega)).mpr h
    rw [← R00.chain_of_ne cs b verifier hne1] at h'
    rw [h'] at hfalse
    exact Bool.noConfusion hfalse
  have hκ0 : 0 ≤ κ (i + 1 + 2) x := le_trans (by positivity) (hα x)
  let msg : FrontMsg F := (pfCell pf (i + 3) 0, pfCell pf (i + 3) 1, pfCell pf (i + 3) 2)
  have hincl : ∀ r, R00.chain cs b verifier (i + 1 + 2) x pf (ρ.snoc r) = true →
      ∃ V1, R00.D1 V' b = some V1 ∧
        frontSumAfter (R00.Qp V' cs x V1) (Function.update (R00.alpha V') ⟨i, hi⟩ (e r)) (i + 1) =
          frontStep (frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') i) msg (e r) := by
    intro r hr
    rw [R00.chain_of_ne cs b verifier hne2] at hr
    have hc := (claimAt_front _ cs b x (i + 1) (by omega)).mp hr
    have hout : ∀ r', i + 3 < r' → (R00.viewOf pf (ρ.snoc r)).fch r' = 0 :=
      fun r' hr' => viewOf_fch_gt pf (ρ.snoc r) r' (by omega)
    obtain ⟨V1, h1, h2⟩ := alpha_incl _ cs b x i hi hout hc
    rw [← hV' r] at h1 h2
    rw [hfresh r] at h2
    exact ⟨V1, h1, h2⟩
  cases hD : R00.D1 V' b with
  | none =>
    refine prob_le_of_false (fun r => ?_) hκ0
    cases hC : R00.chain cs b verifier (i + 1 + 2) x pf (ρ.snoc r)
    · rfl
    · obtain ⟨V1, h1, _⟩ := hincl r hC
      rw [hD] at h1
      cases h1
  | some V1 =>
    have hne : frontSumAfter (R00.Qp V' cs x V1) (R00.alpha V') i ≠
        frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') i := fun h => hbefore ⟨V1, hD, h⟩
    let G : F → Bool := fun Y => decide (frontSumAfter (R00.Qp V' cs x V1)
      (Function.update (R00.alpha V') ⟨i, hi⟩ Y) (i + 1) =
        frontStep (frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') i) msg Y)
    calc prob (fun r : Rand F p q sh (i + 1 + 2) => R00.chain cs b verifier (i + 1 + 2) x pf (ρ.snoc r))
        ≤ prob (fun r : Rand F p q sh (i + 1 + 2) => G (e r)) :=
          prob_mono fun r hr => by
            obtain ⟨V1', h1, h2⟩ := hincl r hr
            rw [hD] at h1
            cases h1
            exact decide_eq_true h2
      _ = prob G := prob_comp_equiv e G
      _ ≤ 3 / (Fintype.card F : ℚ) :=
          Zook.Char2.Capstone.R06.alpha_holds (ell p q) ⟨i, hi⟩ (R00.eps V') V'.tau _ _ _ _ (R00.alpha V')
            _ msg hne
      _ ≤ κ (i + 1 + 2) x := hα x

/-- **all S02 chain steps** (Review rounds `2 .. ℓ+2`, `I06.RoundStep` indices `n = 0 .. ℓ`) for
any ledger whose S02 rows dominate the proved values -/
theorem roundSteps (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (κ : Ledger F p) (hε : ∀ x, 1 / (Fintype.card F : ℚ) ≤ κ 2 x)
    (hα : ∀ x j, 1 ≤ j → j ≤ ell p q → 3 / (Fintype.card F : ℚ) ≤ κ (j + 2) x) :
    ∀ n, n ≤ ell p q → I06.RoundStep (R00.chain cs b verifier) κ n
  | 0, _ => roundStep_eps cs b verifier κ hε
  | i + 1, h => roundStep_alpha cs b verifier κ i (by omega) fun x => hα x (i + 1) (by omega) h

/-- `round1` at the declared ledger (V02a) -/
theorem round1_declared (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (hDC : C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol) (hU : (levelCode b sh.level0).U)
    (verifier : QueryFn F p q sh) (ca : CACounts) (ca2 : ℕ) :
    I06.Round1 cs b decCol (R00.chain cs b verifier) (declaredLedger ca ca2 q sh) :=
  round1 cs b decCol hDC hU verifier _ fun x => (declared_row_tau sh ca ca2 x).ge

/-- `roundSteps` at the declared ledger (V02a) -/
theorem roundSteps_declared (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (ca : CACounts) (ca2 : ℕ) :
    ∀ n, n ≤ ell p q → I06.RoundStep (R00.chain cs b verifier) (declaredLedger ca ca2 q sh) n :=
  roundSteps cs b verifier _ (fun x => (declared_row_eps sh ca ca2 x).ge)
    fun x j hj1 hj2 => (declared_row_alpha sh ca ca2 x j hj1 hj2).ge

/-- **the S02 part of I06** for R00's claim family at the declared ledger: round 1 (τ) and every
local step of rounds `2 .. ℓ+2` (ε, α_1 … α_ℓ). Premises: `hDC` (C07) and level-0 `hU` (C02), used
ONLY to identify `D_B` with the analysis decoding in round 1. -/
theorem chain_s02 (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (hDC : C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol) (hU : (levelCode b sh.level0).U)
    (verifier : QueryFn F p q sh) (ca : CACounts) (ca2 : ℕ) :
    I06.Round1 cs b decCol (R00.chain cs b verifier) (declaredLedger ca ca2 q sh) ∧
      ∀ n, n ≤ ell p q → I06.RoundStep (R00.chain cs b verifier) (declaredLedger ca ca2 q sh) n :=
  ⟨round1_declared cs b decCol hDC hU verifier ca ca2, roundSteps_declared cs b verifier ca ca2⟩

end ChainSteps

/-! ## 6. I01 lift: the fixed-prefix step bounds give the conditional (RBR) form -/

section Lift
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- **Conditional form of a chain step** on the contract coin space `T × Rand (n+2) × E` (prior
coins `T` through ANY prefix map `P₁`, fresh challenge, independent extractor coins `E`):
`Pr[chainBad (n+1) | claim (n+1) false] ≤ κ (n+2) x`. The bad event is the exact `chainBad`
conjunction `¬C_{n+1}(prefix) ∧ C_{n+2}(prefix, ρ_{n+2})`; zero conditioning mass is covered by
`0 ≤ κ`. Lift: I01 `condProb_triple_le_of_fiber`. -/
theorem condProb_chainBad_le {T E : Type} [Fintype T] [Fintype E] (C : ClaimFamily F p q sh)
    (κ : Ledger F p) (n : ℕ) (hn : n + 1 < roundsOf p q sh) (hstep : I06.RoundStep C κ n)
    (x : Fin p → F) (hκ : 0 ≤ κ (n + 2) x)
    (P₁ : T → Seq (ProofString (fun _ => F) (len p q sh)) (n + 2) × Seq (Rand F p q sh) (n + 1)) :
    condProb (Ω := T × Rand F p q sh (n + 2) × E)
      (fun ω => chainBad C (n + 1) x (P₁ ω.1).1 ((P₁ ω.1).2.snoc ω.2.1))
      (fun ω => !C (n + 1) x ((P₁ ω.1).1.take (n + 1) (Nat.le_succ _)) (P₁ ω.1).2) ≤ κ (n + 2) x := by
  refine Zook.Char2.Capstone.I01.condProb_triple_le_of_fiber (R := Rand F p q sh (n + 2))
    (fun t _ => !C (n + 1) x ((P₁ t).1.take (n + 1) (Nat.le_succ _)) (P₁ t).2)
    (fun t r _ => chainBad C (n + 1) x (P₁ t).1 ((P₁ t).2.snoc r)) hκ fun t _ hc => ?_
  have hfalse : C (n + 1) x ((P₁ t).1.take (n + 1) (Nat.le_succ _)) (P₁ t).2 = false := by
    simpa using hc
  calc prob (fun r : Rand F p q sh (n + 2) => chainBad C (n + 1) x (P₁ t).1 ((P₁ t).2.snoc r))
      ≤ prob (fun r : Rand F p q sh (n + 2) => C (n + 2) x (P₁ t).1 ((P₁ t).2.snoc r)) :=
        prob_mono fun r hr => by
          simp only [chainBad, Bool.and_eq_true] at hr
          exact hr.2
    _ ≤ κ (n + 2) x := hstep hn x (P₁ t).1 (P₁ t).2 hfalse

end Lift

/-! ## 7. Indexed per-round certificates (the `ℓ + 2` members of the S02 family, G06.md §9)
and the role of the ledger slot -/

section Indexed
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- round 1 (`τ`): `LeafCert` at the declared row `ℓ/|F|` -/
theorem cert_tau (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) :
    LeafCert P cs b x (roundKind (ell p q) P.shape 1) (declaredLedger ca ca2 q P.shape 1 x) :=
  target P cs b ca ca2 x 1 le_rfl (by omega)

/-- round 2 (`ε`): `LeafCert` at the declared row `1/|F|` -/
theorem cert_eps (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) :
    LeafCert P cs b x (roundKind (ell p q) P.shape 2) (declaredLedger ca ca2 q P.shape 2 x) :=
  target P cs b ca ca2 x 2 (by omega) (by omega)

/-- round `j + 2` (`α_j`, `1 ≤ j ≤ ℓ`): `LeafCert` at the declared row `3/|F|` -/
theorem cert_alpha (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j ≤ ell p q) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (j + 2)) (declaredLedger ca ca2 q P.shape (j + 2) x) :=
  target P cs b ca ca2 x (j + 2) (by omega) (by omega)

/-- **The ledger slot is load-bearing.** With `ℓ ≥ 1` the zero ledger FAILS the frozen target at
round 2: R06's ε bound is attained (probability exactly `1/|F| > 0`, `prob_eps_eq`). So the frozen
`S02.Target P cs b κ` is not provable for an arbitrary `κ`; it is proved for the producer's ledger
(V02a, `target`), or any ledger dominating the proved rows (`target_of_rows`). -/
theorem not_target_zero (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (hℓ : 1 ≤ ell p q) : ¬ G06R2.S02.Target P cs b (fun _ _ => 0) := by
  intro h
  have h2 := h 0 2 (by omega) (by omega)
  rw [I02.roundKind_two] at h2
  have hres : mleEval (fun b' : Fin (ell p q) → Fin 2 => (fun _ => (0 : F)) b' * (fun _ => (0 : F)) b' +
      (fun _ => (1 : F)) b') (bitsF (fun _ => 0)) ≠ 0 := by
    rw [R03.mleEval_bits]
    simp
  have hle := h2 hℓ (bitsF (fun _ => 0)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) 0 hres
  rw [Zook.Char2.Capstone.R06.prob_eps_eq _ _ _ _ _ _ _ _ hres] at hle
  have hpos : (0 : ℚ) < 1 / (Fintype.card F : ℚ) := by
    have : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  exact absurd hle (not_le.mpr hpos)

end Indexed

end Zook.Char2.Capstone.S02
