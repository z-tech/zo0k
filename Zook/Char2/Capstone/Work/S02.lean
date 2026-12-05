import Zook.Char2.Capstone.Work.FrontProtocol
import Zook.Char2.Capstone.Work.R09
import Zook.Char2.Capstone.Work.R06
import Zook.Char2.Capstone.Work.I02
import Zook.Char2.Capstone.Work.I04
import IOPKnowledge.Conditioning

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
   * `leafCert_maskSum`  (ε, `1/|F|`): R06.1 (`prob_eps_eq`; R03 affine identity);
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
6. **Indexed family** (§7): `cert_tau`, `cert_eps`, `cert_alpha j` (the `ℓ + 2` members of G06.md
   §9's S02 family), and `not_target_zero`.

No `sorry`, no `axiom`, no `native_decide`. No hypothesis is a security conclusion: the frozen
target needs NO premise; the chain-level round-1 step needs `C07.DC` and level-0 `U` (producers
C07, C02), the ledger rows are definitional for V02a's ledger.
-/

open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.S02

/-! ## 3. Probability and challenge-view adapters -/

section ProbAdapters

/-! The generic `prob` adapters now live in `IOPKnowledge.Conditioning`; these are compatibility
aliases (the duplicated proof bodies have been removed). -/

export IOPKnowledge.Conditioning (prob_mono prob_comp_equiv prob_false prob_le_of_false)

/-- An accepting challenge supplies every prefix decoder witness. When none
exists, the event has probability zero. -/
theorem prob_le_from_acceptance {R : Type} [Fintype R] {accept : R → Bool} {κ : ℚ}
    (hn : 0 ≤ κ) (bound : ∀ r, accept r = true → prob accept ≤ κ) : prob accept ≤ κ := by
  by_cases h : ∃ r, accept r = true
  · exact bound _ h.choose_spec
  · exact prob_le_of_false (fun r => Bool.eq_false_iff.mpr fun hr => h ⟨r, hr⟩) hn

/-- Transport a leaf bound across the challenge encoding when acceptance requires a
successful prefix decode. The decoded value is fixed before sampling the challenge. -/
theorem prob_le_of_decoded {R A D : Type} [Fintype R] [Fintype A] (e : R ≃ A)
    (decoded : Option D) (leaf : D → A → Prop) (accept : R → Bool) {κ : ℚ} (hκ : 0 ≤ κ)
    (incl : ∀ r, accept r = true → ∃ d, decoded = some d ∧ leaf d (e r))
    (bound : ∀ d, decoded = some d → LinearCodes.seedProb (leaf d) ≤ κ) : prob accept ≤ κ := by
  classical
  refine prob_le_from_acceptance hκ fun r hr => ?_
  obtain ⟨d, hd, _⟩ := incl r hr
  let event (a : A) := decide (leaf d a)
  have included : ∀ r, accept r = true → event (e r) = true := by
    intro t ht
    obtain ⟨v, hv, he⟩ := incl t ht
    cases hd.symm.trans hv
    exact decide_eq_true he
  exact (prob_mono included).trans ((prob_comp_equiv e event).le.trans
    ((IOPKnowledge.ProbBridge.seedProb_eq_prob (leaf d)).symm.le.trans (bound d hd)))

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

/-- challenges after the prefix read as `0` -/
theorem viewOf_fch_gt {j : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) j)
    (ρ : Seq (Rand F p q sh) j) (r : ℕ) (h : j < r) : (R00.viewOf pf ρ).fch r = 0 := by
  simp [R00.viewOf, show ¬ (0 < r ∧ r ≤ j) by omega]

/-- the fresh challenge of the last round of a `snoc` prefix -/
theorem fch_fresh {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 1))
    (ρ : Seq (Rand F p q sh) n) (r : Rand F p q sh (n + 1)) :
    (R00.viewOf pf (ρ.snoc r)).fch (n + 1) =
      (ChalView.asField (roundKind (ell p q) sh (n + 1)) r).getD 0 := by
  rw [R00.fch_viewOf pf (ρ.snoc r) n (Nat.lt_succ_self n), snoc_last]

/-- `fch_fresh` read through a field view `e` of the round's challenge type -/
theorem fch_field {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 1))
    (ρ : Seq (Rand F p q sh) n) {e : Rand F p q sh (n + 1) ≃ F}
    (he : ∀ c, ChalView.asField (roundKind (ell p q) sh (n + 1)) c = some (e c))
    (r : Rand F p q sh (n + 1)) : (R00.viewOf pf (ρ.snoc r)).fch (n + 1) = e r := by
  rw [fch_fresh, he r]; rfl

theorem trunc_cell (V : R00.TView F p q sh) (m r i : ℕ) (h1 : 0 < r) (h2 : r ≤ m) :
    (V.trunc m).cell r i = V.cell r i := by
  simp [R00.TView.trunc, h1, h2]

theorem trunc_fch (V : R00.TView F p q sh) (m r : ℕ) (h1 : 0 < r) (h2 : r ≤ m) :
    (V.trunc m).fch r = V.fch r := by
  simp [R00.TView.trunc, h1, h2]

theorem trunc_fch_gt (V : R00.TView F p q sh) (m r : ℕ) (h : m < r) : (V.trunc m).fch r = 0 := by
  simp [R00.TView.trunc, show ¬ (0 < r ∧ r ≤ m) by omega]

theorem trunc_tau (V : R00.TView F p q sh) (m : ℕ) (h : 0 < m) : (V.trunc m).tau = V.tau := by
  simp [R00.TView.trunc, h]

/-- the analysis decoding `D1` reads only round 1 -/
theorem D1_trunc (V : R00.TView F p q sh) (b : CodeFam F) (m : ℕ) (h : 1 ≤ m) :
    R00.D1 (V.trunc m) b = R00.D1 V b := by
  unfold R00.D1 R00.W1w; simp [R00.TView.trunc, h]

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
  simp only [Function.update_apply, R00.alpha, R00.TView.trunc, Fin.ext_iff]
  split_ifs with h1 h2
  · rw [h1]
  · rfl
  · exact hout _ (by omega)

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
  · rw [show i + 2 = 2 + i by omega]
    exact R00.claimAt_of_kind V cs b x (I02.roundKind_front _ _ hpos hi)

/-- a false chain value at a non-terminal round is a false claim -/
theorem not_claim_of_false (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (x : Fin p → F) {j : ℕ}
    {pf : Seq (ProofString (fun _ => F) (len p q sh)) j} {ρ : Seq (Rand F p q sh) j}
    (hne : j ≠ roundsOf p q sh) (hf : R00.chain cs b verifier j x pf ρ = false) :
    ¬ R00.claimAt (R00.viewOf pf ρ) cs b x j :=
  fun h => Bool.false_ne_true (hf.symm.trans ((R00.chain_of_ne cs b verifier hne x pf ρ).mpr h))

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
  apply frontRun_congr <;> intro k hk <;>
    simp [R00.fmsg, R00.alpha, R00.TView.trunc, show k.val + 3 ≤ i + 2 by omega]

end ViewFacts

/-! ## 5. Chain-level stage certificates for the R00 claim family (I06 form, rounds `1 .. ℓ+2`) -/

section ChainSteps
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

theorem lt_roundsOf (p q : ℕ) (sh : Shape) (r : ℕ) (h : r ≤ ell p q + 4) : r < roundsOf p q sh := by
  have := I02.length_schedule_eq (ell p q) sh
  simp only [roundsOf]; omega

open Classical in
/-- **τ stage at the chain level** (`I06.Round1` for R00's claim family): if the named extractor's
`D_B` output does not satisfy the relation, the round-1 claim `C1leaf(wpart D1(W1))(τ)` holds with
probability `≤ κ 1 x ≥ ℓ/|F|` over the actual `Rand 1 = F^ℓ`.
Hypotheses (named producers): `hDC` decoder completeness (C07), `hU` level-0 U (C02) — both only to
identify `D_B` with the analysis decoding (I04 `db_agree`);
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
  have hD : ∀ r, R00.D1 (R00.viewOf pf (ρ.snoc r)) b = decSpec b sh.level0.n sh.level0.K
      sh.level0.m sh.level0.rad (firstWordOf (pf ⟨0, Nat.succ_pos 0⟩)) :=
    fun r => by rw [R00.D1, R00.W1w_viewOf pf (ρ.snoc r) (Nat.succ_pos 0)]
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
  apply prob_le_of_decoded e _ (fun V1 τ => C1leaf cs x (wpart sh.level0 q V1) τ) _ hκ0 hclaim
  intro V1 hdec
  rw [IOPKnowledge.ProbBridge.seedProb_eq_prob]
  exact (R09.prob_C1leaf_le_of_not_sat cs x _
    (by rwa [I04.db_agree b decCol hDC hU x, hdec] at hns)).trans (hτ x)

/-- **ε stage at the chain level** (`I06.RoundStep C κ 0`, Review round 2): a false round-1 claim
(`res̃(τ) ≠ 0` at the decoded `W1`, via R01) survives the fresh `ε` with probability `≤ 1/|F|`
(R06 affine count; `ε` over ALL of `F`, zero counted). No `1 ≤ ℓ` needed. -/
theorem roundStep_eps (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (κ : Ledger F p) (hε : ∀ x, 1 / (Fintype.card F : ℚ) ≤ κ 2 x) :
    I06.RoundStep (R00.chain cs b verifier) κ 0 := by
  intro _ x pf ρ hfalse
  have hne1 : (0 + 1 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (R00.one_lt_roundsOf p q sh)
  set V' := R00.viewOf (pf.take (0 + 1) (Nat.le_succ _)) ρ with hV'def
  have hV' : ∀ r, V' = (R00.viewOf pf (ρ.snoc r)).trunc (0 + 1) := fun r => R00.viewOf_take_snoc pf ρ r
  obtain ⟨e, he⟩ := asField_equiv (F := F) (roundKind (ell p q) sh (0 + 2))
    (Or.inl (I02.roundKind_two (ell p q) sh))
  have hbefore : ¬ R00.claimAt V' cs b x 1 := not_claim_of_false cs b verifier x hne1 hfalse
  have hκ0 : 0 ≤ κ (0 + 2) x := le_trans (by positivity) (hε x)
  let step (v : Fin sh.level0.m → Fin sh.level0.K → F) : StageProgram.Application _ :=
    ⟨ZookStageProgram.epsRow V'.tau (rowTable cs x (wpart sh.level0 q v) .A)
      (rowTable cs x (wpart sh.level0 q v) .B) (rowTable cs x (wpart sh.level0 q v) .C)
      (frontMaskOf sh.level0 q (ell p q) v), (), (pfCell (F := F) pf 2 0 : F), e⟩
  apply StageProgram.Application.refine (R00.D1 V' b) step _ hκ0 (fun _ _ => hε x)
  · exact fun v hd => decide_eq_false fun zero => hbefore ((R00.claimAt_of_kind V' cs b x
      (roundKind_one _ _)).mpr ⟨v, hd, (R01.C1leaf_iff_mle_charTwo cs x _ _).mpr zero⟩)
  · intro r hr
    rw [R00.chain_of_ne cs b verifier (lt_roundsOf p q sh (0 + 2) (by omega)).ne] at hr
    obtain ⟨v, hd, valid⟩ := (claimAt_front _ cs b x 0 (Nat.zero_le _)).mp hr
    refine ⟨v, by rw [hV' r, D1_trunc _ b _ le_rfl]; exact hd, decide_eq_true ?_⟩
    have htau : V'.tau = (R00.viewOf pf (ρ.snoc r)).tau := by rw [hV' r, trunc_tau _ _ Nat.one_pos]
    change frontSumAfter (Qfront _ (e r) V'.tau _ _ _ _) (fun _ => 0) 0 = pfCell pf 2 0
    rwa [htau, ← fch_field pf ρ he r, R00.frontSumAfter_congr _ (fun _ => 0)
      (R00.alpha (R00.viewOf pf (ρ.snoc r))) 0 (fun i h => absurd h (Nat.not_lt_zero _))]

/-- **α stage at the chain level** (`I06.RoundStep C κ (i+1)`, Review round `i+3`, challenge
`α_{i+1}`): a false running claim after round `i+2` survives the fresh `α_{i+1}` with probability
`≤ 3/|F|` (R06.2, characteristic two), for EVERY (malicious) compressed message. -/
theorem roundStep_alpha (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (κ : Ledger F p) (i : ℕ) (hi : i < ell p q)
    (hα : ∀ x, 3 / (Fintype.card F : ℚ) ≤ κ (i + 3) x) :
    I06.RoundStep (R00.chain cs b verifier) κ (i + 1) := by
  intro _ x pf ρ hfalse
  have hne1 : (i + 1 + 1 : ℕ) ≠ roundsOf p q sh := Nat.ne_of_lt (lt_roundsOf p q sh _ (by omega))
  set V' := R00.viewOf (pf.take (i + 1 + 1) (Nat.le_succ _)) ρ with hV'def
  have hV' : ∀ r, V' = (R00.viewOf pf (ρ.snoc r)).trunc (i + 1 + 1) :=
    fun r => R00.viewOf_take_snoc pf ρ r
  have hkind : roundKind (ell p q) sh (i + 1 + 2) = .front (i + 1) := by
    rw [show i + 1 + 2 = 2 + (i + 1) by omega]
    exact I02.roundKind_front _ _ (by omega) (by omega)
  obtain ⟨e, he⟩ := asField_equiv (F := F) (roundKind (ell p q) sh (i + 1 + 2)) (Or.inr ⟨i + 1, hkind⟩)
  have hfresh : ∀ r, (R00.viewOf pf (ρ.snoc r)).fch (i + 3) = e r := fch_field pf ρ he
  have hbefore : ¬ frontClaim V' cs b x i := fun h =>
    not_claim_of_false cs b verifier x hne1 hfalse ((claimAt_front V' cs b x i (by omega)).mpr h)
  have hκ0 : 0 ≤ κ (i + 1 + 2) x := le_trans (by positivity) (hα x)
  let msg : FrontMsg F := (pfCell pf (i + 3) 0, pfCell pf (i + 3) 1, pfCell pf (i + 3) 2)
  let step (v : Fin sh.level0.m → Fin sh.level0.K → F) : StageProgram.Application _ :=
    ⟨ZookStageProgram.alphaRow V'.tau (rowTable cs x (wpart sh.level0 q v) .A)
      (rowTable cs x (wpart sh.level0 q v) .B) (rowTable cs x (wpart sh.level0 q v) .C)
      (frontMaskOf sh.level0 q (ell p q) v) ⟨i, hi⟩,
      ⟨R00.eps V', R00.alpha V', frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') i⟩, msg, e⟩
  apply StageProgram.Application.refine (R00.D1 V' b) step _ hκ0 (fun _ _ => hα x)
  · exact fun v hd => decide_eq_false fun good => hbefore ⟨v, hd, good⟩
  · intro r hr
    rw [R00.chain_of_ne cs b verifier (lt_roundsOf p q sh (i + 1 + 2) (by omega)).ne] at hr
    have hc := (claimAt_front _ cs b x (i + 1) (by omega)).mp hr
    obtain ⟨v, hd, next⟩ :=
      alpha_incl _ cs b x i hi (fun r' hr' => viewOf_fch_gt pf (ρ.snoc r) r' (by omega)) hc
    rw [← hV' r] at hd next
    rw [hfresh r] at next
    exact ⟨v, hd, decide_eq_true next⟩

end ChainSteps

/-! ## 6. I01 lift: the fixed-prefix step bounds give the conditional (RBR) form -/

/-- The mask-sum bound is attained by a constant nonzero residual at every width. -/
theorem eps_tight {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (ℓ : ℕ) :
    prob (fun ε : F => decide (frontSumAfter (Qfront ℓ ε (bitsF (fun _ => 0))
      (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)) (fun _ => 0) 0 = 0)) =
      1 / (Fintype.card F : ℚ) := by
  apply Zook.Char2.Capstone.R06.prob_eps_eq
  simp [R03.mleEval_bits]

end Zook.Char2.Capstone.S02
