import Zook.Char2.Capstone.Work.S04
import Zook.Char2.Capstone.Work.P01

/-!
# I06 — every Review bad transition of the R00 claim chain is dominated by a component event

Task I06 ("Dominate Review bad transitions by component events"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 6 (namespace `G06R2`):

```
def I06.Target [CharP F 2] (cs) {sh} (b) (decCol) (C : ClaimFamily F p q sh) (κ : Ledger F p) (ca ca2) :=
  CodeHyps b sh ca ca2 → C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol →
    Round1 cs b decCol C κ ∧ ∀ n, RoundStep C κ n
```

`C` and `κ` are SLOTS (producers R00 and V02.decl). The statement is FALSE for free `C`, free `κ`
(§6: the zero ledger fails at the λ round for every shape with level-0/`W2` unique decoding), and
— at the declared ledger — for a free NON-admissible shape (§7: a Lean counterexample where a
switch source level has `rad > n`, so the declared switch row is negative, while `CodeHyps` and
`C07.DC` hold). What is proved:

* `target` (the slot producers, admissible shape): for every `P : Params` (so `Adm p q P.shape`),
  `cs`, `b`, `decCol`, `ca`, `ca2`,
  `I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs)) (declaredLedger ca ca2 q P.shape) ca ca2`;
  `target_adm` is the same in the frozen binder shape with the premise `Adm p q sh`;
  `target_v02a`, `target_of_decl`, `target_caseSplit`, `target_model` (H00/S06 instance);
* `target_of_dom` / `target_adm_of_dom`: every ledger dominating the proved (case-split) column on
  rounds `1 … k`, and every verifier whose Query bit is the P01 decision core (HYP-RP).

Proof structure (the native route; no ArkLib/z-lean protocol layer):
1. `Agree m V V'` (§1): two transcript views agree on rounds `≤ m`; every derived object of R00's
   verifier state (`D1`, `D2`, `pub`, `Qp`, fold/stage objects, `stageIn`, the claims) depends only
   on the rounds it reads (prefix-fixedness, the "coefficients fixed BEFORE the challenge" trap).
2. `Dcl` (§2): the canonical stage claim `D_{s,j}`; the η / switch / fold claims are its forms
   (`claim_of_Dcl`, via R00 `eta_of_start0`, `switchClaim_iff_start`), and `D_{s,μ_s}` is the
   stage-end claim (`not_stageEnd`, via R00 `foldClaim_end_iff`).
3. `fixView` (§3): the challenge-free view of a step (prefix challenges + ALL proof cells, including
   the current string, sent before the challenge); the full view agrees with it through round
   `n+1` (`agree_full`), so does the previous claim's view (`agree_prev`); the fresh challenge is
   transported to `F`, `QueryTuple × F^t` or `QueryTuple × QueryTuple` by `Equiv.refl` along the
   frozen kinds. The decision round is unfolded without casts (`chain_term`, HYP-RP).
4. Per-round steps (§4) for rounds `ℓ+3 … k`: λ (R08.1), η (R08.2, `Level0Adm`), fold
   (C06 F^sm: U, CA), switch (C06 SW: `StepAdm`, U), γ (C06 N6′: U, CA(1)), terminal (C06 TERM).
   Rounds `1 … ℓ+2` are the integrated S02 chain steps (`S02.round1`, `S02.roundSteps`).
5. Assembly (§5) along I02's partition (S04 `round_cases`), the declared ledger dominating the
   proved column at admissible shapes (S03 `caseSplit_le_profile`).

Premises: exactly the frozen `CodeHyps` and `C07.DC`, plus `Adm` (inside `Params`) and the slot
producers. Integrated facts used as lemmas (not assumptions): M01 `stageStart_holds`,
`maskCoeffEq_holds`; C02 `decSpecOfU`; P01 `hypRP_holds`. No `sorry`, `admit`, `axiom` or
`native_decide`.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.I06

/-! ## 1. Agreement of transcript views up to a round -/

section Agree
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- two transcript views agree on every round `1 ≤ r ≤ m` (cells, field and switch challenges)
and on `τ` -/
structure Agree (m : ℕ) (V V' : R00.TView F p q sh) : Prop where
  cell : ∀ r, 0 < r → r ≤ m → V.cell r = V'.cell r
  fch : ∀ r, 0 < r → r ≤ m → V.fch r = V'.fch r
  tau : V.tau = V'.tau
  sw : ∀ r, 0 < r → r ≤ m → V.sw r = V'.sw r

variable {m : ℕ} {V V' : R00.TView F p q sh}

theorem Agree.mono (h : Agree m V V') {m' : ℕ} (hm : m' ≤ m) : Agree m' V V' :=
  ⟨fun r h1 h2 => h.cell r h1 (h2.trans hm), fun r h1 h2 => h.fch r h1 (h2.trans hm), h.tau,
    fun r h1 h2 => h.sw r h1 (h2.trans hm)⟩

theorem Agree.symm (h : Agree m V V') : Agree m V' V :=
  ⟨fun r h1 h2 => (h.cell r h1 h2).symm, fun r h1 h2 => (h.fch r h1 h2).symm, h.tau.symm,
    fun r h1 h2 => (h.sw r h1 h2).symm⟩

/-! ### index facts -/

omit [Field F] [Fintype F] [DecidableEq F] in
theorem stageBase_ge (ℓ : ℕ) (sh : Shape) (s : ℕ) : ℓ + 4 ≤ stageBase ℓ sh s := by
  unfold stageBase; omega

omit [Field F] [Fintype F] [DecidableEq F] in
theorem foldIdx_pos (ℓ : ℕ) (sh : Shape) (s j : ℕ) : 0 < foldIdx ℓ sh s j := by
  unfold foldIdx stageBase; omega

omit [Field F] [Fintype F] [DecidableEq F] in
theorem foldIdx_mono (ℓ : ℕ) (sh : Shape) (s : ℕ) {j j' : ℕ} (h : j ≤ j') :
    foldIdx ℓ sh s j ≤ foldIdx ℓ sh s j' := by
  unfold foldIdx; omega

omit [Field F] [Fintype F] [DecidableEq F] in
theorem switchIdx_eq (ℓ : ℕ) (sh : Shape) (s : ℕ) :
    switchIdx ℓ sh s = foldIdx ℓ sh s (sh.levelAt s).μ + 1 := rfl

omit [Field F] [Fintype F] [DecidableEq F] in
theorem switchIdx_pos (ℓ : ℕ) (sh : Shape) (s : ℕ) : 0 < switchIdx ℓ sh s := by
  rw [switchIdx_eq]; omega

omit [Field F] [Fintype F] [DecidableEq F] in
theorem stageBase_mono (ℓ : ℕ) (sh : Shape) {s s' : ℕ} (h : s ≤ s') :
    stageBase ℓ sh s ≤ stageBase ℓ sh s' := by
  rw [I02.stageBase_eq, I02.stageBase_eq]
  have := I02.pre_mono sh.levels s s' h
  omega

omit [Field F] [Fintype F] [DecidableEq F] in
/-- a switch before stage `s` happened no later than the start of stage `s` -/
theorem switchIdx_le_stageBase (ℓ : ℕ) (sh : Shape) {s' s : ℕ} (h : s' < s) (hs : s ≤ sh.S) :
    switchIdx ℓ sh s' ≤ stageBase ℓ sh s := by
  have e : switchIdx ℓ sh s' = stageBase ℓ sh (s' + 1) := by
    rw [I02.stageBase_succ ℓ sh s' (by omega)]; rfl
  rw [e]
  exact stageBase_mono ℓ sh (by omega)

omit [Field F] [Fintype F] [DecidableEq F] in
/-- the γ round follows the last fold of the last stage -/
theorem blindIdx_eq_last (ℓ : ℕ) (sh : Shape) (hne : sh.levels ≠ []) :
    blindIdx ℓ sh = foldIdx ℓ sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ + 1 := by
  have hS : 0 < sh.S := by
    unfold Shape.S; exact List.length_pos_iff.2 hne
  have h1 := I02.pre_succ sh.levels (sh.S - 1) (by unfold Shape.S at hS ⊢; omega)
  have h2 := I02.pre_length sh.levels
  have hback : (I02.back sh).length = sh.sumMu + (sh.S - 1) := by
    simp only [I02.back, length_backRounds 0 _ hne, Shape.sumMu, Shape.S]
  rw [I02.blindIdx_eq, hback, foldIdx, I02.stageBase_eq]
  simp only [Shape.levelAt, Shape.S, Shape.sumMu] at h1 h2 hS ⊢
  rw [show sh.levels.length - 1 + 1 = sh.levels.length by omega] at h1
  omega

/-! ### derived objects agree -/

theorem W1w_eq (h : Agree m V V') (hm : 1 ≤ m) : R00.W1w V = R00.W1w V' := by
  funext y c; simp only [R00.W1w, h.cell 1 Nat.one_pos hm]

theorem D1_eq (h : Agree m V V') (hm : 1 ≤ m) (b : CodeFam F) : R00.D1 V b = R00.D1 V' b := by
  simp only [R00.D1, W1w_eq h hm]

theorem W2w_eq (h : Agree m V V') (hm : ell p q + 3 ≤ m) : R00.W2w V = R00.W2w V' := by
  funext y; simp only [R00.W2w, h.cell (ell p q + 3) (by omega) hm]

theorem D2_eq (h : Agree m V V') (hm : ell p q + 3 ≤ m) (b : CodeFam F) : R00.D2 V b = R00.D2 V' b := by
  simp only [R00.D2, W2w_eq h hm]

theorem eps_eq (h : Agree m V V') (hm : 2 ≤ m) : R00.eps V = R00.eps V' := h.fch 2 (by omega) hm

theorem muT_eq (h : Agree m V V') (hm : 2 ≤ m) : R00.muT V = R00.muT V' := by
  simp only [R00.muT, h.cell 2 (by omega) hm]

theorem alpha_eq (h : Agree m V V') (hm : ell p q + 2 ≤ m) : R00.alpha V = R00.alpha V' := by
  funext i; have hi := i.isLt; simp only [R00.alpha]; exact h.fch _ (by omega) (by omega)

theorem fmsg_eq (h : Agree m V V') (hm : ell p q + 2 ≤ m) : R00.fmsg V = R00.fmsg V' := by
  funext i; have hi := i.isLt; simp only [R00.fmsg, h.cell (i.val + 3) (by omega) (by omega)]

theorem frontR_eq (h : Agree m V V') (hm : ell p q + 2 ≤ m) :
    frontRun (R00.muT V) (R00.fmsg V) (R00.alpha V) (ell p q) =
      frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') (ell p q) := by
  rw [muT_eq h (by omega), fmsg_eq h hm, alpha_eq h hm]

theorem Qp_eq (h : Agree m V V') (hm : 2 ≤ m) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (x : Fin p → F) (V1 : Fin sh.level0.m → Fin sh.level0.K → F) :
    R00.Qp V cs x V1 = R00.Qp V' cs x V1 := by
  simp only [R00.Qp, eps_eq h hm, h.tau]

theorem pub_eq (h : Agree m V V') (hm : ell p q + 4 ≤ m) (x : Fin p → F) :
    R00.pub V x = R00.pub V' x := by
  have hR := frontR_eq h (by omega)
  unfold R00.pub
  rw [hR, h.tau, eps_eq h (by omega), alpha_eq h (by omega),
    h.fch (ell p q + 3) (by omega) (by omega), h.fch (ell p q + 4) (by omega) hm,
    h.cell (ell p q + 4) (by omega) hm]

/-- `Φ'` reads only `x, τ, ε, α, λ, R` of the public data (never `η, T, U`) -/
theorem PhiLam_congr (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    {pub pub' : FrontPub F p (ell p q)} (hx : pub.x = pub'.x) (hτ : pub.τ = pub'.τ)
    (hε : pub.ε = pub'.ε) (hα : pub.α = pub'.α) (hl : pub.lam = pub'.lam) (hR : pub.R = pub'.R)
    (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) :
    PhiLam cs pub w M aux = PhiLam cs pub' w M aux := by
  obtain ⟨x, τ, ε, α, lam, η, T, U, R⟩ := pub
  obtain ⟨x', τ', ε', α', lam', η', T', U', R'⟩ := pub'
  simp only at hx hτ hε hα hl hR
  subst hx hτ hε hα hl hR
  rfl

theorem PhiLam_eq (h : Agree m V V') (hm : ell p q + 3 ≤ m)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) (w : Fin q → F)
    (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) :
    PhiLam cs (R00.pub V x) w M aux = PhiLam cs (R00.pub V' x) w M aux :=
  PhiLam_congr (pub := R00.pub V x) (pub' := R00.pub V' x) cs rfl h.tau (eps_eq h (by omega))
    (alpha_eq h (by omega))
    (h.fch (ell p q + 3) (by omega) hm) (frontR_eq h (by omega)) w M aux

/-! ### fold objects -/

theorem theta_eq (h : Agree m V V') {s j : ℕ} (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.theta V s j = R00.theta V' s j :=
  h.fch _ (foldIdx_pos _ _ _ _) hm

theorem foldMsg_eq (h : Agree m V V') {s j : ℕ} (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.foldMsg V s j = R00.foldMsg V' s j := by
  simp only [R00.foldMsg, h.cell _ (foldIdx_pos _ _ _ _) hm]

omit [Fintype F] [DecidableEq F] in
theorem foldsN_congr' {W : Type} [Add W] [SMul F W] (μ : ℕ) {θ θ' : ℕ → F} (g : ℕ → W) :
    ∀ j, (∀ i, 1 ≤ i → i ≤ j → θ i = θ' i) → R00.foldsN μ θ j g = R00.foldsN μ θ' j g
  | 0, _ => rfl
  | j + 1, h => by
    simp only [R00.foldsN]
    rw [foldsN_congr' μ g j (fun i h1 h2 => h i h1 (by omega)), h (j + 1) (by omega) le_rfl]

theorem kerAt_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (s j : ℕ)
    (hm : foldIdx (ell p q) sh s j ≤ m) : R00.kerAt V st s j = R00.kerAt V' st s j := by
  unfold R00.kerAt
  exact foldsN_congr' _ _ j fun i _ h2 => theta_eq h (le_trans (foldIdx_mono _ _ _ h2) hm)

theorem wordAt_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (s j : ℕ)
    (hm : foldIdx (ell p q) sh s j ≤ m) : R00.wordAt V st s j = R00.wordAt V' st s j := by
  funext y
  unfold R00.wordAt
  exact foldsN_congr' _ _ j fun i _ h2 => theta_eq h (le_trans (foldIdx_mono _ _ _ h2) hm)

theorem runAt_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (s : ℕ) :
    ∀ j, foldIdx (ell p q) sh s j ≤ m → R00.runAt V st s j = R00.runAt V' st s j
  | 0, _ => rfl
  | j + 1, hm => by
    simp only [R00.runAt]
    rw [runAt_eq h st s j (le_trans (foldIdx_mono _ _ _ (by omega)) hm), foldMsg_eq h hm,
      theta_eq h hm]

theorem thetaList_eq (h : Agree m V V') (s j : ℕ) (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.thetaList V s j = R00.thetaList V' s j := by
  unfold R00.thetaList
  congr 1
  funext i
  exact theta_eq h (le_trans (foldIdx_mono _ _ _ (by omega : i.val + 1 ≤ j)) hm)

theorem foldClaim_iff (h : Agree m V V') (b : CodeFam F) (l : LevelShape) (s j : ℕ)
    (st : R00.StageIn F sh.K2) (f2 : Fin sh.K2 → F) (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.foldClaim V b l s j st f2 ↔ R00.foldClaim V' b l s j st f2 := by
  unfold R00.foldClaim
  rw [wordAt_eq h st s j hm, kerAt_eq h st s j hm, thetaList_eq h s j hm, runAt_eq h st s j hm]

/-! ### stage-end and switch objects -/

theorem thetaVec_eq (h : Agree m V V') (s : ℕ) (hm : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m) :
    R00.thetaVec V s = R00.thetaVec V' s := by
  funext i
  exact theta_eq h (le_trans (foldIdx_mono _ _ _ (by omega)) hm)

theorem σ2End_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (s : ℕ)
    (hm : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m) : R00.σ2End V st s = R00.σ2End V' st s := by
  simp only [R00.σ2End, thetaVec_eq h s hm]

theorem kEnd_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (l : LevelShape) (s : ℕ)
    (hm : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m) : R00.kEnd V st l s = R00.kEnd V' st l s := by
  funext i; simp only [R00.kEnd, kerAt_eq h st s _ hm]

theorem FEnd_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (l : LevelShape) (s : ℕ)
    (hm : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m) : R00.FEnd V st l s = R00.FEnd V' st l s := by
  funext y; simp only [R00.FEnd, wordAt_eq h st s _ hm]

theorem runEnd_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (s : ℕ)
    (hm : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m) : R00.runEnd V st s = R00.runEnd V' st s :=
  runAt_eq h st s _ hm

theorem swChal_eq (h : Agree m V V') (s : ℕ) (hm : switchIdx (ell p q) sh s ≤ m) :
    R00.swChal V s = R00.swChal V' s := by
  simp only [R00.swChal, h.sw _ (switchIdx_pos _ _ _) hm]

theorem switchStep_eq (h : Agree m V V') (st : R00.StageIn F sh.K2) (b : CodeFam F) (s : ℕ)
    (hm : switchIdx (ell p q) sh s ≤ m) : R00.switchStep V st b s = R00.switchStep V' st b s := by
  have hm' : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m := by rw [switchIdx_eq] at hm; omega
  simp only [R00.switchStep, kEnd_eq h st _ s hm', swChal_eq h s hm, σ2End_eq h st s hm',
    runEnd_eq h st s hm', FEnd_eq h st _ s hm', h.cell _ (switchIdx_pos _ _ _) hm]

theorem start0_eq (h : Agree m V V') (hm : ell p q + 4 ≤ m)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) :
    R00.start0 V cs x = R00.start0 V' cs x := by
  simp only [R00.start0, pub_eq h hm x, h.cell 1 Nat.one_pos (by omega)]

theorem stageIn_eq (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (hm : ell p q + 4 ≤ m) :
    ∀ s, (∀ s', s' < s → switchIdx (ell p q) sh s' ≤ m) →
      R00.stageIn V cs b x s = R00.stageIn V' cs b x s
  | 0, _ => start0_eq h hm cs x
  | s + 1, hs => by
    show R00.switchStep V (R00.stageIn V cs b x s) b s = R00.switchStep V' (R00.stageIn V' cs b x s) b s
    rw [stageIn_eq h cs b x hm s (fun s' h' => hs s' (by omega))]
    exact switchStep_eq h _ b s (hs s (by omega))

/-- stage `s < S` inputs agree once the views agree through the start of stage `s` -/
theorem stageIn_eq_of (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) {s : ℕ} (hs : s ≤ sh.S) (hm : stageBase (ell p q) sh s ≤ m) :
    R00.stageIn V cs b x s = R00.stageIn V' cs b x s :=
  stageIn_eq h cs b x (le_trans (stageBase_ge _ _ _) hm) s
    fun _ h' => le_trans (switchIdx_le_stageBase _ _ h' hs) hm

theorem switchClaim_iff (h : Agree m V V') (b : CodeFam F) (l l' : LevelShape) (s : ℕ)
    (st : R00.StageIn F sh.K2) (f2 : Fin sh.K2 → F) (hm : switchIdx (ell p q) sh s ≤ m) :
    R00.switchClaim V b l l' s st f2 ↔ R00.switchClaim V' b l l' s st f2 := by
  have hm' : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m := by rw [switchIdx_eq] at hm; omega
  unfold R00.switchClaim
  rw [h.cell _ (switchIdx_pos _ _ _) hm, kEnd_eq h st _ s hm', σ2End_eq h st s hm',
    runEnd_eq h st s hm', FEnd_eq h st _ s hm', h.sw _ (switchIdx_pos _ _ _) hm]

theorem frontClaim_iff (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (i : ℕ) (hm : ell p q + 2 ≤ m) :
    S02.frontClaim V cs b x i ↔ S02.frontClaim V' cs b x i := by
  unfold S02.frontClaim
  rw [D1_eq h (by omega) b, alpha_eq h hm, muT_eq h (by omega), fmsg_eq h hm]
  simp only [Qp_eq h (by omega) cs x]

/-- the λ claim (after round `ℓ+3`) reads only rounds `≤ ℓ+3` -/
theorem lamClaim_iff (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (hm : ell p q + 3 ≤ m) :
    (∃ V1 f2, R00.D1 V b = some V1 ∧ R00.D2 V b = some f2 ∧
      PhiLam cs (R00.pub V x) (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1)
        (auxOf sh f2) = 0) ↔
    (∃ V1 f2, R00.D1 V' b = some V1 ∧ R00.D2 V' b = some f2 ∧
      PhiLam cs (R00.pub V' x) (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1)
        (auxOf sh f2) = 0) := by
  rw [D1_eq h (by omega) b, D2_eq h hm b]
  simp only [PhiLam_eq h hm cs x]

/-- the γ claim (after round `k−1`) reads only rounds `≤ k−1` -/
theorem gammaClaim_iff (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (hne : sh.levels ≠ []) (hm : blindIdx (ell p q) sh ≤ m) :
    R00.gammaClaim V b sh.last (R00.stageIn V cs b x (sh.S - 1)) ↔
      R00.gammaClaim V' b sh.last (R00.stageIn V' cs b x (sh.S - 1)) := by
  have hb := blindIdx_eq_last (ell p q) sh hne
  have hb5 := I02.blindIdx_eq (ell p q) sh
  have hf : foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ ≤ m := by omega
  rw [stageIn_eq_of h cs b x (by omega) (le_trans (by unfold foldIdx; omega) hf)]
  unfold R00.gammaClaim
  rw [h.cell _ (by omega) hm, FEnd_eq h _ _ _ hf, W2w_eq h (by omega), kEnd_eq h _ _ _ hf,
    σ2End_eq h _ _ hf, h.fch _ (by omega) hm, runEnd_eq h _ _ hf]

end Agree

/-! ## 2. The canonical stage claim `D_{s,j}` and the stage-start bridges -/

section Stage
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- `D_{s,j}` on a view: the decoded `W2` exists and the fold claim of stage `s` after `j` folds
holds (the claim after Review round `foldIdx s j`; for `j = 0` the stage-start claim) -/
def Dcl (V : R00.TView F p q sh) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (s j : ℕ) : Prop :=
  ∃ f2, R00.D2 V b = some f2 ∧ R00.foldClaim V b (sh.levelAt s) s j (R00.stageIn V cs b x s) f2

theorem Dcl_iff {m : ℕ} {V V' : R00.TView F p q sh} (h : Agree m V V')
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)
    {s j : ℕ} (hs : s ≤ sh.S) (hm : foldIdx (ell p q) sh s j ≤ m) :
    Dcl V cs b x s j ↔ Dcl V' cs b x s j := by
  have h4 := stageBase_ge (ell p q) sh s
  have hst := stageIn_eq_of h cs b x hs (le_trans (by unfold foldIdx; omega) hm)
  unfold Dcl
  rw [D2_eq h (le_trans (by unfold foldIdx; omega) hm) b, hst]
  exact exists_congr fun f2 => and_congr Iff.rfl (foldClaim_iff h b _ s j _ f2 hm)

/-- **stage claims are chain claims**: `D_{s,j}` implies the R00 claim after round `foldIdx s j`
(`j ≥ 1`: the fold claim itself; `j = 0, s = 0`: the η claim via `R00.eta_of_start0`;
`j = 0, s ≥ 1`: the switch claim via `R00.switchClaim_iff_start`). Premises: `M01.stageStart`,
`C02.decSpecOfU`, level-0 U. -/
theorem claim_of_Dcl (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (b : CodeFam F) (hU0 : (levelCode b sh.level0).U) (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) {s j : ℕ}
    (hs : s < sh.S) (hj : j ≤ (sh.levelAt s).μ) (hD : Dcl V cs b x s j) :
    R00.claimAt V cs b x (foldIdx (ell p q) sh s j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · cases s with
    | zero =>
      have e : foldIdx (ell p q) sh 0 0 = ell p q + 4 := by simp [foldIdx, stageBase]
      rw [e, R00.claimAt_of_kind V cs b x (I02.roundKind_gadget _ _)]
      obtain ⟨f2, hD2, hfc⟩ := hD
      rw [R00.levelAt_zero] at hfc
      obtain ⟨V1, hD1, hb⟩ := R00.eta_of_start0 hst hdec b hU0 V cs x f2 hfc
      exact ⟨V1, f2, hD1, hD2, hb⟩
    | succ s' =>
      have e : foldIdx (ell p q) sh (s' + 1) 0 = switchIdx (ell p q) sh s' := by
        rw [foldIdx, I02.stageBase_succ _ _ s' (by omega)]; rfl
      rw [e, R00.claimAt_of_kind V cs b x (I02.roundKind_switch _ _ hs)]
      obtain ⟨f2, hD2, hfc⟩ := hD
      exact ⟨f2, hD2, (R00.switchClaim_iff_start hst b V s' _ f2).mp hfc⟩
  · exact (R00.claimAt_of_kind V cs b x (I02.roundKind_fold _ _ hs hj1 hj)).mpr hD

/-- `claim_of_Dcl` at any round index equal to `foldIdx s j` -/
theorem claim_of_Dcl' (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (b : CodeFam F) (hU0 : (levelCode b sh.level0).U) (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F) {s j r : ℕ}
    (hs : s < sh.S) (hj : j ≤ (sh.levelAt s).μ) (hr : r = foldIdx (ell p q) sh s j)
    (hD : Dcl V cs b x s j) : R00.claimAt V cs b x r := by
  rw [hr]; exact claim_of_Dcl hst hdec b hU0 V cs x hs hj hD

/-- a false `D_{s,μ_s}` is a false stage-end claim (premise `M01.maskCoeffEq`) -/
theorem not_stageEnd (hmc : G06R2.M01.maskCoeffEq (F := F)) {V : R00.TView F p q sh}
    {cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q} {b : CodeFam F} {x : Fin p → F} {s : ℕ}
    (f2 : Fin sh.K2 → F) (hD2 : R00.D2 V b = some f2) (hnot : ¬ Dcl V cs b x s (sh.levelAt s).μ) :
    ¬ StageEnd b (sh.levelAt s) (R00.FEnd V (R00.stageIn V cs b x s) (sh.levelAt s) s)
      (R00.kEnd V (R00.stageIn V cs b x s) (sh.levelAt s) s)
      (∑ i, f2 i * R00.σ2End V (R00.stageIn V cs b x s) s i) (R00.runEnd V (R00.stageIn V cs b x s) s) :=
  fun hse => hnot ⟨f2, hD2, (R00.foldClaim_end_iff hmc b V s _ f2).mpr hse⟩

omit [Fintype F] in
/-- `DClaim` with ℕ-indexed data at two equal widths -/
theorem DClaim_width (b : CodeFam F) (l : LevelShape) (j : ℕ) {r r' : ℕ} (h : r = r')
    (O k : ℕ → ℕ → F) (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) :
    DClaim b l j r (fun y (c : Fin (2 ^ r)) => O y.val c.val) (fun c i => k c.val i.val) M θs c' run ↔
      DClaim b l j r' (fun y (c : Fin (2 ^ r')) => O y.val c.val) (fun c i => k c.val i.val) M θs c'
        run := by
  subst h; exact Iff.rfl

end Stage

/-! ## 3. The fixed (challenge-free) view of a round step, fresh challenges, chain unfolding -/

section Fix
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- the challenge-free view of the step into round `n+2`: the prefix challenges `ρ_{≤ n+1}` and
ALL proof cells, including the round-`n+2` string (sent before the fresh challenge) -/
def fixView {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2))
    (ρ : Seq (Rand F p q sh) (n + 1)) : R00.TView F p q sh :=
  { R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ with cell := S02.pfCell pf }

theorem trunc_sw (V : R00.TView F p q sh) (k r : ℕ) (h1 : 0 < r) (h2 : r ≤ k) :
    (V.trunc k).sw r = V.sw r := by
  funext t n; simp [R00.TView.trunc, h1, h2]

variable {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2))
  (ρ : Seq (Rand F p q sh) (n + 1))

/-- the full view of `(pf, ρ.snoc c)` agrees with the fixed view through round `n+1` -/
theorem agree_full (c : Rand F p q sh (n + 2)) :
    Agree (n + 1) (R00.viewOf pf (ρ.snoc c)) (fixView pf ρ) := by
  have hV := R00.viewOf_take_snoc pf ρ c
  refine ⟨fun r _ _ => rfl, fun r h1 h2 => ?_, ?_, fun r h1 h2 => ?_⟩
  · show _ = (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ).fch r
    rw [hV, S02.trunc_fch _ _ _ h1 h2]
  · show _ = (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ).tau
    rw [hV, S02.trunc_tau _ _ (Nat.succ_pos n)]
  · show _ = (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ).sw r
    rw [hV, trunc_sw _ _ _ h1 h2]

/-- ... and has the SAME cells in every round (cells never depend on challenges) -/
theorem cell_full (c : Rand F p q sh (n + 2)) :
    (R00.viewOf pf (ρ.snoc c)).cell = (fixView pf ρ).cell := rfl

/-- the prefix view (the view of the previous claim) agrees with the fixed view through `n+1` -/
theorem agree_prev : Agree (n + 1) (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ) (fixView pf ρ) := by
  refine ⟨fun r h1 h2 => ?_, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl⟩
  funext i
  show (if h : 0 < r ∧ r ≤ n + 1 then R00.cellD ((pf.take (n + 1) (Nat.le_succ _)) ⟨r - 1, by omega⟩) i
    else 0) = S02.pfCell pf r i
  rw [dite_eq_left ⟨h1, h2⟩]
  simp only [S02.pfCell, dite_eq_left (show 0 < r ∧ r ≤ n + 2 by omega)]
  rfl

theorem fch_full (c : Rand F p q sh (n + 2)) :
    (R00.viewOf pf (ρ.snoc c)).fch (n + 2) = (ChalView.asField (roundKind (ell p q) sh (n + 2)) c).getD 0 :=
  S02.fch_fresh pf ρ c

theorem sw_full (c : Rand F p q sh (n + 2)) {t : ℕ} {d : ℕ+} {e : QueryTuple t d × (Fin t → F)}
    (h : ChalView.asSwitch (roundKind (ell p q) sh (n + 2)) c = some ⟨t, d, e⟩) :
    (R00.viewOf pf (ρ.snoc c)).sw (n + 2) t d = e :=
  R00.sw_viewOf pf (ρ.snoc c) (n + 1) (Nat.lt_succ_self _) t d e (by rw [S02.snoc_last]; exact h)

variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (verifier : QueryFn F p q sh) (x : Fin p → F)

/-- a false previous chain value is a false previous claim -/
theorem prev_not (hne : n + 1 ≠ roundsOf p q sh)
    (hf : R00.chain cs b verifier (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false) :
    ¬ R00.claimAt (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ) cs b x (n + 1) := by
  intro h
  rw [← R00.chain_of_ne cs b verifier hne] at h
  rw [h] at hf
  exact Bool.noConfusion hf

/-- a true next chain value (non-terminal round) is a true next claim on the full view -/
theorem next_claim (hne : n + 2 ≠ roundsOf p q sh) (c : Rand F p q sh (n + 2))
    (h : R00.chain cs b verifier (n + 2) x pf (ρ.snoc c) = true) :
    R00.claimAt (R00.viewOf pf (ρ.snoc c)) cs b x (n + 2) :=
  (R00.chain_of_ne cs b verifier hne x pf _).mp h

end Fix

/-! ### challenge types of the back-end rounds (`Equiv.refl` along the frozen kinds) -/

section ChalEquiv
variable {F : Type}

theorem field_equiv {K : RoundKind}
    (hK : (∃ c, K = .commitW2 c) ∨ K = .gadget ∨ (∃ s j, K = .fold s j) ∨ (∃ c, K = .blinders c)) :
    ∃ e : K.Chal F ≃ F, ∀ c, ChalView.asField K c = some (e c) := by
  rcases hK with ⟨c, rfl⟩ | rfl | ⟨s, j, rfl⟩ | ⟨c, rfl⟩ <;> exact ⟨Equiv.refl _, fun _ => rfl⟩

theorem switch_equiv {K : RoundKind} {s c t : ℕ} {d : ℕ+} (hK : K = .switch s c t d) :
    ∃ e : K.Chal F ≃ QueryTuple t d × (Fin t → F), ∀ c, ChalView.asSwitch K c = some ⟨t, d, e c⟩ := by
  subst hK; exact ⟨Equiv.refl _, fun _ => rfl⟩

theorem term_equiv {K : RoundKind} {a t t2 : ℕ} {d d2 : ℕ+} (hK : K = .terminal a t d t2 d2) :
    ∃ e : K.Chal F ≃ QueryTuple t d × QueryTuple t2 d2,
      ∀ c, M02.qOfChal t d K c = (e c).1 ∧ M02.s2OfChal t2 d2 K c = (e c).2 := by
  subst hK
  exact ⟨Equiv.refl _, fun c => ⟨M02.fitQ_self _ _ _, M02.fitQ_self _ _ _⟩⟩

end ChalEquiv

/-! ### the decision round: the chain's last value without casts -/

section Last
variable {α : ℕ → Type}

/-- reindex a sequence along an equality of lengths (entries unchanged, definitionally) -/
def reidx {a a' : ℕ} (h : a = a') (s : Seq α a) : Seq α a' := fun j => s ⟨j.val, h ▸ j.isLt⟩

theorem cast_seq {a a' : ℕ} (h : a = a') (s : Seq α a) : cast (congrArg (Seq α) h) s = reidx h s := by
  subst h; rfl

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

theorem viewOf_reidx {a a' : ℕ} (h : a = a') (pf : Seq (ProofString (fun _ => F) (len p q sh)) a)
    (ρ : Seq (Rand F p q sh) a) : R00.viewOf (reidx h pf) (reidx h ρ) = R00.viewOf pf ρ := by
  subst h; rfl

/-- the terminal challenge of `reidx (ρ.snoc c)` is `c`, with its frozen kind -/
theorem chalAt_reidx_last {n : ℕ} (hn : n + 2 = roundsOf p q sh) (ρ : Seq (Rand F p q sh) (n + 1))
    (c : Rand F p q sh (n + 2)) :
    M02.chalAt (reidx hn (ρ.snoc c)) (termIdx (ell p q) sh - 1) =
      some ⟨roundKind (ell p q) sh (n + 2), c⟩ := by
  have hi : termIdx (ell p q) sh - 1 = n + 1 := by
    show roundsOf p q sh - 1 = n + 1; omega
  have key : ∀ i (hi : i = n + 1) (h' : i < n + 2),
      (⟨roundKind (ell p q) sh (i + 1), (ρ.snoc c) ⟨i, h'⟩⟩ : Σ K : RoundKind, K.Chal F) =
        ⟨roundKind (ell p q) sh (n + 2), c⟩ := by
    intro i hi h'
    subst hi
    rw [S02.snoc_last]
  unfold M02.chalAt
  rw [dite_eq_left (by rw [hi]; omega)]
  exact congrArg some (key _ hi _)

variable (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh)

/-- **the decision round of the R00 chain, for a verifier with the P01 decision core (HYP-RP)**:
the chain's last value is the SPEC §7.2 terminal check on the full view, with the spot-check
tuples read from the fresh terminal challenge -/
theorem chain_term (hRP : G06R2.P01.hypRP verifier (P01.decisionCore b cs)) {n : ℕ}
    (hn : n + 2 = roundsOf p q sh) (x : Fin p → F) (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2))
    (ρ : Seq (Rand F p q sh) (n + 1)) (c : Rand F p q sh (n + 2)) :
    R00.chain cs b verifier (n + 2) x pf (ρ.snoc c) =
      decide (P01.termOK b cs x (R00.viewOf pf (ρ.snoc c))
        (M02.qOfChal sh.last.t sh.last.n (roundKind (ell p q) sh (n + 2)) c)
        (M02.s2OfChal sh.aux.t2 sh.aux.n2 (roundKind (ell p q) sh (n + 2)) c)) := by
  unfold R00.chain
  rw [dite_eq_left hn, cast_seq hn, cast_seq hn, hRP]
  unfold P01.decisionCore P01.termQ M02.s2Of
  rw [viewOf_reidx, chalAt_reidx_last hn ρ c]

end Last

/-! ## 4. Chain-level steps for Review rounds `ℓ+3 … k` (λ, η, folds, switches, γ, terminal) -/

/-- an event contained (through a bijection of the coin space) in a bounded event is bounded -/
theorem prob_le_via {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (E : Ω ≃ Ω') (ev : Ω → Bool)
    (G : Ω' → Bool) (h : ∀ ω, ev ω = true → G (E ω) = true) {κ : ℚ} (hG : prob G ≤ κ) :
    prob ev ≤ κ :=
  (S02.prob_mono h).trans ((S02.prob_comp_equiv E G).le.trans hG)

section Steps
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (verifier : QueryFn F p q sh)

omit [Field F] [Fintype F] [DecidableEq F] [CharP F 2] in
theorem blind_lt_rounds : blindIdx (ell p q) sh < roundsOf p q sh := by
  have h1 := I02.blindIdx_eq (ell p q) sh
  have h2 := I02.length_schedule_eq (ell p q) sh
  simp only [roundsOf]; omega

omit [Field F] [Fintype F] [DecidableEq F] [CharP F 2] in
theorem front_lt_rounds {r : ℕ} (h : r ≤ ell p q + 4) : r < roundsOf p q sh := by
  have h2 := I02.length_schedule_eq (ell p q) sh
  simp only [roundsOf]; omega

omit [Field F] [Fintype F] [DecidableEq F] [CharP F 2] in
theorem fold_lt_blind {s j : ℕ} (hs : s < sh.S) (h1 : 1 ≤ j) (h2 : j ≤ (sh.levelAt s).μ) :
    foldIdx (ell p q) sh s j < blindIdx (ell p q) sh :=
  ((I02.order_all (ell p q) sh).1 s j hs h1 h2).2

/-- **λ round** (`ℓ+3`): a false front claim `Q'(α) ≠ R` survives the fresh `λ` with probability
`≤ 2/|F|` (R08.1), for every decoded `W1`, `W2` (the round-`ℓ+3` string, fixed before `λ`). -/
theorem step_lam (κ : Ledger F p) (hκ : ∀ x, 2 / (Fintype.card F : ℚ) ≤ κ (ell p q + 1 + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ (ell p q + 1) := by
  intro _ x pf ρ hfalse
  have hne1 : ell p q + 1 + 1 ≠ roundsOf p q sh := (front_lt_rounds (by omega)).ne
  have hne2 : ell p q + 1 + 2 ≠ roundsOf p q sh := (front_lt_rounds (by omega)).ne
  have hprev : ¬ S02.frontClaim (fixView pf ρ) cs b x (ell p q) := fun h =>
    prev_not pf ρ cs b verifier x hne1 hfalse
      ((S02.claimAt_front _ cs b x (ell p q) le_rfl).mpr ((frontClaim_iff (agree_prev pf ρ) cs b x _ le_rfl).mpr h))
  have hk : roundKind (ell p q) sh (ell p q + 1 + 2) = .commitW2 sh.n2 := I02.roundKind_commitW2 _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inl ⟨_, hk⟩)
  have hκ0 : 0 ≤ κ (ell p q + 1 + 2) x := le_trans (by positivity) (hκ x)
  have hincl : ∀ c, R00.chain cs b verifier (ell p q + 1 + 2) x pf (ρ.snoc c) = true →
      ∃ V1 f2, R00.D1 (fixView pf ρ) b = some V1 ∧ R00.D2 (fixView pf ρ) b = some f2 ∧
        PhiLam cs { R00.pub (fixView pf ρ) x with lam := E c } (wpart sh.level0 q V1)
          (frontMaskOf sh.level0 q (ell p q) V1) (auxOf sh f2) = 0 := by
    intro c hc
    have hA := agree_full pf ρ c
    obtain ⟨V1, f2, h1, h2, h3⟩ :=
      (R00.claimAt_of_kind _ cs b x hk).mp (next_claim pf ρ cs b verifier x hne2 c hc)
    have h2' : R00.D2 (fixView pf ρ) b = some f2 := by
      rw [← h2]; simp only [R00.D2, R00.W2w, cell_full pf ρ c]
    refine ⟨V1, f2, (D1_eq hA (by omega) b) ▸ h1, h2', ?_⟩
    refine Eq.trans (PhiLam_congr (pub := { R00.pub (fixView pf ρ) x with lam := E c })
      (pub' := R00.pub (R00.viewOf pf (ρ.snoc c)) x) cs rfl hA.tau.symm (eps_eq hA (by omega)).symm
      (alpha_eq hA le_rfl).symm ?_ (frontR_eq hA le_rfl).symm _ _ _) h3
    show E c = (R00.viewOf pf (ρ.snoc c)).fch (ell p q + 1 + 2)
    rw [fch_full pf ρ c, hE c]; rfl
  cases hD1 : R00.D1 (fixView pf ρ) b with
  | none =>
    refine S02.prob_le_of_false (fun c => ?_) hκ0
    cases hC : R00.chain cs b verifier (ell p q + 1 + 2) x pf (ρ.snoc c)
    · rfl
    · obtain ⟨V1, f2, h1, _⟩ := hincl c hC; rw [hD1] at h1; cases h1
  | some V1 =>
    cases hD2 : R00.D2 (fixView pf ρ) b with
    | none =>
      refine S02.prob_le_of_false (fun c => ?_) hκ0
      cases hC : R00.chain cs b verifier (ell p q + 1 + 2) x pf (ρ.snoc c)
      · rfl
      · obtain ⟨V1, f2, _, h2, _⟩ := hincl c hC; rw [hD2] at h2; cases h2
    | some f2 =>
      refine prob_le_via E _ (fun L => decide (PhiLam cs { R00.pub (fixView pf ρ) x with lam := L }
        (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1) (auxOf sh f2) = 0))
        (fun c hc => ?_) ((Zook.Char2.Capstone.R08.lam_holds cs (R00.pub (fixView pf ρ) x) _ _ _
          (fun heq => hprev ⟨V1, hD1, (R00.frontSumAfter_full (R00.Qp (fixView pf ρ) cs x V1)
            (R00.alpha (fixView pf ρ))).trans heq⟩)).trans (hκ x))
      obtain ⟨V1', f2', h1, h2, h3⟩ := hincl c hc
      rw [hD1] at h1; rw [hD2] at h2
      cases h1; cases h2
      exact decide_eq_true h3

/-- **η round** (`ℓ+4`): a false λ claim (`Φ'(λ) ≠ 0`) survives the fresh `η` with probability
`≤ 2/|F|` (R08.2; uses `Level0Adm`), for every adaptive `(T, U)` of the round-`ℓ+4` string. -/
theorem step_eta (hadm : Level0Adm (N1 p q) sh.level0) (κ : Ledger F p)
    (hκ : ∀ x, 2 / (Fintype.card F : ℚ) ≤ κ (ell p q + 2 + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ (ell p q + 2) := by
  intro _ x pf ρ hfalse
  have hne1 : ell p q + 2 + 1 ≠ roundsOf p q sh := (front_lt_rounds (by omega)).ne
  have hne2 : ell p q + 2 + 2 ≠ roundsOf p q sh := (front_lt_rounds (by omega)).ne
  have hprev : ¬ ∃ V1 f2, R00.D1 (fixView pf ρ) b = some V1 ∧ R00.D2 (fixView pf ρ) b = some f2 ∧
      PhiLam cs (R00.pub (fixView pf ρ) x) (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1)
        (auxOf sh f2) = 0 := fun h =>
    prev_not pf ρ cs b verifier x hne1 hfalse
      ((R00.claimAt_of_kind _ cs b x (I02.roundKind_commitW2 _ _)).mpr
        ((lamClaim_iff (agree_prev pf ρ) cs b x le_rfl).mpr h))
  have hk : roundKind (ell p q) sh (ell p q + 2 + 2) = .gadget := I02.roundKind_gadget _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inl hk))
  have hκ0 : 0 ≤ κ (ell p q + 2 + 2) x := le_trans (by positivity) (hκ x)
  have hpub : ∀ c, R00.pub (R00.viewOf pf (ρ.snoc c)) x = { R00.pub (fixView pf ρ) x with η := E c } := by
    intro c
    have hA := agree_full pf ρ c
    have hη : (R00.viewOf pf (ρ.snoc c)).fch (ell p q + 4) = E c := by
      show (R00.viewOf pf (ρ.snoc c)).fch (ell p q + 2 + 2) = E c
      rw [fch_full pf ρ c, hE c]; rfl
    unfold R00.pub
    rw [hη, frontR_eq hA (by omega), hA.tau, eps_eq hA (by omega), alpha_eq hA (by omega),
      hA.fch (ell p q + 3) (by omega) (by omega), cell_full pf ρ c]
  have hincl : ∀ c, R00.chain cs b verifier (ell p q + 2 + 2) x pf (ρ.snoc c) = true →
      ∃ V1 f2, R00.D1 (fixView pf ρ) b = some V1 ∧ R00.D2 (fixView pf ρ) b = some f2 ∧
        (∑ c', ∑ i, V1 c' i * sigma1 cs { R00.pub (fixView pf ρ) x with η := E c } sh.level0 c' i) +
          (∑ i, f2 i * sigma2Init { R00.pub (fixView pf ρ) x with η := E c } sh i) =
            muBatch cs { R00.pub (fixView pf ρ) x with η := E c } := by
    intro c hc
    have hA := agree_full pf ρ c
    obtain ⟨V1, f2, h1, h2, h3⟩ :=
      (R00.claimAt_of_kind _ cs b x hk).mp (next_claim pf ρ cs b verifier x hne2 c hc)
    rw [hpub c] at h3
    exact ⟨V1, f2, (D1_eq hA (by omega) b) ▸ h1, (D2_eq hA (by omega) b) ▸ h2, h3⟩
  cases hD1 : R00.D1 (fixView pf ρ) b with
  | none =>
    refine S02.prob_le_of_false (fun c => ?_) hκ0
    cases hC : R00.chain cs b verifier (ell p q + 2 + 2) x pf (ρ.snoc c)
    · rfl
    · obtain ⟨V1, f2, h1, _⟩ := hincl c hC; rw [hD1] at h1; cases h1
  | some V1 =>
    cases hD2 : R00.D2 (fixView pf ρ) b with
    | none =>
      refine S02.prob_le_of_false (fun c => ?_) hκ0
      cases hC : R00.chain cs b verifier (ell p q + 2 + 2) x pf (ρ.snoc c)
      · rfl
      · obtain ⟨V1, f2, _, h2, _⟩ := hincl c hC; rw [hD2] at h2; cases h2
    | some f2 =>
      refine prob_le_via E _ (fun Y => decide (
          (∑ c', ∑ i, V1 c' i * sigma1 cs { R00.pub (fixView pf ρ) x with η := Y } sh.level0 c' i) +
            (∑ i, f2 i * sigma2Init { R00.pub (fixView pf ρ) x with η := Y } sh i) =
              muBatch cs { R00.pub (fixView pf ρ) x with η := Y }))
        (fun c hc => ?_) ((Zook.Char2.Capstone.R08.eta_holds cs sh hadm (R00.pub (fixView pf ρ) x) V1 f2
          (fun h0 => hprev ⟨V1, f2, hD1, hD2, h0⟩)).trans (hκ x))
      obtain ⟨V1', f2', h1, h2, h3⟩ := hincl c hc
      rw [hD1] at h1; rw [hD2] at h2
      cases h1; cases h2
      exact decide_eq_true h3

open Classical in
/-- **fold round** `(s, j'+1)`: a false `D_{s,j'}` (in whatever form the previous round states it:
η claim, switch claim or fold claim) survives the fresh `θ` with probability `≤ max(e,2)/|F|`
(C06 Theorem F^sm; premises U and CA of level `s`). -/
theorem step_fold (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (hU0 : (levelCode b sh.level0).U) {s j' e : ℕ} (hs : s < sh.S) (hj : j' + 1 ≤ (sh.levelAt s).μ)
    (hU : (levelCode b (sh.levelAt s)).U)
    (hCA : (levelCode b (sh.levelAt s)).CA (2 ^ ((sh.levelAt s).μ - (j' + 1))) e)
    (n : ℕ) (hn : n + 2 = foldIdx (ell p q) sh s (j' + 1)) (κ : Ledger F p)
    (hκ : ∀ x, ((max e 2 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hfb := fold_lt_blind (p := p) (q := q) hs (by omega) hj
  have hbr := blind_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh s j' := by unfold foldIdx at hn ⊢; omega
  have h4 := stageBase_ge (ell p q) sh s
  have hsb : stageBase (ell p q) sh s ≤ n + 1 := by rw [hn1]; unfold foldIdx; omega
  have hprev : ¬ Dcl (fixView pf ρ) cs b x s j' := fun hD =>
    prev_not pf ρ cs b verifier x (by omega) hfalse
      (claim_of_Dcl' hst hdec b hU0 _ cs x hs (by omega) hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x hs.le hn1.ge).mpr hD))
  have hk : roundKind (ell p q) sh (n + 2) = .fold s (j' + 1) := by
    rw [hn]; exact I02.roundKind_fold _ _ hs (by omega) hj
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inr (Or.inl ⟨s, j' + 1, hk⟩)))
  have hκ0 : 0 ≤ κ (n + 2) x := le_trans (by positivity) (hκ x)
  have hincl : ∀ c, R00.chain cs b verifier (n + 2) x pf (ρ.snoc c) = true →
      ∃ f2, R00.D2 (fixView pf ρ) b = some f2 ∧
        DClaim b (sh.levelAt s) (j' + 1) ((sh.levelAt s).μ - (j' + 1))
          (fun y => foldCols (E c) (fun c' : Fin (2 ^ ((sh.levelAt s).μ - (j' + 1) + 1)) =>
            R00.wordAt (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s j' y.val c'.val))
          (foldCols (E c) (fun (c' : Fin (2 ^ ((sh.levelAt s).μ - (j' + 1) + 1))) (i : Fin (sh.levelAt s).K) =>
            R00.kerAt (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s j' c'.val i.val))
          (stageMaskOf sh f2 s (sh.levelAt s).μ) (R00.thetaList (fixView pf ρ) s j' ++ [E c])
          (∑ i, f2 i * (R00.stageIn (fixView pf ρ) cs b x s).σ2 i)
          (foldStep (R00.runAt (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s j')
            (R00.foldMsg (fixView pf ρ) s (j' + 1)) (E c)) := by
    intro c hc
    have hA := agree_full pf ρ c
    obtain ⟨f2, h2, hfc⟩ :=
      (R00.claimAt_of_kind _ cs b x hk).mp (next_claim pf ρ cs b verifier x (by omega) c hc)
    rw [stageIn_eq_of hA cs b x hs.le hsb,
      R00.foldClaim_succ b _ (sh.levelAt s) s j' _ f2 rfl] at hfc
    have hθ : R00.theta (R00.viewOf pf (ρ.snoc c)) s (j' + 1) = E c := by
      show (R00.viewOf pf (ρ.snoc c)).fch (foldIdx (ell p q) sh s (j' + 1)) = E c
      rw [← hn, fch_full pf ρ c, hE c]; rfl
    have hm : foldIdx (ell p q) sh s j' ≤ n + 1 := hn1.ge
    have hmsg : R00.foldMsg (R00.viewOf pf (ρ.snoc c)) s (j' + 1) = R00.foldMsg (fixView pf ρ) s (j' + 1) := by
      simp only [R00.foldMsg, cell_full pf ρ c]
    rw [hθ, hmsg, wordAt_eq hA _ s j' hm, kerAt_eq hA _ s j' hm, thetaList_eq hA s j' hm,
      runAt_eq hA _ s j' hm] at hfc
    exact ⟨f2, (D2_eq hA (by omega) b) ▸ h2, hfc⟩
  cases hD2 : R00.D2 (fixView pf ρ) b with
  | none =>
    refine S02.prob_le_of_false (fun c => ?_) hκ0
    cases hC : R00.chain cs b verifier (n + 2) x pf (ρ.snoc c)
    · rfl
    · obtain ⟨f2, h2, _⟩ := hincl c hC; rw [hD2] at h2; cases h2
  | some f2 =>
    have hnot : ¬ DClaim b (sh.levelAt s) j' ((sh.levelAt s).μ - (j' + 1) + 1)
        (fun y (c : Fin (2 ^ ((sh.levelAt s).μ - (j' + 1) + 1))) =>
          R00.wordAt (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s j' y.val c.val)
        (fun c i => R00.kerAt (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s j' c.val i.val)
        (stageMaskOf sh f2 s (sh.levelAt s).μ) (R00.thetaList (fixView pf ρ) s j')
        (∑ i, f2 i * (R00.stageIn (fixView pf ρ) cs b x s).σ2 i)
        (R00.runAt (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s j') := by
      intro hD
      apply hprev
      refine ⟨f2, hD2, ?_⟩
      unfold R00.foldClaim
      exact (DClaim_width b _ j' (by omega) _ _ _ _ _ _).mpr hD
    refine prob_le_via E _ _ (fun c hc => ?_)
      ((Zook.Char2.Capstone.C06.prob_fold_le b (sh.levelAt s) j' ((sh.levelAt s).μ - (j' + 1)) e
        (by omega) hU hCA _ _ _ _ _ _ (R00.foldMsg (fixView pf ρ) s (j' + 1))
        (by simp [R00.thetaList]) hnot).trans (hκ x))
    obtain ⟨f2', h2, h3⟩ := hincl c hc
    rw [hD2] at h2; cases h2
    exact decide_eq_true h3

open Classical in
/-- **switch round** `s → s+1`: a false stage-end claim `D_{s,μ_s}` survives the fresh `(Q_s, ζ_s)`
with probability `≤ (A/n)^t(1−1/|F|) + 1/|F|` (C06 Theorem SW; premises `StepAdm`, U of level
`s+1`). -/
theorem step_switch (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (hmc : G06R2.M01.maskCoeffEq (F := F)) (hU0 : (levelCode b sh.level0).U) {s : ℕ}
    (hs : s + 1 < sh.S) (hstep : StepAdm (sh.levelAt s) (sh.levelAt (s + 1)))
    (hU' : (levelCode b (sh.levelAt (s + 1))).U) (n : ℕ) (hn : n + 2 = switchIdx (ell p q) sh s)
    (κ : Ledger F p)
    (hκ : ∀ x, ((agreeA (sh.levelAt s).n (sh.levelAt s).rad : ℚ) / ((sh.levelAt s).n : ℕ)) ^
      (sh.levelAt s).t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hsb := R00.switchIdx_lt_blindIdx (ell p q) sh s hs
  have hbr := blind_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh s (sh.levelAt s).μ := by rw [switchIdx_eq] at hn; omega
  have h4 := stageBase_ge (ell p q) sh s
  have hsb' : stageBase (ell p q) sh s ≤ n + 1 := by rw [hn1]; unfold foldIdx; omega
  have hprev : ¬ Dcl (fixView pf ρ) cs b x s (sh.levelAt s).μ := fun hD =>
    prev_not pf ρ cs b verifier x (by omega) hfalse
      (claim_of_Dcl' hst hdec b hU0 _ cs x (by omega) le_rfl hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x (by omega) hn1.ge).mpr hD))
  have hk : roundKind (ell p q) sh (n + 2) = .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m)
      (sh.levelAt s).t (sh.levelAt s).n := by
    rw [hn]; exact I02.roundKind_switch _ _ hs
  obtain ⟨E, hE⟩ := switch_equiv (F := F) hk
  have hκ0 : 0 ≤ κ (n + 2) x := le_trans (Zook.Char2.Capstone.C06.switchBound_nonneg (F := F) _ _ _) (hκ x)
  have hm : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ n + 1 := hn1.ge
  have hincl : ∀ c, R00.chain cs b verifier (n + 2) x pf (ρ.snoc c) = true →
      ∃ f2, R00.D2 (fixView pf ρ) b = some f2 ∧
        SwitchAfter b (sh.levelAt s) (sh.levelAt (s + 1))
          (fun y c' => (fixView pf ρ).cell (switchIdx (ell p q) sh s) (y.val * (sh.levelAt (s + 1)).m + c'.val))
          (R00.kEnd (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) (sh.levelAt s) s)
          (∑ i, f2 i * R00.σ2End (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s i)
          (R00.runEnd (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) s)
          (R00.FEnd (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x s) (sh.levelAt s) s)
          (E c).1 (E c).2 := by
    intro c hc
    have hA := agree_full pf ρ c
    obtain ⟨f2, h2, hsc⟩ :=
      (R00.claimAt_of_kind _ cs b x hk).mp (next_claim pf ρ cs b verifier x (by omega) c hc)
    rw [stageIn_eq_of hA cs b x (by omega) hsb'] at hsc
    have hsw : (R00.viewOf pf (ρ.snoc c)).sw (switchIdx (ell p q) sh s) (sh.levelAt s).t (sh.levelAt s).n =
        E c := by
      rw [← hn]; exact sw_full pf ρ c (hE c)
    unfold R00.switchClaim at hsc
    rw [hsw, kEnd_eq hA _ _ s hm, σ2End_eq hA _ s hm, runEnd_eq hA _ s hm, FEnd_eq hA _ _ s hm,
      cell_full pf ρ c] at hsc
    exact ⟨f2, (D2_eq hA (by omega) b) ▸ h2, hsc⟩
  cases hD2 : R00.D2 (fixView pf ρ) b with
  | none =>
    refine S02.prob_le_of_false (fun c => ?_) hκ0
    cases hC : R00.chain cs b verifier (n + 2) x pf (ρ.snoc c)
    · rfl
    · obtain ⟨f2, h2, _⟩ := hincl c hC; rw [hD2] at h2; cases h2
  | some f2 =>
    refine prob_le_via E _ _ (fun c hc => ?_)
      ((Zook.Char2.Capstone.C06.switch_holds b (sh.levelAt s) (sh.levelAt (s + 1)) hstep hU'
        (fun y c' => (fixView pf ρ).cell (switchIdx (ell p q) sh s) (y.val * (sh.levelAt (s + 1)).m + c'.val))
        _ _ _ _ (not_stageEnd hmc f2 hD2 hprev)).trans (hκ x))
    obtain ⟨f2', h2, h3⟩ := hincl c hc
    rw [hD2] at h2; cases h2
    exact decide_eq_true h3

open Classical in
/-- **γ round** (`k−1`): a false stage-end claim of the last stage (hence, by U of `W2`, a false
`GammaPre`) survives the fresh `γ` with probability `≤ max(e_a, e_2, 1)/|F|` (C06 Lemma N6′;
premises U and CA(1) of the last level code and of `W2`). -/
theorem step_gamma (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (hmc : G06R2.M01.maskCoeffEq (F := F)) (hU0 : (levelCode b sh.level0).U) (hne : sh.levels ≠ [])
    {ea eb : ℕ} (hUa : (levelCode b sh.last).U) (hU2 : (auxCode b sh).U)
    (hCAa : (levelCode b sh.last).CA 1 ea) (hCA2 : (auxCode b sh).CA 1 eb)
    (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) (κ : Ledger F p)
    (hκ : ∀ x, ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hS : 0 < sh.S := by unfold Shape.S; exact List.length_pos_iff.2 hne
  have hb := blindIdx_eq_last (ell p q) sh hne
  have hbr := blind_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := by omega
  have h4 := stageBase_ge (ell p q) sh (sh.S - 1)
  have hsb' : stageBase (ell p q) sh (sh.S - 1) ≤ n + 1 := by rw [hn1]; unfold foldIdx; omega
  have hprev : ¬ Dcl (fixView pf ρ) cs b x (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := fun hD =>
    prev_not pf ρ cs b verifier x (by omega) hfalse
      (claim_of_Dcl' hst hdec b hU0 _ cs x (by omega) le_rfl hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x (by omega) hn1.ge).mpr hD))
  have hpre : ¬ GammaPre b sh.last sh.aux.n2 sh.K2 sh.aux.rad2
      (R00.FEnd (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1))
      (R00.W2w (fixView pf ρ))
      (R00.kEnd (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x (sh.S - 1)) sh.last (sh.S - 1))
      (R00.σ2End (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x (sh.S - 1)) (sh.S - 1))
      (R00.runEnd (fixView pf ρ) (R00.stageIn (fixView pf ρ) cs b x (sh.S - 1)) (sh.S - 1)) := by
    intro hg
    obtain ⟨f2, hD2, hse⟩ := R00.stageEnd_of_gammaPre hdec b hU2 _ _ _ _ _ _ hg
    have hns := not_stageEnd hmc f2 hD2 hprev
    rw [R00.levelAt_last] at hns
    exact hns hse
  have hk : roundKind (ell p q) sh (n + 2) = .blinders (sh.last.n + sh.n2 + 1) := by
    rw [hn]; exact I02.roundKind_blind _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inr (Or.inr ⟨_, hk⟩)))
  have hκ0 : 0 ≤ κ (n + 2) x := le_trans (by positivity) (hκ x)
  have hm : foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ ≤ n + 1 := hn1.ge
  refine prob_le_via E _ _ (fun c hc => ?_)
    ((Zook.Char2.Capstone.C06.prob_gamma_le b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 ea eb hUa hU2 hCAa hCA2
      (fun y => (fixView pf ρ).cell (blindIdx (ell p q) sh) y.val) _
      (fun y => (fixView pf ρ).cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) _ _ _
      ((fixView pf ρ).cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) _ hpre).trans (hκ x))
  have hA := agree_full pf ρ c
  have hcl := (R00.claimAt_of_kind _ cs b x hk).mp (next_claim pf ρ cs b verifier x (by omega) c hc)
  change R00.gammaClaim _ b sh.last (R00.stageIn _ cs b x (sh.S - 1)) at hcl
  rw [stageIn_eq_of hA cs b x (by omega) hsb'] at hcl
  have hγ : (R00.viewOf pf (ρ.snoc c)).fch (blindIdx (ell p q) sh) = E c := by
    rw [← hn, fch_full pf ρ c, hE c]; rfl
  unfold R00.gammaClaim at hcl
  rw [hγ, FEnd_eq hA _ _ _ hm, W2w_eq hA (by omega), kEnd_eq hA _ _ _ hm, σ2End_eq hA _ _ hm,
    runEnd_eq hA _ _ hm, cell_full pf ρ c] at hcl
  exact decide_eq_true hcl

open Classical in
/-- **terminal round** (`k`): for a verifier whose Query bit is the P01 decision core (HYP-RP), a
false `C_γ` survives the fresh spot-check tuples `(Q_{S−1}, S2)` (with replacement) with
probability `≤ max((A/n)^t, (A2/n2)^t2)` (C06 TERM; no code premise). -/
theorem step_term (hRP : G06R2.P01.hypRP verifier (P01.decisionCore b cs)) (hne : sh.levels ≠ [])
    (n : ℕ) (hn : n + 2 = roundsOf p q sh) (κ : Ledger F p)
    (hκ : ∀ x, max (((agreeA sh.last.n sh.last.rad : ℚ) / (sh.last.n : ℕ)) ^ sh.last.t)
      (((agreeA sh.aux.n2 sh.aux.rad2 : ℚ) / (sh.aux.n2 : ℕ)) ^ sh.aux.t2) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hb := blindIdx_eq_last (ell p q) sh hne
  have hb1 := I02.blindIdx_eq (ell p q) sh
  have hL := I02.length_schedule_eq (ell p q) sh
  have hn1 : n + 1 = blindIdx (ell p q) sh := by simp only [roundsOf] at hn; omega
  have hm : foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ ≤ n + 1 := by omega
  have h4 := stageBase_ge (ell p q) sh (sh.S - 1)
  have hsb' : stageBase (ell p q) sh (sh.S - 1) ≤ n + 1 := by unfold foldIdx at hm; omega
  have hprev : ¬ R00.gammaClaim (fixView pf ρ) b sh.last (R00.stageIn (fixView pf ρ) cs b x (sh.S - 1)) :=
    fun h => prev_not pf ρ cs b verifier x (by omega) hfalse
      ((R00.claimAt_of_kind _ cs b x (show roundKind (ell p q) sh (n + 1) = .blinders (sh.last.n + sh.n2 + 1) by
        rw [hn1]; exact I02.roundKind_blind _ _)).mpr
        ((gammaClaim_iff (agree_prev pf ρ) cs b x hne hn1.ge).mpr h))
  have hk : roundKind (ell p q) sh (n + 2) =
      .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2 := by
    rw [hn]; exact I02.roundKind_term _ _
  obtain ⟨E, hE⟩ := term_equiv (F := F) hk
  have hκ0 : 0 ≤ κ (n + 2) x := le_trans (Zook.Char2.Capstone.C06.termBound_nonneg _ _ _ _ _ _) (hκ x)
  refine prob_le_via E _ _ (fun c hc => ?_)
    ((Zook.Char2.Capstone.C06.term_holds b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 sh.aux.t2
      (fun y => (fixView pf ρ).cell (blindIdx (ell p q) sh) y.val) _
      (fun y => (fixView pf ρ).cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) _ _ _
      ((fixView pf ρ).cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) _ _
      (fun i => (fixView pf ρ).cell (termIdx (ell p q) sh) i.val)
      (fun i => (fixView pf ρ).cell (termIdx (ell p q) sh) (sh.NS + i.val)) hprev).trans (hκ x))
  have hA := agree_full pf ρ c
  rw [chain_term b cs verifier hRP hn x pf ρ c, (hE c).1, (hE c).2] at hc
  have hT := of_decide_eq_true hc
  unfold P01.termOK at hT
  rw [stageIn_eq_of hA cs b x (by omega) hsb', FEnd_eq hA _ _ _ hm, W2w_eq hA (by omega),
    kEnd_eq hA _ _ _ hm, σ2End_eq hA _ _ hm, runEnd_eq hA _ _ hm,
    hA.fch _ (by omega) hn1.ge, cell_full pf ρ c] at hT
  exact decide_eq_true hT

end Steps

/-! ## 5. Assembly: the frozen I06 target at the claim-chain and ledger slots -/

section Assembly
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **every round step `n ≥ ℓ+1`** (Review rounds `ℓ+3 … k`: λ, η, every fold, every switch, γ,
terminal), at an admissible shape (`P.adm`: `levels ≠ []`, `Level0Adm`, `StepAdm`), for every
ledger dominating the proved (case-split) column; the round kind is read off I02's partition
(S04 `round_cases`) and each kind is closed by its step lemma. -/
theorem roundSteps_back (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (verifier : QueryFn F p q P.shape)
    (hRP : G06R2.P01.hypRP verifier (P01.decisionCore b cs)) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps b P.shape ca ca2) (κ : Ledger F p)
    (hdom : ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    ∀ n, ell p q + 1 ≤ n → G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro n hn
  by_cases hlt : n + 1 < roundsOf p q P.shape
  swap
  · intro h; exact absurd h hlt
  have hU0 : (levelCode b P.shape.level0).U := (hC.1 _ (Zook.Char2.Capstone.F04.level0_mem P)).2.1
  have hne := Zook.Char2.Capstone.F04.levels_ne_nil P
  have hst := Zook.Char2.Capstone.M01.stageStart_holds (F := F)
  have hdec := Zook.Char2.Capstone.C02.decSpecOfU (F := F)
  have hmc := Zook.Char2.Capstone.M01.maskCoeffEq_holds (F := F)
  have hrow : ∀ x, kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F)
      (roundKind (ell p q) P.shape (n + 2)) ≤ κ (n + 2) x := fun x => hdom x (n + 2) (by omega) (by omega)
  rcases Zook.Char2.Capstone.S04.round_cases P (r := n + 2) (by omega) (by omega) with
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨j, -, hj, h, -⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨s, j, hs, hj1, hj2, h, hk⟩ |
      ⟨s, hs, h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩
  · omega
  · omega
  · omega
  · obtain rfl : n = ell p q + 1 := by omega
    exact step_lam cs b verifier κ fun x => by have := hrow x; rw [hk] at this; exact this
  · obtain rfl : n = ell p q + 2 := by omega
    exact step_eta cs b verifier (Zook.Char2.Capstone.F04.level0Adm P) κ fun x => by
      have := hrow x; rw [hk] at this; exact this
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨-, hU, -, hCA⟩ := hC.1 _ (Zook.Char2.Capstone.F04.levelAt_mem P hs)
    exact step_fold cs b verifier hst hdec hU0 hs hj2 hU (hCA j' (by omega)) n h κ fun x => by
      have := hrow x; rw [hk] at this; exact this
  · have hs' : s < P.shape.levels.length := by unfold Shape.S at hs; omega
    have hstep : StepAdm (P.shape.levelAt s) (P.shape.levelAt (s + 1)) := by
      rw [Zook.Char2.Capstone.S03.levelAt_eq_get P.shape s hs',
        Zook.Char2.Capstone.S03.levelAt_eq_get P.shape (s + 1) hs]
      exact Zook.Char2.Capstone.F04.stepAdm P ⟨s, hs'⟩ hs
    exact step_switch cs b verifier hst hdec hmc hU0 hs hstep
      (hC.1 _ (Zook.Char2.Capstone.F04.levelAt_mem P hs)).2.1 n h κ fun x => by
        have := hrow x; rw [hk] at this; exact this
  · exact step_gamma cs b verifier hst hdec hmc hU0 hne (hC.1 _ (Zook.Char2.Capstone.F04.last_mem P)).2.1
      hC.2.2.2.1 hC.2.1 hC.2.2.2.2.2 n h κ fun x => by have := hrow x; rw [hk] at this; exact this
  · exact step_term cs b verifier hRP hne n h κ fun x => by have := hrow x; rw [hk] at this; exact this

/-- **I06 for every ledger dominating the proved column** (repaired form (b)): at an admissible
shape `P.shape`, for every constraint system, code family, decoder, CA counts, and every verifier
whose Query bit is the P01 decision core (HYP-RP; the P01 slot `P01.verifier b cs` is one), the
FROZEN `I06.Target` holds at the claim-chain slot `C := R00.chain cs b verifier`. -/
theorem target_of_dom (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (verifier : QueryFn F p q P.shape) (hRP : G06R2.P01.hypRP verifier (P01.decisionCore b cs))
    (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ)
    (hdom : ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    G06R2.I06.Target cs b decCol (R00.chain cs b verifier) κ ca ca2 := by
  intro hC hDC
  have hU0 : (levelCode b P.shape.level0).U := (hC.1 _ (Zook.Char2.Capstone.F04.level0_mem P)).2.1
  refine ⟨S02.round1 cs b decCol hDC hU0 verifier κ fun x => ?_, fun n => ?_⟩
  · have := hdom x 1 le_rfl (R00.one_lt_roundsOf p q P.shape).le
    rw [roundKind_one] at this
    exact this
  · rcases Nat.lt_or_ge n (ell p q + 1) with hn | hn
    · refine S02.roundSteps cs b verifier κ (fun x => ?_) (fun x j hj1 hj2 => ?_) n (by omega)
      · have := hdom x 2 (by omega) (S02.lt_roundsOf p q P.shape 2 (by omega)).le
        rw [I02.roundKind_two] at this
        exact this
      · have := hdom x (j + 2) (by omega) (S02.lt_roundsOf p q P.shape _ (by omega)).le
        rw [show roundKind (ell p q) P.shape (j + 2) = .front j by
          rw [show j + 2 = 2 + j by omega]; exact I02.roundKind_front _ _ hj1 hj2] at this
        exact this
    · exact roundSteps_back P cs b verifier hRP ca ca2 hC κ hdom n hn

/-- the declared ledger dominates the proved column at an admissible shape (S03 `V02.dom`) -/
theorem dom_declared (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    ∀ (x : Fin p → F) r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤
        declaredLedger ca ca2 q P.shape r x :=
  fun _ _ _ _ => Zook.Char2.Capstone.S03.caseSplit_le_profile P ca ca2 _

/-- **I06 at the slots' producers** (repaired form (a)): `C := R00.chain cs b (P01.verifier b cs)`
(R00 claim chain over the P01 verifier) and `κ := declaredLedger ca ca2 q P.shape` (V02.decl /
V02a), at every admissible shape. The frozen premises `CodeHyps` and `C07.DC` are the ONLY
premises. -/
theorem target (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs))
      (declaredLedger ca ca2 q P.shape) ca ca2 :=
  target_of_dom P cs b decCol _ (P01.hypRP_holds b cs) _ ca ca2 (dom_declared P ca ca2)

/-- the same at the integrated producer `V02a.declaredLedger` (definitionally the frozen one) -/
theorem target_v02a (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs))
      (V02a.declaredLedger ca ca2 q P.shape) ca ca2 :=
  target P cs b decCol ca ca2

/-- the same for every ledger satisfying the frozen declaration `V02.decl` -/
theorem target_of_decl (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (κ : Ledger F p) (hdecl : V02.decl P ca ca2 κ) :
    G06R2.I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs)) κ ca ca2 := by
  have h : κ = declaredLedger ca ca2 q P.shape := hdecl
  subst h
  exact target P cs b decCol ca ca2

/-- the same at the PROVED (case-split) column itself -/
theorem target_caseSplit (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs))
      (fun r _ => kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
      ca ca2 :=
  target_of_dom P cs b decCol _ (P01.hypRP_holds b cs) _ ca ca2 fun _ _ _ _ => le_rfl

/-- the parameter bundle of an admissible shape (code `b`; the terminal accounting and budget
fields are irrelevant to I06) -/
def admParams (sh : Shape) (hA : Adm p q sh) (b : CodeFam F) : Params F p q where
  shape := sh
  adm := hA
  code := b
  terminal := { reading := .ua, bound := sh.NS }
  terminalOK := by unfold TerminalOK terminalCells; exact le_rfl
  knowledgeBudget := 0

/-- **I06 in the frozen binder shape (free `cs`, `sh`, `b`, `decCol`, `ca`, `ca2`) with the
admissibility premise `Adm p q sh`** (repaired form (c)), at the slot producers. -/
theorem target_adm (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (hA : Adm p q sh) (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs)) (declaredLedger ca ca2 q sh) ca ca2 :=
  target (admParams sh hA b) cs b decCol ca ca2

/-- `target_adm` for every dominating ledger and every HYP-RP verifier -/
theorem target_adm_of_dom (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) {sh : Shape}
    (hA : Adm p q sh) (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (verifier : QueryFn F p q sh) (hRP : G06R2.P01.hypRP verifier (P01.decisionCore b cs))
    (κ : Ledger F p) (ca : CACounts) (ca2 : ℕ)
    (hdom : ∀ x r, 1 ≤ r → r ≤ roundsOf p q sh →
      kappaCaseSplit ca ca2 sh (ell p q) (Fintype.card F) (roundKind (ell p q) sh r) ≤ κ r x) :
    G06R2.I06.Target cs b decCol (R00.chain cs b verifier) κ ca ca2 :=
  target_of_dom (admParams sh hA b) cs b decCol verifier hRP κ ca ca2 hdom

/-- the H00/S06 instance: code `P.code`, constraint system `idx.denote` -/
theorem target_model (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target idx.denote P.code decCol (R00.chain idx.denote P.code (P01.verifier P.code idx.denote))
      (declaredLedger ca ca2 q P.shape) ca ca2 :=
  target P idx.denote P.code decCol ca ca2

/-- every proved (case-split) row is nonnegative -/
theorem caseSplit_nonneg (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ : ℕ) (k : RoundKind) :
    0 ≤ kappaCaseSplit ca ca2 sh ℓ (Fintype.card F) k := by
  cases k with
  | switch s c t n => exact Zook.Char2.Capstone.C06.switchBound_nonneg (F := F) _ _ _
  | terminal c t n t2 n2 => exact Zook.Char2.Capstone.C06.termBound_nonneg _ _ _ _ _ _
  | barrier => exact le_rfl
  | _ => simp only [kappaCaseSplit]; positivity

/-- **I01 lift of every I06 step** (the conditional RBR form consumed by I07/S06): at the slot
producers, on the contract coin space `T × Rand (n+2) × E` (ANY prior coins through ANY prefix map
`P₁`, the fresh challenge, independent extractor coins `E`),
`Pr[chainBad (n+1) | C (n+1) = false] ≤ κ (n+2) x`; zero conditioning mass included
(S02 `condProb_chainBad_le` on I01 `condProb_triple_le_of_fiber`). -/
theorem condProb_step (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps b P.shape ca ca2)
    (hDC : C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    {T E : Type} [Fintype T] [Fintype E] (n : ℕ) (hn : n + 1 < roundsOf p q P.shape) (x : Fin p → F)
    (P₁ : T → Seq (ProofString (fun _ => F) (len p q P.shape)) (n + 2) × Seq (Rand F p q P.shape) (n + 1)) :
    condProb (Ω := T × Rand F p q P.shape (n + 2) × E)
      (fun ω => chainBad (R00.chain cs b (P01.verifier b cs)) (n + 1) x (P₁ ω.1).1 ((P₁ ω.1).2.snoc ω.2.1))
      (fun ω => !R00.chain cs b (P01.verifier b cs) (n + 1) x ((P₁ ω.1).1.take (n + 1) (Nat.le_succ _))
        (P₁ ω.1).2) ≤ declaredLedger ca ca2 q P.shape (n + 2) x :=
  S02.condProb_chainBad_le _ _ n hn ((target P cs b decCol ca ca2 hC hDC).2 n) x
    ((caseSplit_nonneg ca ca2 P.shape (ell p q) _).trans (dom_declared P ca ca2 x (n + 2) (by omega) hn))
    P₁

/-- the declared ledger is nonnegative on every actual round (I07's premise form) -/
theorem declared_nonneg (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    ∀ (x : Fin p → F) n, n < roundsOf p q P.shape → 0 ≤ declaredLedger ca ca2 q P.shape (n + 1) x :=
  fun x n hn => (caseSplit_nonneg ca ca2 P.shape (ell p q) _).trans
    (dom_declared P ca ca2 x (n + 1) (by omega) hn)

/-- **the four premises of the generic transfer I07** (`knowledgeSoundWith_of_claimChain`), for the
assembled IOP `mkIOP prover (P01.verifier b cs)` with relation `cs.Sat`, first-message decoder
`DB b decCol`, claim chain `R00.chain` and the declared ledger: last claim = decision (R00),
nonnegative ledger, round 1 and every round step (I06). For any prover slot. -/
theorem i07_premises (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps b P.shape ca ca2)
    (hDC : C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    (∀ x pf ρ, R00.chain cs b (P01.verifier b cs) (mkIOP prover (P01.verifier b cs)).rounds x pf ρ =
        (mkIOP prover (P01.verifier b cs)).decision x pf ρ) ∧
    (∀ (x : Fin p → F) n, n < (mkIOP prover (P01.verifier b cs)).rounds →
      0 ≤ declaredLedger ca ca2 q P.shape (n + 1) x) ∧
    (∀ x (pf : Seq (ProofString (fun _ => F) (len p q P.shape)) 1) (ρ : Seq (Rand F p q P.shape) 0),
      ¬ cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos 0⟩)) →
        prob (fun r : Rand F p q P.shape 1 => R00.chain cs b (P01.verifier b cs) 1 x pf (ρ.snoc r)) ≤
          declaredLedger ca ca2 q P.shape 1 x) ∧
    (∀ (x : Fin p → F) n, n + 1 < (mkIOP prover (P01.verifier b cs)).rounds →
      ∀ (pf : Seq (ProofString (fun _ => F) (len p q P.shape)) (n + 2)) (ρ : Seq (Rand F p q P.shape) (n + 1)),
        R00.chain cs b (P01.verifier b cs) (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
          prob (fun r : Rand F p q P.shape (n + 2) => R00.chain cs b (P01.verifier b cs) (n + 2) x pf (ρ.snoc r)) ≤
            declaredLedger ca ca2 q P.shape (n + 2) x) := by
  have h := target P cs b decCol ca ca2 hC hDC
  exact ⟨R00.chain_last cs b prover _, declared_nonneg P ca ca2, h.1,
    fun x n hn pf ρ hf => h.2 n hn x pf ρ hf⟩

end Assembly

/-! ## 6. The ledger slot is load-bearing: the zero ledger fails at the λ round (chain level) -/

section ZeroLedger
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- a fixed challenge of every kind: `τ = 0`, `ε = 0`, `α_j = 1`, every other field challenge `0` -/
def ceChal (F : Type) [Field F] : (K : RoundKind) → K.Chal F
  | .commitW1 _ _ => fun _ => (0 : F)
  | .maskSum => (0 : F)
  | .front _ => (1 : F)
  | .commitW2 _ => (0 : F)
  | .gadget => (0 : F)
  | .fold _ _ => (0 : F)
  | .switch _ _ _ n => (fun _ => ⟨0, n.pos⟩, fun _ => (0 : F))
  | .blinders _ => (0 : F)
  | .terminal _ _ n _ n2 => (fun _ => ⟨0, n.pos⟩, fun _ => ⟨0, n2.pos⟩)
  | .barrier => PUnit.unit

omit [Fintype F] [DecidableEq F] in
theorem ce_maskSum {K : RoundKind} (h : K = .maskSum) :
    (ChalView.asField K (ceChal F K)).getD 0 = 0 := by subst h; rfl

omit [Fintype F] [DecidableEq F] in
theorem ce_front {K : RoundKind} {j : ℕ} (h : K = .front j) :
    (ChalView.asField K (ceChal F K)).getD 0 = 1 := by subst h; rfl

/-- the counterexample proof strings: every cell `0` except the round-2 cell `µ̃ = 1` -/
def cePf (j : ℕ) : Seq (ProofString (fun _ => F) (len p q sh)) j :=
  fun k _ => if k.val = 1 then 1 else 0

/-- the counterexample challenges (`ceChal` of each round's frozen kind) -/
def ceRho (F : Type) [Field F] (p q : ℕ) (sh : Shape) (j : ℕ) : Seq (Rand F p q sh) j :=
  fun k => ceChal F (roundKind (ell p q) sh (k.val + 1))

theorem cell_ce {j : ℕ} (ρ : Seq (Rand F p q sh) j) {r : ℕ} (hr : r ≠ 2) (i : ℕ) :
    (R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) j) ρ).cell r i = 0 := by
  show (if h : 0 < r ∧ r ≤ j then R00.cellD (cePf (F := F) (p := p) (q := q) (sh := sh) j
    ⟨r - 1, by omega⟩) i else 0) = 0
  split_ifs with h
  · unfold R00.cellD
    split_ifs with h'
    · show (if r - 1 = 1 then (1 : F) else 0) = 0
      rw [ite_eq_right (by omega)]
    · rfl
  · rfl

theorem cell_ce_two {j : ℕ} (ρ : Seq (Rand F p q sh) j) (hj : 2 ≤ j) :
    (R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) j) ρ).cell 2 0 = 1 := by
  have hl : 0 < len p q sh 2 := by simp [len, I02.roundKind_two, RoundKind.cells]
  show (if h : 0 < 2 ∧ 2 ≤ j then R00.cellD (cePf (F := F) (p := p) (q := q) (sh := sh) j
    ⟨2 - 1, by omega⟩) 0 else 0) = 1
  rw [dite_eq_left ⟨by omega, hj⟩]
  unfold R00.cellD
  rw [dite_eq_left hl]
  rfl

omit [Fintype F] [DecidableEq F] in
theorem frontRun_ones {ℓ : ℕ} :
    ∀ k, frontRun (1 : F) (fun _ : Fin ℓ => ((0 : F), (0 : F), (0 : F))) (fun _ => 1) k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [frontRun]
    split_ifs
    · rw [frontRun_ones k]; simp [frontStep]
    · exact frontRun_ones k

/-- the analysis decoding of the zero word is the zero message (U) -/
theorem decSpec_zero (b : CodeFam F) (n : ℕ+) (K rad : ℕ) (hU : (codeAt b n K rad).U) (m : ℕ) :
    decSpec b n K m rad (fun _ _ => 0) = some (fun _ _ => 0) := by
  refine (Zook.Char2.Capstone.C02.decSpecOfU b n K rad hU m _).1 _ ?_
  unfold Close disagreeRows encInter enc
  simp

omit [Fintype F] [DecidableEq F] in
theorem msgCell_zero (l0 : LevelShape) (i : ℕ) : msgCell l0 (fun _ _ => (0 : F)) i = 0 := by
  unfold msgCell; split_ifs <;> rfl

omit [Fintype F] [DecidableEq F] in
theorem frontMask_zero (ℓ : ℕ) (X : Fin ℓ → F) : frontMask ℓ (fun _ => (0 : F)) X = 0 := by
  simp [frontMask, coin]

omit [Fintype F] [DecidableEq F] in
theorem PhiLam_zero (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))
    (hl : pub.lam = 0) (hε : pub.ε = 0) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F) : PhiLam cs pub w M aux = 0 := by
  unfold PhiLam; rw [hl, hε]; ring

theorem prob_pos_of {Ω : Type} [Fintype Ω] {E : Ω → Bool} (ω : Ω) (h : E ω = true) : 0 < prob E := by
  unfold prob
  have h1 : 0 < (Finset.univ.filter fun ω => E ω = true).card := Finset.card_pos.mpr ⟨ω, by simp [h]⟩
  have h2 : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨ω⟩
  positivity

/-- **the zero ledger fails the λ step of the R00 chain**, for EVERY shape, constraint system,
code family and verifier with U at level 0 and at `W2` (the transcript: all cells `0` except
`µ̃ = 1`, `ε = 0`, `α ≡ 1`: the front claim `Q'(α) = 0 ≠ 1 = R` is false, and the λ claim holds at
`λ = 0`, so `Pr_λ[C_{ℓ+3}] ≥ 1/|F| > 0`). -/
theorem not_roundStep_lam_zero (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (hU0 : (levelCode b sh.level0).U) (hU2 : (auxCode b sh).U)
    (x : Fin p → F) :
    ¬ G06R2.I06.RoundStep (R00.chain cs b verifier) (fun _ _ => 0) (ell p q + 1) := by
  intro hstep
  have hlt : ell p q + 1 + 1 < roundsOf p q sh := front_lt_rounds (by omega)
  have hlt2 : ell p q + 1 + 2 < roundsOf p q sh := front_lt_rounds (by omega)
  -- the zero words decode to zero
  have hD1 : ∀ (j : ℕ) (ρ' : Seq (Rand F p q sh) j),
      R00.D1 (R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) j) ρ') b = some (fun _ _ => 0) := by
    intro j ρ'
    have hw : R00.W1w (R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) j) ρ') = fun _ _ => 0 := by
      funext y c; exact cell_ce ρ' (by omega) _
    rw [R00.D1, hw]
    exact decSpec_zero b _ _ _ (Zook.Char2.Capstone.I04.codeAt_U_of_levelCode hU0) _
  let pf : Seq (ProofString (fun _ => F) (len p q sh)) (ell p q + 1 + 2) := cePf _
  let ρ : Seq (Rand F p q sh) (ell p q + 1 + 1) := ceRho F p q sh _
  let W := R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) (ell p q + 1 + 1)) ρ
  -- the prefix view: `ε = 0`, `α ≡ 1`, `µ̃ = 1`, zero front messages
  have hεW : R00.eps W = 0 := by
    show W.fch (1 + 1) = 0
    rw [R00.fch_viewOf _ ρ 1 (by omega)]
    exact ce_maskSum (I02.roundKind_two _ _)
  have hαW : R00.alpha W = fun _ => 1 := by
    funext i
    show W.fch (i.val + 2 + 1) = 1
    rw [R00.fch_viewOf _ ρ (i.val + 2) (by have := i.isLt; omega)]
    exact ce_front (j := i.val + 1) (by
      rw [show i.val + 2 + 1 = 2 + (i.val + 1) by omega]
      exact I02.roundKind_front _ _ (by omega) (by have := i.isLt; omega))
  have hmW : R00.fmsg W = fun _ => ((0 : F), (0 : F), (0 : F)) := by
    funext i
    simp only [R00.fmsg, W, cell_ce ρ (show i.val + 3 ≠ 2 by omega)]
  have hμW : R00.muT W = 1 := cell_ce_two ρ (by omega)
  have hfalse : R00.chain cs b verifier (ell p q + 1 + 1) x (pf.take (ell p q + 1 + 1) (Nat.le_succ _)) ρ =
      false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [R00.chain_of_ne cs b verifier hlt.ne] at h
    obtain ⟨V1, hD, heq⟩ := (S02.claimAt_front W cs b x (ell p q) le_rfl).mp h
    rw [hD1] at hD
    cases hD
    rw [R00.frontSumAfter_full, hμW, hmW, hαW, frontRun_ones] at heq
    have hM : frontMaskOf sh.level0 q (ell p q) (fun _ _ => (0 : F)) = fun _ => 0 := by
      funext i; exact msgCell_zero _ _
    simp only [R00.Qp, Qfront, hεW, hM, frontMask_zero, zero_mul, zero_add] at heq
    exact zero_ne_one heq
  -- the λ claim holds at `λ = 0`
  have hk : roundKind (ell p q) sh (ell p q + 1 + 2) = .commitW2 sh.n2 := I02.roundKind_commitW2 _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inl ⟨_, hk⟩)
  have hev : R00.chain cs b verifier (ell p q + 1 + 2) x pf (ρ.snoc (E.symm 0)) = true := by
    rw [R00.chain_of_ne cs b verifier hlt2.ne]
    have hA := agree_full pf ρ (E.symm 0)
    have hA' := agree_prev pf ρ
    refine (R00.claimAt_of_kind _ cs b x hk).mpr ⟨fun _ _ => 0, fun _ => 0, hD1 _ _, ?_, ?_⟩
    · have hw : R00.W2w (R00.viewOf pf (ρ.snoc (E.symm 0))) = fun _ => 0 := by
        funext y; exact cell_ce _ (by omega) _
      rw [R00.D2, hw, decSpec_zero b _ _ _ ((Zook.Char2.Capstone.C06.codeAt_U_iff b sh).mpr hU2) 1]
      rfl
    · refine PhiLam_zero cs _ ?_ ?_ _ _ _
      · show (R00.viewOf pf (ρ.snoc (E.symm 0))).fch (ell p q + 1 + 2) = 0
        rw [fch_full pf ρ (E.symm 0), hE (E.symm 0), Equiv.apply_symm_apply]; rfl
      · show R00.eps (R00.viewOf pf (ρ.snoc (E.symm 0))) = 0
        rw [eps_eq hA (by omega), ← eps_eq hA' (by omega)]
        exact hεW
  have hle := hstep hlt x pf ρ hfalse
  have hpos := prob_pos_of (E := fun r : Rand F p q sh (ell p q + 1 + 2) =>
    R00.chain cs b verifier (ell p q + 1 + 2) x pf (ρ.snoc r)) (E.symm 0) hev
  exact absurd hle (not_le.mpr hpos)

/-- **the frozen I06 target is FALSE at the zero ledger** whenever its premises `CodeHyps` and
`C07.DC` hold (any admissible shape, any constraint system, any verifier): `κ` is the V02.decl
SLOT, not a free universal. -/
theorem not_target_zero [CharP F 2] (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps b P.shape ca ca2)
    (hDC : C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ¬ G06R2.I06.Target cs b decCol (R00.chain cs b verifier) (fun _ _ => 0) ca ca2 :=
  fun h => not_roundStep_lam_zero cs b verifier (hC.1 _ (Zook.Char2.Capstone.F04.level0_mem P)).2.1
    hC.2.2.2.1 0 ((h hC hDC).2 (ell p q + 1))

end ZeroLedger

/-! ## 7. Admissibility: at the DECLARED ledger the free-shape statement is false

The frozen `I06.Target` quantifies the shape freely (no `Adm`). At the declared (profile) ledger
the switch row `(1 − δ_s)^{t_s} + 1/|F|` is NEGATIVE when `rad_s > n_s`; the code hypotheses do not
exclude this (a dimension-0 level code satisfies INJ/U/PAD/CA at every radius). Then the round-step
bound `Pr ≤ κ < 0` fails as soon as the claim before the switch can be false. Concrete instance:
`F = ZMod 2`, `p = q = 0` (`ℓ = 0`), two dimension-0 levels with `n = 1` and `rad_0 = 2`, and a
`W2` code of length 5 / dimension 4 (`rad2 = 0`, identity rows); rounds
`τ, ε, λ, η, switch, γ, terminal`; the η claim is false on a `W2` word that is not a codeword. -/

section NonAdmissible
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- every code record of dimension `0` with no pads satisfies INJ, U (any radius) and PAD -/
theorem codeK0 (L : LevelCode F) (hK : L.K = 0) (hκ : L.padLen = 0) : L.Inj ∧ L.U ∧ L.PAD := by
  refine ⟨fun u v _ => funext fun i => absurd i.isLt (by omega), fun w v v' hne => ?_, ?_⟩
  · exact absurd (funext fun c => funext fun i => absurd i.isLt (by omega)) hne
  · intro r rows _ hr f
    exact ⟨fun _ => 0, funext fun i => absurd i.isLt (by omega)⟩

/-- the trivial CA count `|F|` -/
theorem CA_card (L : LevelCode F) (w : ℕ) : L.CA w (Fintype.card F) := by
  intro u0 u1 _
  exact Finset.card_le_univ _

/-- identity generator rows `gen x i = [x = i]` -/
def bId (F : Type) [Field F] : CodeFam F := fun _ _ x i => if x.val = i.val then 1 else 0

/-- the identity code of length `n ≥ K` with no pads and radius `0`: INJ, U, PAD -/
theorem codeId (L : LevelCode F) (hgen : ∀ x i, L.gen x i = if x.val = i.val then 1 else 0)
    (hKn : L.K < L.n) (hrad : L.rad = 0) (hκ : L.padLen = 0) : L.Inj ∧ L.U ∧ L.PAD := by
  have henc : ∀ (c : Fin L.K → F) (i : Fin L.K), L.enc c ⟨i.val, by omega⟩ = c i := by
    intro c i
    unfold LevelCode.enc
    rw [Finset.sum_eq_single i]
    · rw [hgen]; simp
    · intro j _ hj
      have : i.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      rw [hgen]; simp [this]
    · simp
  refine ⟨fun u v h => funext fun i => by rw [← henc u i, ← henc v i, h], fun w v v' hne => ?_, ?_⟩
  · obtain ⟨c, i, hci⟩ : ∃ c i, v c i ≠ v' c i := by
      by_contra hall
      exact hne (funext fun c => funext fun i => by_contra fun h => hall ⟨c, i, h⟩)
    rw [hrad, Nat.mul_zero]
    refine Finset.card_pos.mpr ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, ?_⟩⟩
    show L.enc (v c) ⟨i.val, _⟩ ≠ L.enc (v' c) ⟨i.val, _⟩
    rw [henc, henc]; exact hci
  · intro r rows _ hr f
    exact ⟨fun _ => 0, funext fun i => absurd i.isLt (by omega)⟩

/-- the non-admissible shape -/
def shBad : Shape where
  levels := [⟨0, 0, 0, 0, 1, 2, 1⟩, ⟨0, 0, 0, 0, 1, 0, 1⟩]
  aux := ⟨0, 5, 0, 1⟩

theorem ell_zero : ell 0 0 = 0 := by simp [ell]

/-- `shBad` violates `LevelAdm` at its switch source level (`rad_0 = 2 ≥ 1 = n_0`), hence `Adm` -/
theorem not_levelAdm_shBad : ¬ LevelAdm shBad.level0 := by decide

theorem not_adm_shBad (p q : ℕ) : ¬ Adm p q shBad :=
  fun h => not_levelAdm_shBad (h.2.2.1 shBad.level0 (by simp [shBad, Shape.level0]))

/-- CA counts `|F|` everywhere -/
def caAll (F : Type) [Fintype F] : CACounts := fun _ _ => Fintype.card F

theorem codeHyps_shBad : CodeHyps (bId F) shBad (caAll F) (Fintype.card F) := by
  have hl : ∀ l ∈ shBad.levels, (levelCode (bId F) l).Inj ∧ (levelCode (bId F) l).U ∧
      (levelCode (bId F) l).PAD ∧ ∀ j, j < l.μ →
        (levelCode (bId F) l).CA (2 ^ (l.μ - (j + 1))) (caAll F l (2 ^ (l.μ - (j + 1)))) := by
    intro l hl
    simp only [shBad, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;>
      exact ⟨(codeK0 _ rfl rfl).1, (codeK0 _ rfl rfl).2.1, (codeK0 _ rfl rfl).2.2,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have haux := codeId (auxCode (bId F) shBad) (fun _ _ => rfl)
    (show shBad.K2 < (shBad.aux.n2 : ℕ) by decide) rfl rfl
  exact ⟨hl, CA_card _ _, haux.1, haux.2.1, haux.2.2, CA_card _ _⟩

/-- the level-0 column decoder (dimension `0`: the empty message) -/
def decColBad (F : Type) [Field F] : ColDecoder F shBad.level0.n shBad.level0.K := fun _ => some 0

theorem dc_shBad : C07.DC (bId F) shBad.level0.n shBad.level0.K shBad.level0.rad (decColBad F) := by
  intro v z _
  have h0 : shBad.level0.K = 0 := by decide
  exact congrArg some (funext fun i => by have := i.isLt; omega)

/-- the declared switch row of `shBad` (round 5) is negative: `(1 − 2)^1 + 1/|F|` -/
theorem declared_switch_neg (x : Fin 0 → F) :
    declaredLedger (caAll F) (Fintype.card F) 0 shBad 5 x < 0 := by
  have hk : roundKind (ell 0 0) shBad 5 = .switch 0 1 1 1 := by rw [ell_zero]; rfl
  have h2 : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h1 : (1 : ℚ) / (Fintype.card F : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  have hδ : (shBad.levelAt 0).δ = 2 := by
    simp [Shape.levelAt, shBad, LevelShape.δ]
  have ht : (shBad.levelAt 0).t = 1 := rfl
  show kappaProfile (caAll F) (Fintype.card F) shBad (ell 0 0) (Fintype.card F)
    (roundKind (ell 0 0) shBad 5) < 0
  rw [hk]
  show (1 - (shBad.levelAt 0).δ) ^ (shBad.levelAt 0).t + 1 / (Fintype.card F : ℚ) < 0
  rw [hδ, ht]
  linarith

end NonAdmissible

section NonAdmissibleGF2

/-- **the free-shape statement is FALSE at the declared ledger** (Lean counterexample): over
`ZMod 2`, at the non-admissible shape `shBad` (the switch source level has `rad = 2 > 1 = n`), with
the frozen premises `CodeHyps` and `C07.DC` both TRUE, for EVERY constraint system and EVERY
verifier, the frozen `I06.Target` fails at the slot producers `C := R00.chain`,
`κ := declaredLedger`: the switch-round step (`n = 3`) would need `Pr ≤ −1/2`. -/
theorem not_target_declared_nonadm (cs : Zook.Char2.Capstone.Generic.ConstraintSystem (ZMod 2) 0 0)
    (verifier : QueryFn (ZMod 2) 0 0 shBad) :
    ¬ G06R2.I06.Target cs (bId (ZMod 2)) (decColBad (ZMod 2)) (R00.chain cs (bId (ZMod 2)) verifier)
      (declaredLedger (caAll (ZMod 2)) (Fintype.card (ZMod 2)) 0 shBad) (caAll (ZMod 2))
      (Fintype.card (ZMod 2)) := by
  intro h
  have hstep := (h codeHyps_shBad dc_shBad).2 3
  have hrounds : roundsOf 0 0 shBad = 7 := by simp only [roundsOf]; rw [ell_zero]; rfl
  have hlen3 : len 0 0 shBad 3 = 5 := by simp only [len]; rw [ell_zero]; rfl
  let pf : Seq (ProofString (fun _ => ZMod 2) (len 0 0 shBad)) (3 + 2) :=
    fun k i => if k.val = 2 ∧ i.val = 4 then 1 else 0
  let ρ : Seq (Rand (ZMod 2) 0 0 shBad) (3 + 1) := ceRho (ZMod 2) 0 0 shBad _
  let W := R00.viewOf (pf.take (3 + 1) (Nat.le_succ _)) ρ
  -- the `W2` word (round 3) is not a codeword of the radius-0 identity code: `D2 = none`
  have hcell : W.cell 3 4 = 1 := by
    show (if h : 0 < 3 ∧ 3 ≤ 3 + 1 then R00.cellD ((pf.take (3 + 1) (Nat.le_succ _)) ⟨3 - 1, by omega⟩) 4
      else 0) = 1
    rw [dite_eq_left ⟨by omega, by omega⟩]
    unfold R00.cellD
    rw [dite_eq_left (show 4 < len 0 0 shBad (3 - 1 + 1) by rw [show 3 - 1 + 1 = 3 from rfl, hlen3]; omega)]
    rfl
  have hD2 : R00.D2 W (bId (ZMod 2)) = none := by
    unfold R00.D2 decSpec
    rw [dite_eq_right]
    · rfl
    rintro ⟨v, hv, -⟩
    unfold Close disagreeRows at hv
    have hrow : (⟨4, by decide⟩ : Fin shBad.aux.n2) ∉ Finset.univ.filter fun y : Fin shBad.aux.n2 =>
        ∃ c, encInter (bId (ZMod 2)) shBad.aux.n2 shBad.K2 1 v y c ≠ R00.W2w W y := by
      intro hm
      have h0 := Finset.card_pos.mpr ⟨_, hm⟩
      simp only [shBad] at hv h0
      omega
    apply hrow
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩
    have henc : encInter (bId (ZMod 2)) shBad.aux.n2 shBad.K2 1 v ⟨4, by decide⟩ 0 = 0 := by
      show (∑ i : Fin 4, v 0 i * (if (4 : ℕ) = i.val then (1 : ZMod 2) else 0)) = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (by have := i.isLt; omega), mul_zero]
    have hW : R00.W2w W ⟨4, by decide⟩ = 1 := by
      show W.cell (ell 0 0 + 3) 4 = 1
      rw [show ell 0 0 + 3 = 3 by rw [ell_zero]]
      exact hcell
    rw [henc, hW]
    decide
  have hfalse : R00.chain cs (bId (ZMod 2)) verifier (3 + 1) 0 (pf.take (3 + 1) (Nat.le_succ _)) ρ = false := by
    rw [Bool.eq_false_iff]
    intro hc
    rw [R00.chain_of_ne cs _ verifier (by rw [hrounds]; omega)] at hc
    have hk : roundKind (ell 0 0) shBad (3 + 1) = .gadget := by rw [ell_zero]; rfl
    obtain ⟨V1, f2, _, h2, _⟩ := (R00.claimAt_of_kind W cs _ 0 hk).mp hc
    rw [hD2] at h2
    cases h2
  have hle := hstep (by rw [hrounds]; omega) 0 pf ρ hfalse
  have hneg := declared_switch_neg (F := ZMod 2) 0
  have hnn : 0 ≤ prob (fun r : Rand (ZMod 2) 0 0 shBad (3 + 2) =>
      R00.chain cs (bId (ZMod 2)) verifier (3 + 2) 0 pf (ρ.snoc r)) := by
    unfold prob; positivity
  have : declaredLedger (caAll (ZMod 2)) (Fintype.card (ZMod 2)) 0 shBad (3 + 2) 0 < 0 := hneg
  linarith

end NonAdmissibleGF2

end Zook.Char2.Capstone.I06
