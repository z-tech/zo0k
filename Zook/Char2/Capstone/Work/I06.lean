import Zook.Char2.Capstone.Work.TranscriptPrefix
import Zook.Char2.Capstone.Work.FoldProtocol
import Zook.Char2.Capstone.Work.S04
import Zook.Char2.Capstone.Work.P01

/-!
# I06 — every Review bad transition of the R00 claim chain is dominated by a component event

Task I06 ("Dominate Review bad transitions by component events"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` rev 6 (namespace `G06R2`):

```
def I06.Target (cs) {sh} (b) (decCol) (C : ClaimFamily F p q sh) (κ : Ledger F p) (ca ca2) :=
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
* `target_of_dom`: every ledger dominating the proved (case-split) column on rounds `1 … k`, and
  every verifier whose Query bit is the P01 decision core (HYP-RP); `dom_declared`,
  `caseSplit_nonneg`, `declared_nonneg` for the declared ledger.

Proof structure (the native route; no ArkLib/z-lean protocol layer):
1. `Agree m V V'` (§1): two transcript views agree on rounds `≤ m`; every derived object of R00's
   verifier state (`D1`, `D2`, `pub`, `Qp`, fold/stage objects, `stageIn`, the claims) depends only
   on the rounds it reads (prefix-fixedness, the "coefficients fixed BEFORE the challenge" trap).
2. `Dcl` (§2): the canonical stage claim `D_{s,j}`; the mask-sum (`j = 0`) and fold claims are its
   forms (`claim_of_Dcl`), and `D_{s,μ_s}` is the stage-end claim (`not_stageEnd`, via R00
   `foldClaim_end_iff`). The η / switch claims are the mask-free level-start claims (R00
   `eta_of_start0`, `switchClaim_iff_start`).
3. `fixView` (§3): the challenge-free view of a step (prefix challenges + ALL proof cells, including
   the current string, sent before the challenge); the full view agrees with it through round
   `n+1` (`agree_full`), so does the previous claim's view (`agree_prev`); the fresh challenge is
   transported to `F`, `QueryTuple × F^t` or `QueryTuple × QueryTuple` by `Equiv.refl` along the
   frozen kinds. The decision round is unfolded without casts (`chain_term`, HYP-RP).
4. Per-round steps (§4) for rounds `ℓ+3 … k`: λ (R08.1), η (R08.2, `Level0Adm`), mask sum
   (`R00.batch_unique`: U), fold
   (C06 F^sm: U, CA), switch (C06 SW: `StepAdm`, U), γ (C06 N6′: U, CA(1)), terminal (C06 TERM).
   Rounds `1 … ℓ+2` are the integrated S02 chain steps (`S02.round1`, `S02.roundStep_eps`,
   `S02.roundStep_alpha`).
5. Assembly (§5) along I02's partition (`I02.site`), the declared ledger dominating the
   proved column at admissible shapes (S03 `caseSplit_le_profile`).

Premises: exactly the frozen `CodeHyps` and `C07.DC`, plus `Adm` (inside `Params`) and the slot
producers. Integrated facts used as lemmas (not assumptions): M01 `stageStart_holds`,
`maskCoeffEq_holds`; C02 `decSpecOfU`; P01 `hypRP_holds`. No `sorry`, `admit`, `axiom` or
`native_decide`.
-/


open IOPContract Zook.Char2.Bsm2 G06R2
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

/-! ### index facts -/

export TranscriptPrefix (stageBase_ge stageBase_mono)

omit [Field F] [Fintype F] [DecidableEq F] in
theorem foldIdx_pos (ℓ : ℕ) (sh : Shape) (s j : ℕ) : 0 < foldIdx ℓ sh s j := by
  unfold foldIdx stageBase; omega

omit [Field F] [Fintype F] [DecidableEq F] in
theorem switchIdx_pos (ℓ : ℕ) (sh : Shape) (s : ℕ) : 0 < switchIdx ℓ sh s := Nat.succ_pos _

omit [Field F] [Fintype F] [DecidableEq F] in
/-- a switch before stage `s` happened no later than the start of stage `s` -/
theorem switchIdx_le_stageBase (ℓ : ℕ) (sh : Shape) {s' s : ℕ} (h : s' < s) (hs : s ≤ sh.S) :
    switchIdx ℓ sh s' ≤ stageBase ℓ sh s :=
  (I02.stageBase_succ ℓ sh s' (by omega)).symm.le.trans (stageBase_mono ℓ sh (by omega))

omit [Field F] [Fintype F] [DecidableEq F] in
/-- the γ round follows the last fold of the last stage -/
theorem blindIdx_eq_last (ℓ : ℕ) (sh : Shape) (hne : sh.levels ≠ []) :
    blindIdx ℓ sh = foldIdx ℓ sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ + 1 := by
  have hS : 0 < sh.S := List.length_pos_iff.2 hne
  have h := I02.stageBase_succ ℓ sh (sh.S - 1) (by omega)
  rw [Nat.sub_add_cancel hS, I02.stageBase_eq, Shape.S, I02.pre_length] at h
  rw [foldIdx, I02.blindIdx_eq, I02.back, length_backRounds 0 _ hne]
  simp only [Shape.S] at hS h ⊢; omega

/-! ### derived objects agree -/

theorem D1_eq (h : Agree m V V') (hm : 1 ≤ m) (b : CodeFam F) : R00.D1 V b = R00.D1 V' b := by
  unfold R00.D1 R00.W1w; rw [h.cell 1 Nat.one_pos hm]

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

theorem pub_eq (h : Agree m V V') (hm : ell p q + 4 ≤ m) (x : Fin p → F) :
    R00.pub V x = R00.pub V' x := by
  unfold R00.pub
  rw [frontR_eq h (by omega), h.tau, eps_eq h (by omega), alpha_eq h (by omega),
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

/-! ### fold objects -/

theorem Agree.folds (h : Agree m V V') (s j : ℕ) (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.Trace.SameFolds V V' s j := by
  intro i
  have bound : foldIdx (ell p q) sh s (i.val + 1) ≤ m := (Nat.add_le_add_left i.isLt _).trans hm
  unfold R00.Trace.message
  exact Prod.ext (by simp only [R00.foldMsg, h.cell _ (foldIdx_pos _ _ _ _) bound])
    (h.fch _ (foldIdx_pos _ _ _ _) bound)

theorem foldClaim_iff (h : Agree m V V') (b : CodeFam F) (l : LevelShape) (s j : ℕ)
    (st : R00.StageIn F sh.K2) (f2 : Fin sh.K2 → F) (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.foldClaim V b l s j st f2 ↔ R00.foldClaim V' b l s j st f2 := by
  unfold R00.foldClaim
  have frame := h.folds s j hm
  rw [frame.word st, frame.ker st, frame.coins, frame.value (st := st) rfl]

/-! ### stage-end and switch objects -/

/-- Project every end-of-stage field consumed by switch, blinding or terminal checks. -/
theorem endFields {s : ℕ} (h : R00.Trace.SameFolds V V' s (sh.levelAt s).μ) (st : R00.StageIn F sh.K2) :
    (∀ l, R00.FEnd V st l s = R00.FEnd V' st l s) ∧
    (∀ l, R00.kEnd V st l s = R00.kEnd V' st l s) ∧
    R00.σ2End V st s = R00.σ2End V' st s ∧ R00.runEnd V st s = R00.runEnd V' st s := by
  have ts : R00.thetaVec V s = R00.thetaVec V' s := h.challenges
  exact ⟨fun l => funext fun y => congrFun (congrFun (h.word st) y.val) 0,
    fun l => funext fun i => congrFun (congrFun (h.ker st) 0) i.val,
    by simp only [R00.σ2End, ts], h.value rfl⟩

theorem stageIn_eq_of (h : Agree m V V') (cs : Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) {s j : ℕ} (hs : s ≤ sh.S) (hm : foldIdx (ell p q) sh s j ≤ m) :
    R00.stageIn V cs b x s = R00.stageIn V' cs b x s := by
  have hm' : sumIdx (ell p q) sh s ≤ m := (Nat.le_add_right _ _).trans hm
  replace hm : stageBase (ell p q) sh s ≤ m := (Nat.le_succ _).trans hm'
  obtain ⟨hk, hσ⟩ :=
    TranscriptPrefix.stageIn_kerσ_congr ⟨h.fch, h.sw, fun _ => h.tau⟩ cs b x s hs hm'
  have word (i : ℕ) (hi : i ≤ s) : R00.Trace.oracle V i = R00.Trace.oracle V' i := by
    cases i with
    | zero => simp only [R00.Trace.oracle, h.cell 1 Nat.one_pos (by have := stageBase_ge (ell p q) sh s; omega)]
    | succ i =>
      simp only [R00.Trace.oracle, h.cell _ (switchIdx_pos _ _ _) ((switchIdx_le_stageBase _ _ hi hs).trans hm)]
  have hv : (R00.stageIn V cs b x s).run = (R00.stageIn V' cs b x s).run := by
    apply R00.Trace.value_agree
    · have h0 : sumIdx (ell p q) sh 0 ≤ m := by
        have := stageBase_mono (ell p q) sh (Nat.zero_le s); unfold sumIdx at hm' ⊢; omega
      simp only [R00.stageIn, R00.batchStep, R00.start0, R00.muS, R00.epsS,
        pub_eq h ((stageBase_ge _ _ _).trans hm) x, h.cell (sumIdx (ell p q) sh 0) (Nat.succ_pos _) h0,
        h.fch (sumIdx (ell p q) sh 0) (Nat.succ_pos _) h0]
    · intro i
      have bound := (switchIdx_le_stageBase (ell p q) sh i.isLt hs).trans hm
      have hi : sumIdx (ell p q) sh (i + 1) ≤ m := by
        have := stageBase_mono (ell p q) sh (show i.val + 1 ≤ s from i.isLt); unfold sumIdx at hm' ⊢; omega
      exact R00.Trace.running_agree i (h.folds i _ (by unfold foldIdx; unfold switchIdx at bound; omega))
        (by simp only [R00.swChal, h.sw _ (switchIdx_pos _ _ _) bound])
        (fun _ _ _ => by rw [word i i.isLt.le])
        (by simp only [R00.muS, h.cell (sumIdx (ell p q) sh (i + 1)) (Nat.succ_pos _) hi])
        (h.fch (sumIdx (ell p q) sh (i + 1)) (Nat.succ_pos _) hi)
  have hw : (R00.stageIn V cs b x s).word = (R00.stageIn V' cs b x s).word := by
    simpa only [R00.Trace.oracle_eq] using word s le_rfl
  cases l : R00.stageIn V cs b x s
  cases r : R00.stageIn V' cs b x s
  simp only [l,r] at hk hσ hv hw
  congr

/-- the padded switch claim `s → s+1` reads only rounds `≤ switchIdx s` -/
theorem switchClaim_iff (h : Agree m V V') (cs : Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) {s : ℕ} (hs : s + 1 < sh.S) (hm : switchIdx (ell p q) sh s ≤ m) (f2 : Fin sh.K2 → F) :
    R00.switchClaim V b (sh.levelAt s) (sh.levelAt (s + 1)) s (R00.stageIn V cs b x s) f2 ↔
      R00.switchClaim V' b (sh.levelAt s) (sh.levelAt (s + 1)) s (R00.stageIn V' cs b x s) f2 := by
  have hf : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m := by unfold foldIdx; unfold switchIdx at hm; omega
  rw [stageIn_eq_of h cs b x (by omega) hf]
  unfold R00.switchClaim
  obtain ⟨word, ker, aux, run⟩ := endFields (h.folds s _ hf) (R00.stageIn V' cs b x s)
  rw [h.cell _ (switchIdx_pos _ _ _) hm, h.sw _ (switchIdx_pos _ _ _) hm, word, ker, aux, run]

/-- the mask-free input of level `s` reads only rounds `≤ stageBase s` -/
theorem preIn_eq_of (h : Agree m V V') (cs : Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) {s : ℕ} (hs : s < sh.S) (hm : stageBase (ell p q) sh s ≤ m) :
    R00.preIn V cs b x s = R00.preIn V' cs b x s := by
  cases s with
  | zero =>
    have := stageBase_ge (ell p q) sh 0
    simp only [R00.preIn, R00.start0, pub_eq h (by omega) x, h.cell 1 Nat.one_pos (by omega)]
  | succ s =>
    have hsw : switchIdx (ell p q) sh s ≤ m := (switchIdx_le_stageBase _ _ (Nat.lt_succ_self s) hs.le).trans hm
    have hf : foldIdx (ell p q) sh s (sh.levelAt s).μ ≤ m := by unfold foldIdx; unfold switchIdx at hsw; omega
    simp only [R00.preIn]
    rw [stageIn_eq_of h cs b x (by omega) hf]
    unfold R00.switchStep
    obtain ⟨word, ker, aux, run⟩ := endFields (h.folds s _ hf) (R00.stageIn V' cs b x s)
    simp only [R00.swChal, h.sw _ (switchIdx_pos _ _ _) hsw, h.cell _ (switchIdx_pos _ _ _) hsw, word, ker,
      aux, run]

theorem frontClaim_iff (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (i : ℕ) (hm : ell p q + 2 ≤ m) :
    S02.frontClaim V cs b x i ↔ S02.frontClaim V' cs b x i := by
  unfold S02.frontClaim
  rw [D1_eq h (by omega) b, alpha_eq h hm, muT_eq h (by omega), fmsg_eq h hm]
  simp only [R00.Qp, eps_eq h (by omega), h.tau]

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
  simp only [PhiLam_congr (pub := R00.pub V x) (pub' := R00.pub V' x) cs rfl h.tau
    (eps_eq h (by omega)) (alpha_eq h (by omega)) (h.fch _ (by omega) hm) (frontR_eq h (by omega))]

/-- the γ claim (after round `k−1`) reads only rounds `≤ k−1` -/
theorem gammaClaim_iff (h : Agree m V V') (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (b : CodeFam F) (x : Fin p → F) (hne : sh.levels ≠ []) (hm : blindIdx (ell p q) sh ≤ m) :
    R00.gammaClaim V b sh.last (R00.stageIn V cs b x (sh.S - 1)) ↔
      R00.gammaClaim V' b sh.last (R00.stageIn V' cs b x (sh.S - 1)) := by
  have hb := blindIdx_eq_last (ell p q) sh hne
  have hb5 := I02.blindIdx_eq (ell p q) sh
  have hf : foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ ≤ m := by omega
  rw [stageIn_eq_of h cs b x (by omega) hf]
  unfold R00.gammaClaim
  obtain ⟨word, ker, aux, run⟩ := endFields (h.folds _ _ hf) (R00.stageIn V' cs b x _)
  rw [h.cell _ (by omega) hm, word, W2w_eq h (by omega), ker, aux, h.fch _ (by omega) hm, run]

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
  unfold Dcl
  rw [D2_eq h (by unfold foldIdx stageBase at hm; omega) b, stageIn_eq_of h cs b x hs hm]
  exact exists_congr fun f2 => and_congr Iff.rfl (foldClaim_iff h b _ s j _ f2 hm)

/-- **stage claims are chain claims**: `D_{s,j}` is the R00 claim after round `foldIdx s j`
(`j ≥ 1`: the fold claim; `j = 0`: the batched claim after the mask-sum round `sumIdx s`). -/
theorem claim_of_Dcl (V : R00.TView F p q sh)
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F) {s j r : ℕ}
    (hs : s < sh.S) (hj : j ≤ (sh.levelAt s).μ) (hr : r = foldIdx (ell p q) sh s j)
    (hD : Dcl V cs b x s j) : R00.claimAt V cs b x r := by
  subst hr
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact (R00.claimAt_of_kind V cs b x (I02.roundKind_stageSum (ell p q) sh hs)).mpr hD
  · exact (R00.claimAt_of_kind V cs b x (I02.roundKind_fold _ _ hs hj1 hj)).mpr hD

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
    (O k : ℕ → ℕ → F) (M : Fin (2 * l.μ + 1) → F) (θs : List F) (c' run : F) :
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

variable {n : ℕ} (pf : Seq (ProofString (fun _ => F) (len p q sh)) (n + 2))
  (ρ : Seq (Rand F p q sh) (n + 1))

/-- the full view of `(pf, ρ.snoc c)` agrees with the fixed view through round `n+1` -/
theorem agree_full (c : Rand F p q sh (n + 2)) :
    Agree (n + 1) (R00.viewOf pf (ρ.snoc c)) (fixView pf ρ) := by
  refine ⟨fun r _ _ => rfl, fun r h1 h2 => ?_, ?_, fun r h1 h2 => ?_⟩ <;>
    simp [fixView, R00.viewOf_take_snoc pf ρ c, R00.TView.trunc, *]

/-- ... and has the SAME cells in every round (cells never depend on challenges) -/
theorem cell_full (c : Rand F p q sh (n + 2)) :
    (R00.viewOf pf (ρ.snoc c)).cell = (fixView pf ρ).cell := rfl

/-- the prefix view (the view of the previous claim) agrees with the fixed view through `n+1` -/
theorem agree_prev : Agree (n + 1) (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ) (fixView pf ρ) := by
  refine ⟨fun r h1 h2 => ?_, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl⟩
  funext i
  simp [fixView, R00.viewOf, S02.pfCell, h1, h2, show r ≤ n + 2 by omega, Seq.take]

theorem sw_full (c : Rand F p q sh (n + 2)) {t : ℕ} {d : ℕ+} {e : QueryTuple t d × (Fin t → F)}
    (h : ChalView.asSwitch (roundKind (ell p q) sh (n + 2)) c = some ⟨t, d, e⟩) :
    (R00.viewOf pf (ρ.snoc c)).sw (n + 2) t d = e :=
  R00.sw_viewOf pf (ρ.snoc c) (n + 1) (Nat.lt_succ_self _) t d e (by rw [S02.snoc_last]; exact h)

variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (verifier : QueryFn F p q sh) (x : Fin p → F)

/-- a true next chain value (non-terminal round) is a true next claim on the full view -/
theorem next_claim (hne : n + 2 ≠ roundsOf p q sh) {k : RoundKind}
    (hk : roundKind (ell p q) sh (n + 2) = k) (c : Rand F p q sh (n + 2))
    (h : R00.chain cs b verifier (n + 2) x pf (ρ.snoc c) = true) :
    R00.claimOfKind (R00.viewOf pf (ρ.snoc c)) cs b x k :=
  (R00.claimAt_of_kind _ cs b x hk).mp ((R00.chain_of_ne cs b verifier hne x pf _).mp h)

end Fix

/-! ### challenge types of the back-end rounds (`Equiv.refl` along the frozen kinds) -/

section ChalEquiv
variable {F : Type}

theorem field_equiv {K : RoundKind}
    (hK : (∃ c, K = .commitW2 c) ∨ K = .gadget ∨ (∃ s j, K = .fold s j) ∨ (∃ c, K = .blinders c) ∨
      (∃ s, K = .stageSum s)) :
    ∃ e : K.Chal F ≃ F, ∀ c, ChalView.asField K c = some (e c) := by
  rcases hK with ⟨c, rfl⟩ | rfl | ⟨s, j, rfl⟩ | ⟨c, rfl⟩ | ⟨s, rfl⟩ <;> exact ⟨Equiv.refl _, fun _ => rfl⟩

theorem switch_equiv {K : RoundKind} {s c t : ℕ} {d : ℕ+} (hK : K = .switch s c t d) :
    ∃ e : K.Chal F ≃ QueryTuple t d × (Fin t → F), ∀ c, ChalView.asSwitch K c = some ⟨t, d, e c⟩ := by
  subst hK; exact ⟨Equiv.refl _, fun _ => rfl⟩

theorem term_equiv {K : RoundKind} {a t t2 : ℕ} {d d2 : ℕ+} (hK : K = .terminal a t d t2 d2) :
    ∃ e : K.Chal F ≃ QueryTuple t d × QueryTuple t2 d2,
      ∀ c, M02.qOfChal t d K c = (e c).1 ∧ M02.s2OfChal t2 d2 K c = (e c).2 := by
  subst hK; exact ⟨Equiv.refl _, fun c => ⟨M02.fitQ_self _ _ _, M02.fitQ_self _ _ _⟩⟩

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
  rw [show termIdx (ell p q) sh - 1 = n + 1 from show roundsOf p q sh - 1 = n + 1 by omega]
  simp [M02.chalAt, show n + 1 < roundsOf p q sh by omega, reidx, S02.snoc_last]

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
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (verifier : QueryFn F p q sh)

/-- **λ round** (`ℓ+3`): a false front claim `Q'(α) ≠ R` survives the fresh `λ` with probability
`≤ 2/|F|` (R08.1), for every decoded `W1`, `W2` (the round-`ℓ+3` string, fixed before `λ`). -/
theorem step_lam (κ : Ledger F p) (hκ : ∀ x, 2 / (Fintype.card F : ℚ) ≤ κ (ell p q + 1 + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ (ell p q + 1) := by
  intro _ x pf ρ hfalse
  have hne2 : ell p q + 1 + 2 ≠ roundsOf p q sh := (S02.lt_roundsOf p q sh _ (by omega)).ne
  have hprev : ¬ S02.frontClaim (fixView pf ρ) cs b x (ell p q) := fun h =>
    S02.not_claim_of_false cs b verifier x (S02.lt_roundsOf p q sh _ (by omega)).ne hfalse
      ((S02.claimAt_front _ cs b x (ell p q) le_rfl).mpr ((frontClaim_iff (agree_prev pf ρ) cs b x _ le_rfl).mpr h))
  have hk : roundKind (ell p q) sh (ell p q + 1 + 2) = .commitW2 sh.n2 := I02.roundKind_commitW2 _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inl ⟨_, hk⟩)
  have hκ0 : 0 ≤ κ (ell p q + 1 + 2) x := le_trans (by positivity) (hκ x)
  apply StageProgram.Application.testPair E (R00.D1 (fixView pf ρ) b) (R00.D2 (fixView pf ρ) b) _
    (fun V1 f2 L => decide (PhiLam cs { R00.pub (fixView pf ρ) x with lam := L }
      (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1) (auxOf sh f2) = 0)) hκ0
  · intro V1 f2 hD1 _
    exact (Zook.Char2.Capstone.R08.lam_holds cs (R00.pub (fixView pf ρ) x) _ _ _
      (fun heq => hprev ⟨V1, hD1, (R00.frontSumAfter_full (R00.Qp (fixView pf ρ) cs x V1)
        (R00.alpha (fixView pf ρ))).trans heq⟩)).trans (hκ x)
  · intro c hc
    have hA := agree_full pf ρ c
    obtain ⟨V1, f2, h1, h2, h3⟩ := next_claim pf ρ cs b verifier x hne2 hk c hc
    refine ⟨V1, f2, h1, h2, decide_eq_true ?_⟩
    exact Eq.trans (PhiLam_congr (pub := { R00.pub (fixView pf ρ) x with lam := E c })
      (pub' := R00.pub (R00.viewOf pf (ρ.snoc c)) x) cs rfl hA.tau.symm (eps_eq hA (by omega)).symm
      (alpha_eq hA le_rfl).symm (S02.fch_field pf ρ hE c).symm (frontR_eq hA le_rfl).symm _ _ _) h3

/-- **η round** (`ℓ+4`): a false λ claim (`Φ'(λ) ≠ 0`) survives the fresh `η` with probability
`≤ 2/|F|` (R08.2; uses `Level0Adm`), for every adaptive `(T, U)` of the round-`ℓ+4` string. -/
theorem step_eta (hadm : Level0Adm (N1 p q) sh.level0) (κ : Ledger F p)
    (hκ : ∀ x, 2 / (Fintype.card F : ℚ) ≤ κ (ell p q + 2 + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ (ell p q + 2) := by
  intro _ x pf ρ hfalse
  have hne2 : ell p q + 2 + 2 ≠ roundsOf p q sh := (S02.lt_roundsOf p q sh _ (by omega)).ne
  have hprev : ¬ ∃ V1 f2, R00.D1 (fixView pf ρ) b = some V1 ∧ R00.D2 (fixView pf ρ) b = some f2 ∧
      PhiLam cs (R00.pub (fixView pf ρ) x) (wpart sh.level0 q V1) (frontMaskOf sh.level0 q (ell p q) V1)
        (auxOf sh f2) = 0 := fun h =>
    S02.not_claim_of_false cs b verifier x (S02.lt_roundsOf p q sh _ (by omega)).ne hfalse
      ((R00.claimAt_of_kind _ cs b x (I02.roundKind_commitW2 _ _)).mpr
        ((lamClaim_iff (agree_prev pf ρ) cs b x le_rfl).mpr h))
  have hk : roundKind (ell p q) sh (ell p q + 2 + 2) = .gadget := I02.roundKind_gadget _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inl hk))
  have hκ0 : 0 ≤ κ (ell p q + 2 + 2) x := le_trans (by positivity) (hκ x)
  have hpub : ∀ c, R00.pub (R00.viewOf pf (ρ.snoc c)) x = { R00.pub (fixView pf ρ) x with η := E c } := by
    intro c
    have hA := agree_full pf ρ c
    have hη : (R00.viewOf pf (ρ.snoc c)).fch (ell p q + 4) = E c := S02.fch_field pf ρ hE c
    unfold R00.pub
    rw [hη, frontR_eq hA (by omega), hA.tau, eps_eq hA (by omega), alpha_eq hA (by omega),
      hA.fch (ell p q + 3) (by omega) (by omega), cell_full pf ρ c]
  apply StageProgram.Application.testPair E (R00.D1 (fixView pf ρ) b) (R00.D2 (fixView pf ρ) b) _
    (fun V1 f2 Y => decide (
      (∑ c', ∑ i, V1 c' i * sigma1 cs { R00.pub (fixView pf ρ) x with η := Y } sh.level0 c' i) +
        (∑ i, f2 i * sigma2Init { R00.pub (fixView pf ρ) x with η := Y } sh i) =
          muBatch cs { R00.pub (fixView pf ρ) x with η := Y })) hκ0
  · intro V1 f2 hD1 hD2
    exact (Zook.Char2.Capstone.R08.eta_holds cs sh hadm (R00.pub (fixView pf ρ) x) V1 f2
      (fun h0 => hprev ⟨V1, f2, hD1, hD2, h0⟩)).trans (hκ x)
  · intro c hc
    obtain ⟨V1, f2, h1, h2, h3⟩ := next_claim pf ρ cs b verifier x hne2 hk c hc
    rw [hpub c] at h3
    exact ⟨V1, f2, h1, h2, decide_eq_true h3⟩

open Classical in
/-- **mask-sum round** `s`: a false mask-free level-start claim (the η claim for `s = 0`, the switch
claim for `s ≥ 1`) survives the fresh batching challenge `ε_s` with probability `≤ 1/|F|`
(premise U of level `s`: `R00.batch_unique`). -/
theorem step_stageSum (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (hU0 : (levelCode b sh.level0).U) {s : ℕ} (hs : s < sh.S) (hU : (levelCode b (sh.levelAt s)).U)
    (n : ℕ) (hn : n + 2 = sumIdx (ell p q) sh s) (κ : Ledger F p)
    (hκ : ∀ x, 1 / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hback := I02.pre_le_back sh hs
  have hbl := I02.blindIdx_eq (ell p q) sh
  have hbr := P01.blindIdx_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = stageBase (ell p q) sh s := by unfold sumIdx at hn; omega
  have hlt : n + 2 < roundsOf p q sh := by
    rw [hn, sumIdx, I02.stageBase_eq]; omega
  let v := fixView pf ρ
  have hA := agree_prev pf ρ
  have hprev : ¬ ∃ f2, R00.D2 v b = some f2 ∧ R00.startClaim b (sh.levelAt s) (R00.preIn v cs b x s) f2 := by
    rintro ⟨f2, hd, hsc⟩
    refine S02.not_claim_of_false cs b verifier x (by omega) hfalse ?_
    have hd' : R00.D2 _ b = some f2 := (D2_eq hA (by have := stageBase_ge (ell p q) sh s; omega) b).trans hd
    cases s with
    | zero =>
      have h4 : n + 1 = ell p q + 4 := by rw [hn1]; simp [stageBase]
      rw [R00.levelAt_zero] at hsc
      obtain ⟨V1, h1, heq⟩ := R00.eta_of_start0 hdec b hU0 v cs x f2 hsc
      refine (R00.claimAt_of_kind _ cs b x
        (show roundKind (ell p q) sh (n + 1) = .gadget by rw [h4]; exact I02.roundKind_gadget _ _)).mpr ⟨V1, f2, ?_, hd', ?_⟩
      · rw [D1_eq hA (by omega) b]; exact h1
      · rw [pub_eq hA (by omega) x]; exact heq
    | succ s =>
      have hsw : n + 1 = switchIdx (ell p q) sh s := by
        rw [hn1, I02.stageBase_succ _ _ s (by omega)]; rfl
      refine (R00.claimAt_of_kind _ cs b x
        (show roundKind (ell p q) sh (n + 1) = .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m)
          (sh.levelAt s).t (sh.levelAt s).n by rw [hsw]; exact I02.roundKind_switch _ _ hs)).mpr ⟨f2, hd', ?_⟩
      exact (switchClaim_iff hA cs b x hs hsw.ge f2).mpr ((R00.switchClaim_iff_start b v s (R00.stageIn v cs b x s) f2).mp hsc)
  have hk : roundKind (ell p q) sh (n + 2) = .stageSum s := by rw [hn]; exact I02.roundKind_stageSum _ _ hs
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hk⟩))))
  let st := R00.preIn v cs b x s
  let step (f : Fin sh.K2 → F) : StageProgram.Application _ :=
    ⟨FoldSwitch.batch b (sh.levelAt s) (stageMaskOf sh f s (sh.levelAt s).μ) hU,
      FoldSwitch.startFrame st s f, (R00.muS v s : F), E⟩
  apply StageProgram.Application.refine (R00.D2 v b) step _ (le_trans (by positivity) (hκ x))
    (fun _ _ => hκ x)
  · exact fun f hd => Bool.eq_false_iff.mpr fun good =>
      hprev ⟨f, hd, (FoldSwitch.start_iff b st s f).mp good⟩
  · intro c hc
    let w := R00.viewOf pf (ρ.snoc c)
    obtain ⟨f, hd, valid⟩ := next_claim pf ρ cs b verifier x hlt.ne hk c hc
    refine ⟨f, hd, ?_⟩
    change R00.foldClaim w b _ s 0 (R00.stageIn w cs b x s) f at valid
    rw [R00.stageIn_eq, preIn_eq_of (agree_full pf ρ c) cs b x hs hn1.ge] at valid
    have fresh : R00.epsS w s = E c := (congrArg w.fch hn).symm.trans (S02.fch_field pf ρ hE c)
    change (FoldSwitch.claim b _ _ _ _).valid ((FoldSwitch.batch b _ _ hU).advance
      (FoldSwitch.startFrame st s f) (R00.muS w s : F) (E c)) = true
    rw [← fresh]
    exact (FoldSwitch.batch_iff b w st s f hU).mpr valid

open Classical in
/-- **fold round** `(s, j'+1)`: a false `D_{s,j'}` (the batched claim after the mask-sum round for
`j' = 0`, else a fold claim) survives the fresh `θ` with probability `≤ max(e,2)/|F|`
(C06 Theorem F^sm; premises U and CA of level `s`). -/
theorem step_fold {s j' e : ℕ} (hs : s < sh.S) (hj : j' + 1 ≤ (sh.levelAt s).μ)
    (hU : (levelCode b (sh.levelAt s)).U)
    (hCA : (levelCode b (sh.levelAt s)).CA (2 ^ ((sh.levelAt s).μ - (j' + 1))) e)
    (n : ℕ) (hn : n + 2 = foldIdx (ell p q) sh s (j' + 1)) (κ : Ledger F p)
    (hκ : ∀ x, ((max e 2 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hfb := P01.foldIdx_lt_blind (p := p) (q := q) hs (by omega) hj
  have hbr := P01.blindIdx_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh s j' := by unfold foldIdx at hn ⊢; omega
  have hprev : ¬ Dcl (fixView pf ρ) cs b x s j' := fun hD =>
    S02.not_claim_of_false cs b verifier x (by omega) hfalse
      (claim_of_Dcl _ cs b x hs (by omega) hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x hs.le hn1.ge).mpr hD))
  have hk : roundKind (ell p q) sh (n + 2) = .fold s (j' + 1) := by
    rw [hn]; exact I02.roundKind_fold _ _ hs (by omega) hj
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inr (Or.inl ⟨s, j' + 1, hk⟩)))
  have hκ0 : 0 ≤ κ (n + 2) x := le_trans (by positivity) (hκ x)
  let v := fixView pf ρ
  let st := R00.stageIn v cs b x s
  let r := (sh.levelAt s).μ - (j' + 1)
  have width : j' + 1 + r = (sh.levelAt s).μ := by dsimp [r]; omega
  let step (f : Fin sh.K2 → F) : StageProgram.Application _ :=
    ⟨FoldSwitch.fold b (sh.levelAt s) (stageMaskOf sh f s (sh.levelAt s).μ) width hU hCA,
      FoldSwitch.Replay.observed v st s f j' (r+1), R00.foldMsg v s (j'+1), E⟩
  apply StageProgram.Application.refine (R00.D2 v b) step _ hκ0 (fun _ _ => hκ x)
  · exact fun f hd => decide_eq_false fun good =>
      hprev ⟨f, hd, (DClaim_width b _ j' (by dsimp [r]; omega) _ _ _ _ _ _).mpr good⟩
  · intro c hc
    let w := R00.viewOf pf (ρ.snoc c)
    have ha := agree_full pf ρ c
    obtain ⟨f, hd, valid⟩ := next_claim pf ρ cs b verifier x (by omega) hk c hc
    refine ⟨f, hd, ?_⟩
    change R00.foldClaim w b _ s (j'+1) (R00.stageIn w cs b x s) f at valid
    rw [stageIn_eq_of ha cs b x hs.le hn1.ge] at valid
    have fresh : R00.theta w s (j'+1) = E c :=
      (congrArg w.fch hn).symm.trans (S02.fch_field pf ρ hE c)
    have frame : FoldSwitch.Replay.observed w st s f j' (r+1) =
        FoldSwitch.Replay.observed v st s f j' (r+1) := by
      have localFrame := ha.folds s j' hn1.ge
      simp only [FoldSwitch.Replay.observed, w, v, localFrame.word, localFrame.ker,
        localFrame.coins, localFrame.value (st := st) rfl]
    change (FoldSwitch.claim b _ _ _ _).valid ((FoldSwitch.fold b _ _ width hU hCA).advance
      (FoldSwitch.Replay.observed v st s f j' (r+1)) (R00.foldMsg v s (j'+1)) (E c)) = true
    rw [← fresh, ← frame]
    erw [FoldSwitch.Replay.one w st s f b j' r e width hU hCA]
    exact decide_eq_true valid

open Classical in
/-- **switch round** `s → s+1`: a false stage-end claim `D_{s,μ_s}` survives the fresh `(Q_s, ζ_s)`
with probability `≤ (A/n)^t(1−1/|F|) + 1/|F|` (C06 Theorem SW; premises `StepAdm`, U of level
`s+1`). -/
theorem step_switch {s : ℕ}
    (hs : s + 1 < sh.S) (hstep : StepAdm (sh.levelAt s) (sh.levelAt (s + 1)))
    (hU' : (levelCode b (sh.levelAt (s + 1))).U) (n : ℕ) (hn : n + 2 = switchIdx (ell p q) sh s)
    (κ : Ledger F p)
    (hκ : ∀ x, ((agreeA (sh.levelAt s).n (sh.levelAt s).rad : ℚ) / ((sh.levelAt s).n : ℕ)) ^
      (sh.levelAt s).t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hsb := R00.switchIdx_lt_blindIdx (ell p q) sh s hs
  have hbr := P01.blindIdx_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh s (sh.levelAt s).μ := by
    unfold foldIdx; unfold switchIdx at hn; omega
  have hprev : ¬ Dcl (fixView pf ρ) cs b x s (sh.levelAt s).μ := fun hD =>
    S02.not_claim_of_false cs b verifier x (by omega) hfalse
      (claim_of_Dcl _ cs b x (by omega) le_rfl hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x (by omega) hn1.ge).mpr hD))
  have hk : roundKind (ell p q) sh (n + 2) = .switch s ((sh.levelAt (s + 1)).n * (sh.levelAt (s + 1)).m)
      (sh.levelAt s).t (sh.levelAt s).n := by
    rw [hn]; exact I02.roundKind_switch _ _ hs
  obtain ⟨E, hE⟩ := switch_equiv (F := F) hk
  have hκ0 : 0 ≤ κ (n + 2) x := le_trans (Zook.Char2.Capstone.C06.switchBound_nonneg (F := F) _ _ _) (hκ x)
  let v := fixView pf ρ
  let st := R00.stageIn v cs b x s
  let word := fun (y : Fin (sh.levelAt (s+1)).n) (i : Fin (sh.levelAt (s+1)).m) =>
    v.cell (switchIdx (ell p q) sh s) (y.val * (sh.levelAt (s+1)).m + i.val)
  let step (f : Fin sh.K2 → F) : StageProgram.Application _ :=
    ⟨FoldSwitch.switch b _ (stageMaskOf sh f s _) _ hstep hU',
      FoldSwitch.actualEnd v st s f, word, E⟩
  apply StageProgram.Application.refine (R00.D2 v b) step _ hκ0 (fun _ _ => hκ x)
  · exact fun f hd => Bool.eq_false_iff.mpr fun good =>
      hprev ⟨f, hd, (FoldSwitch.input_iff b v st s f).mp good⟩
  · intro c hc
    have hA := agree_full pf ρ c
    obtain ⟨f2, h2, hsc⟩ := next_claim pf ρ cs b verifier x (by omega) hk c hc
    rw [stageIn_eq_of hA cs b x (by omega) hn1.ge] at hsc
    have hsw : (R00.viewOf pf (ρ.snoc c)).sw (switchIdx (ell p q) sh s) (sh.levelAt s).t (sh.levelAt s).n =
        E c := hn ▸ sw_full pf ρ c (hE c)
    unfold R00.switchClaim at hsc
    obtain ⟨wordEq, ker, aux, run⟩ := endFields (hA.folds s _ hn1.ge) st
    rw [hsw, ker, aux, run, wordEq] at hsc
    exact ⟨f2, h2, (FoldSwitch.switch_valid b v st s f2 hstep hU' word (E c)).mpr hsc⟩

open Classical in
/-- **γ round** (`k−1`): a false stage-end claim of the last stage (hence, by U of `W2`, a false
`GammaPre`) survives the fresh `γ` with probability `≤ max(e_a, e_2, 1)/|F|` (C06 Lemma N6′;
premises U and CA(1) of the last level code and of `W2`). -/
theorem step_gamma (hdec : G06R2.C02.decSpecOfU (F := F))
    (hmc : G06R2.M01.maskCoeffEq (F := F)) (hne : sh.levels ≠ [])
    {ea eb : ℕ} (hUa : (levelCode b sh.last).U) (hU2 : (auxCode b sh).U)
    (hCAa : (levelCode b sh.last).CA 1 ea) (hCA2 : (auxCode b sh).CA 1 eb)
    (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) (κ : Ledger F p)
    (hκ : ∀ x, ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hS : 0 < sh.S := List.length_pos_iff.2 hne
  have hb := blindIdx_eq_last (ell p q) sh hne
  have hbr := P01.blindIdx_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := by omega
  have hprev : ¬ Dcl (fixView pf ρ) cs b x (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := fun hD =>
    S02.not_claim_of_false cs b verifier x (by omega) hfalse
      (claim_of_Dcl _ cs b x (by omega) le_rfl hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x (by omega) hn1.ge).mpr hD))
  let v := fixView pf ρ
  let st := R00.stageIn v cs b x (sh.S - 1)
  have hpre : ¬ GammaPre b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 (R00.FEnd v st sh.last (sh.S - 1))
      (R00.W2w v) (R00.kEnd v st sh.last (sh.S - 1)) (R00.σ2End v st (sh.S - 1))
      (R00.runEnd v st (sh.S - 1)) := by
    intro hg
    obtain ⟨f2, hD2, hse⟩ := R00.stageEnd_of_gammaPre hdec b hU2 _ _ _ _ _ _ hg
    exact not_stageEnd hmc f2 hD2 hprev (by rwa [R00.levelAt_last])
  have hk : roundKind (ell p q) sh (n + 2) = .blinders (sh.last.n + sh.n2 + 1) := by
    rw [hn]; exact I02.roundKind_blind _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hk⟩))))
  refine prob_le_via E _ _ (fun c hc => ?_)
    ((Zook.Char2.Capstone.C06.prob_gamma_le b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 ea eb hUa hU2 hCAa hCA2
      (fun y => v.cell (blindIdx (ell p q) sh) y.val) _
      (fun y => v.cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) _ _ _
      (v.cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) _ hpre).trans (hκ x))
  have hA := agree_full pf ρ c
  have hcl := next_claim pf ρ cs b verifier x (by omega) hk c hc
  change R00.gammaClaim _ b sh.last (R00.stageIn _ cs b x (sh.S - 1)) at hcl
  rw [stageIn_eq_of hA cs b x (by omega) hn1.ge] at hcl
  have hγ : (R00.viewOf pf (ρ.snoc c)).fch (blindIdx (ell p q) sh) = E c :=
    (congrArg _ hn).symm.trans (S02.fch_field pf ρ hE c)
  unfold R00.gammaClaim at hcl
  obtain ⟨wordEq, ker, aux, run⟩ := endFields (hA.folds _ _ hn1.ge) st
  rw [hγ, wordEq, ker, aux, run] at hcl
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
  have hprev : ¬ R00.gammaClaim (fixView pf ρ) b sh.last (R00.stageIn (fixView pf ρ) cs b x (sh.S - 1)) :=
    fun h => S02.not_claim_of_false cs b verifier x (by omega) hfalse
      ((R00.claimAt_of_kind _ cs b x (show roundKind (ell p q) sh (n + 1) = .blinders (sh.last.n + sh.n2 + 1) by
        rw [hn1]; exact I02.roundKind_blind _ _)).mpr
        ((gammaClaim_iff (agree_prev pf ρ) cs b x hne hn1.ge).mpr h))
  have hk : roundKind (ell p q) sh (n + 2) =
      .terminal (sh.NS + sh.K2) sh.last.t sh.last.n sh.aux.t2 sh.aux.n2 := by
    rw [hn]; exact I02.roundKind_term _ _
  obtain ⟨E, hE⟩ := term_equiv (F := F) hk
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
  obtain ⟨wordEq, ker, aux, run⟩ := endFields (hA.folds _ _ hm) (R00.stageIn (fixView pf ρ) cs b x _)
  rw [stageIn_eq_of hA cs b x (by omega) hm, wordEq, ker, aux, run,
    hA.fch _ (by omega) hn1.ge] at hT
  exact decide_eq_true hT

end Steps

/-! ## 5. Assembly: the frozen I06 target at the claim-chain and ledger slots -/

section Assembly
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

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
  refine ⟨S02.round1 cs b decCol hDC hU0 verifier κ fun x =>
    (roundKind_one (ell p q) P.shape ▸ hdom x 1 le_rfl (R00.one_lt_roundsOf p q P.shape).le :),
    fun n hlt => ?_⟩
  suffices step : G06R2.I06.RoundStep (R00.chain cs b verifier) κ n from step hlt
  have hne := Zook.Char2.Capstone.F04.levels_ne_nil P
  have hst := Zook.Char2.Capstone.M01.stageStart_holds (F := F)
  have hdec := Zook.Char2.Capstone.C02.decSpecOfU (F := F)
  have hmc := Zook.Char2.Capstone.M01.maskCoeffEq_holds (F := F)
  have hrow : ∀ x, kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F)
      (roundKind (ell p q) P.shape (n + 2)) ≤ κ (n + 2) x := fun x => hdom x (n + 2) (by omega) (by omega)
  rcases I02.site (ell p q) P.shape (r := n+2) (by omega) (by exact hlt) with
    ⟨h, -⟩ | ⟨h, hk⟩ | ⟨j, hpos, hj, h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩ | ⟨s, hs, h, hk⟩ | ⟨s, j, hs, hj1, hj2, h, hk⟩ |
      ⟨s, hs, h, hk⟩ | ⟨h, hk⟩ | ⟨h, hk⟩
  · omega
  · obtain rfl : n = 0 := by omega
    exact S02.roundStep_eps cs b verifier κ (hk ▸ hrow :)
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    exact S02.roundStep_alpha cs b verifier κ i (by omega) (hk ▸ hrow :)
  · obtain rfl : n = ell p q + 1 := by omega
    exact step_lam cs b verifier κ (hk ▸ hrow :)
  · obtain rfl : n = ell p q + 2 := by omega
    exact step_eta cs b verifier (Zook.Char2.Capstone.F04.level0Adm P) κ (hk ▸ hrow :)
  · exact step_stageSum cs b verifier hst hdec hU0 hs
      (hC.1 _ (Zook.Char2.Capstone.F04.levelAt_mem P hs)).2.1 n h κ (hk ▸ hrow :)
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨-, hU, -, hCA⟩ := hC.1 _ (Zook.Char2.Capstone.F04.levelAt_mem P hs)
    exact step_fold cs b verifier hs hj2 hU (hCA j' (by omega)) n h κ (hk ▸ hrow :)
  · exact step_switch cs b verifier hs (F04.stepAdm_of_shape P.adm.2 s hs)
      (hC.1 _ (Zook.Char2.Capstone.F04.levelAt_mem P hs)).2.1 n h κ (hk ▸ hrow :)
  · exact step_gamma cs b verifier hdec hmc hne (hC.1 _ (Zook.Char2.Capstone.F04.last_mem P)).2.1
      hC.2.2.2.1 hC.2.1 hC.2.2.2.2.2 n h κ (hk ▸ hrow :)
  · exact step_term cs b verifier hRP hne n h κ (hk ▸ hrow :)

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

/-- every proved (case-split) row is nonnegative -/
theorem caseSplit_nonneg (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ : ℕ) (k : RoundKind) :
    0 ≤ kappaCaseSplit ca ca2 sh ℓ (Fintype.card F) k := by
  cases k with
  | switch s c t n => exact Zook.Char2.Capstone.C06.switchBound_nonneg (F := F) _ _ _
  | terminal c t n t2 n2 => exact Zook.Char2.Capstone.C06.termBound_nonneg _ _ _ _ _ _
  | barrier => exact le_rfl
  | _ => simp only [kappaCaseSplit]; positivity

/-- the declared ledger is nonnegative on every actual round (I07's premise form) -/
theorem declared_nonneg (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    ∀ (x : Fin p → F) n, n < roundsOf p q P.shape → 0 ≤ declaredLedger ca ca2 q P.shape (n + 1) x :=
  fun x n hn => (caseSplit_nonneg ca ca2 P.shape (ell p q) _).trans
    (dom_declared P ca ca2 x (n + 1) (by omega) hn)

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
  | .stageSum _ => (0 : F)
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
  aesop (add simp [ite_eq_right, IOPContract.Seq, IOPKnowledge.Folding.cellD, Zook.Char2.Bsm2.Rand, Zook.Char2.Capstone.I06.cePf, Zook.Char2.Capstone.R00.viewOf])

theorem cell_ce_two {j : ℕ} (ρ : Seq (Rand F p q sh) j) (hj : 2 ≤ j) :
    (R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) j) ρ).cell 2 0 = 1 := by
  have hl : 0 < len p q sh 2 := by simp [len, I02.roundKind_two, RoundKind.cells]
  simp [R00.viewOf, IOPKnowledge.Folding.cellD, cePf, hj, hl]

omit [Fintype F] [DecidableEq F] in
theorem frontRun_ones {ℓ : ℕ} :
    ∀ k, frontRun (1 : F) (fun _ : Fin ℓ => ((0 : F), (0 : F), (0 : F))) (fun _ => 1) k = 1
  | 0 => rfl
  | k + 1 => by simp [frontRun, frontRun_ones k, frontStep]

/-- the analysis decoding of the zero word is the zero message (U) -/
theorem decSpec_zero (b : CodeFam F) (n : ℕ+) (K rad : ℕ) (hU : (codeAt b n K rad).U) (m : ℕ) :
    decSpec b n K m rad (fun _ _ => 0) = some (fun _ _ => 0) := by
  refine (Zook.Char2.Capstone.C02.decSpecOfU b n K rad hU m _).1 _ ?_
  simp [Close, disagreeRows, encInter, enc]

omit [Fintype F] [DecidableEq F] in
theorem msgCell_zero (l0 : LevelShape) (i : ℕ) : msgCell l0 (fun _ _ => (0 : F)) i = 0 := by
  unfold msgCell; split_ifs <;> rfl

omit [Fintype F] [DecidableEq F] in
theorem frontMask_zero (ℓ : ℕ) (X : Fin ℓ → F) : frontMask ℓ (fun _ => (0 : F)) X = 0 := by
  simp [frontMask, frontUni, coin]

omit [Fintype F] [DecidableEq F] in
theorem PhiLam_zero (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))
    (hl : pub.lam = 0) (hε : pub.ε = 0) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F) : PhiLam cs pub w M aux = 0 := by
  unfold PhiLam; rw [hl, hε]; ring

theorem prob_pos_of {Ω : Type} [Fintype Ω] {E : Ω → Bool} (ω : Ω) (h : E ω = true) : 0 < prob E :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp [h]⟩)
    (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω⟩)

/-- **the zero ledger fails the λ step of the R00 chain**, for EVERY shape, constraint system,
code family and verifier with U at level 0 and at `W2` (the transcript: all cells `0` except
`µ̃ = 1`, `ε = 0`, `α ≡ 1`: the front claim `Q'(α) = 0 ≠ 1 = R` is false, and the λ claim holds at
`λ = 0`, so `Pr_λ[C_{ℓ+3}] ≥ 1/|F| > 0`). -/
theorem not_roundStep_lam_zero (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (hU0 : (levelCode b sh.level0).U) (hU2 : (auxCode b sh).U)
    (x : Fin p → F) :
    ¬ G06R2.I06.RoundStep (R00.chain cs b verifier) (fun _ _ => 0) (ell p q + 1) := by
  intro hstep
  have hlt : ell p q + 1 + 1 < roundsOf p q sh := S02.lt_roundsOf p q sh _ (by omega)
  have hlt2 : ell p q + 1 + 2 < roundsOf p q sh := S02.lt_roundsOf p q sh _ (by omega)
  -- the zero words decode to zero
  have hD1 : ∀ (j : ℕ) (ρ' : Seq (Rand F p q sh) j),
      R00.D1 (R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) j) ρ') b = some (fun _ _ => 0) := by
    intro j ρ'
    rw [R00.D1, show R00.W1w (R00.viewOf (cePf j) ρ') = fun _ _ => 0 from
      funext₂ fun _ _ => cell_ce ρ' (by omega) _]
    exact decSpec_zero b _ _ _ (Zook.Char2.Capstone.I04.codeAt_U_of_levelCode hU0) _
  let pf : Seq (ProofString (fun _ => F) (len p q sh)) (ell p q + 1 + 2) := cePf _
  let ρ : Seq (Rand F p q sh) (ell p q + 1 + 1) := ceRho F p q sh _
  let W := R00.viewOf (cePf (F := F) (p := p) (q := q) (sh := sh) (ell p q + 1 + 1)) ρ
  -- the prefix view: `ε = 0`, `α ≡ 1`, `µ̃ = 1`, zero front messages
  have hεW : R00.eps W = 0 :=
    (R00.fch_viewOf _ ρ 1 (by omega)).trans (ce_maskSum (I02.roundKind_two _ _))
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
    refine Bool.eq_false_iff.mpr fun h => ?_
    rw [R00.chain_of_ne cs b verifier hlt.ne] at h
    obtain ⟨V1, hD, heq⟩ := (S02.claimAt_front W cs b x (ell p q) le_rfl).mp h
    cases (hD1 _ _).symm.trans hD
    rw [R00.frontSumAfter_full, hμW, hmW, hαW, frontRun_ones] at heq
    have hM : frontMaskOf sh.level0 q (ell p q) (fun _ _ => (0 : F)) = fun _ => 0 :=
      funext fun _ => msgCell_zero _ _
    simp only [R00.Qp, Qfront, hεW, hM, frontMask_zero, zero_mul, zero_add] at heq
    exact zero_ne_one heq
  -- the λ claim holds at `λ = 0`
  have hk : roundKind (ell p q) sh (ell p q + 1 + 2) = .commitW2 sh.n2 := I02.roundKind_commitW2 _ _
  obtain ⟨E, hE⟩ := field_equiv (F := F) (Or.inl ⟨_, hk⟩)
  have hev : R00.chain cs b verifier (ell p q + 1 + 2) x pf (ρ.snoc (E.symm 0)) = true := by
    rw [R00.chain_of_ne cs b verifier hlt2.ne]
    refine (R00.claimAt_of_kind _ cs b x hk).mpr ⟨fun _ _ => 0, fun _ => 0, hD1 _ _, ?_, ?_⟩
    · have hw : R00.W2w (R00.viewOf pf (ρ.snoc (E.symm 0))) = fun _ => 0 :=
        funext fun _ => cell_ce _ (by omega) _
      rw [R00.D2, hw, decSpec_zero b _ _ _ ((C06.codeAt_U_iff b sh).mpr hU2) 1]
      rfl
    · exact PhiLam_zero cs _ ((S02.fch_field pf ρ hE _).trans (E.apply_symm_apply 0))
        ((eps_eq (agree_full pf ρ (E.symm 0)) (by omega)).trans
          ((eps_eq (agree_prev pf ρ) (by omega)).symm.trans hεW)) _ _ _
  exact not_lt.mpr (hstep hlt x pf ρ hfalse) (prob_pos_of _ hev)

/-- **the frozen I06 target is FALSE at the zero ledger** whenever its premises `CodeHyps` and
`C07.DC` hold (any admissible shape, any constraint system, any verifier): `κ` is the V02.decl
SLOT, not a free universal. -/
theorem not_target_zero (P : Params F p q) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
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
`W2` code of length 7 / dimension 6 (`rad2 = 0`, identity rows); rounds
`τ, ε, λ, η, µ̃_0, switch, µ̃_1, γ, terminal`; the batched level-0 claim is false on a `W2` word
that is not a codeword. -/

section NonAdmissible
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- every code record of dimension `0` with no pads satisfies INJ, U (any radius) and PAD -/
theorem codeK0 (L : LevelCode F) (hK : L.K = 0) (hκ : L.padLen = 0) : L.Inj ∧ L.U ∧ L.PAD := by
  exact ⟨fun u v _ => funext fun i => absurd i.isLt (by omega),
    fun _ _ _ hne => absurd (funext₂ fun _ i => absurd i.isLt (by omega)) hne,
    fun _ _ _ _ _ => ⟨fun _ => 0, funext fun i => absurd i.isLt (by omega)⟩⟩

/-- the trivial CA count `|F|` -/
theorem CA_card (L : LevelCode F) (w : ℕ) : L.CA w (Fintype.card F) :=
  fun _ _ _ => Finset.card_le_univ _

/-- identity generator rows `gen x i = [x = i]` -/
def bId (F : Type) [Field F] : CodeFam F := fun _ _ x i => if x.val = i.val then 1 else 0

/-- the identity code of length `n ≥ K` with no pads and radius `0`: INJ, U, PAD -/
theorem codeId (L : LevelCode F) (hgen : ∀ x i, L.gen x i = if x.val = i.val then 1 else 0)
    (hKn : L.K < L.n) (hrad : L.rad = 0) (hκ : L.padLen = 0) : L.Inj ∧ L.U ∧ L.PAD := by
  obtain ⟨inj, unique⟩ := C02.LevelCodeFacts.systematic_unique L hgen hKn.le hrad
  exact ⟨inj, unique, fun _ _ _ _ _ => ⟨fun _ => 0, funext fun i => absurd i.isLt (by omega)⟩⟩

/-- the non-admissible shape -/
def shBad : Shape where
  levels := [⟨0, 0, 0, 0, 1, 2, 1⟩, ⟨0, 0, 0, 0, 1, 0, 1⟩]
  aux := ⟨0, 7, 0, 1⟩

theorem ell_zero : ell 0 0 = 0 := by simp [ell]

/-- `shBad` violates `LevelAdm` at its switch source level (`rad_0 = 2 ≥ 1 = n_0`), hence `Adm` -/
theorem not_levelAdm_shBad : ¬ LevelAdm shBad.level0 := by decide

theorem not_adm_shBad (p q : ℕ) : ¬ Adm p q shBad :=
  fun h => not_levelAdm_shBad (h.2.2.1 shBad.level0 (by simp [shBad, Shape.level0]))

/-- CA counts `|F|` everywhere -/
def caAll (F : Type) [Fintype F] : CACounts := fun _ _ => Fintype.card F

theorem codeHyps_shBad : CodeHyps (bId F) shBad (caAll F) (Fintype.card F) := by
  have haux := codeId (auxCode (bId F) shBad) (fun _ _ => rfl)
    (show shBad.K2 < (shBad.aux.n2 : ℕ) by decide) rfl rfl
  refine ⟨fun l hl => ?_, CA_card _ _, haux.1, haux.2.1, haux.2.2, CA_card _ _⟩
  simp only [shBad, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;>
    exact ⟨(codeK0 _ rfl rfl).1, (codeK0 _ rfl rfl).2.1, (codeK0 _ rfl rfl).2.2, nofun⟩

/-- the level-0 column decoder (dimension `0`: the empty message) -/
def decColBad (F : Type) [Field F] : ColDecoder F shBad.level0.n shBad.level0.K := fun _ => some 0

theorem dc_shBad : C07.DC (bId F) shBad.level0.n shBad.level0.K shBad.level0.rad (decColBad F) :=
  fun _ _ _ => congrArg some (funext fun i => absurd i.isLt (Nat.not_lt_zero _))

/-- the declared switch row of `shBad` (round 6) is negative: `(1 − 2)^1 + 1/|F|` -/
theorem declared_switch_neg (x : Fin 0 → F) :
    declaredLedger (caAll F) (Fintype.card F) 0 shBad 6 x < 0 := by
  have hk : roundKind (ell 0 0) shBad 6 = .switch 0 1 1 1 := by rw [ell_zero]; rfl
  have h2 : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hδ : (shBad.levelAt 0).δ = 2 := by simp [Shape.levelAt, shBad, LevelShape.δ]
  show kappaProfile (caAll F) (Fintype.card F) shBad (ell 0 0) (Fintype.card F)
    (roundKind (ell 0 0) shBad 6) < 0
  rw [hk]
  show (1 - (shBad.levelAt 0).δ) ^ 1 + 1 / (Fintype.card F : ℚ) < 0
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]

end NonAdmissible

section NonAdmissibleGF2

/-- **the free-shape statement is FALSE at the declared ledger** (Lean counterexample): over
`ZMod 2`, at the non-admissible shape `shBad` (the switch source level has `rad = 2 > 1 = n`), with
the frozen premises `CodeHyps` and `C07.DC` both TRUE, for EVERY constraint system and EVERY
verifier, the frozen `I06.Target` fails at the slot producers `C := R00.chain`,
`κ := declaredLedger`: the switch-round step (`n = 4`) would need `Pr ≤ −1/2`. -/
theorem not_target_declared_nonadm (cs : Zook.Char2.Capstone.Generic.ConstraintSystem (ZMod 2) 0 0)
    (verifier : QueryFn (ZMod 2) 0 0 shBad) :
    ¬ G06R2.I06.Target cs (bId (ZMod 2)) (decColBad (ZMod 2)) (R00.chain cs (bId (ZMod 2)) verifier)
      (declaredLedger (caAll (ZMod 2)) (Fintype.card (ZMod 2)) 0 shBad) (caAll (ZMod 2))
      (Fintype.card (ZMod 2)) := by
  intro h
  have hrounds : roundsOf 0 0 shBad = 9 := by simp only [roundsOf]; rw [ell_zero]; rfl
  have hlen3 : len 0 0 shBad 3 = 7 := by simp only [len]; rw [ell_zero]; rfl
  let pf : Seq (ProofString (fun _ => ZMod 2) (len 0 0 shBad)) (4 + 2) :=
    fun k i => if k.val = 2 ∧ i.val = 6 then 1 else 0
  let ρ : Seq (Rand (ZMod 2) 0 0 shBad) (4 + 1) := ceRho (ZMod 2) 0 0 shBad _
  let W := R00.viewOf (pf.take (4 + 1) (Nat.le_succ _)) ρ
  -- the `W2` word (round 3) is not a codeword of the radius-0 identity code: `D2 = none`
  have hD2 : R00.D2 W (bId (ZMod 2)) = none := by
    unfold R00.D2 decSpec
    rw [dite_eq_right]
    · rfl
    rintro ⟨v, hv, -⟩
    unfold Close disagreeRows at hv
    refine Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hv))
      (Finset.mem_univ ⟨6, by decide⟩) ⟨0, ?_⟩
    have henc : encInter (bId (ZMod 2)) shBad.aux.n2 shBad.K2 1 v ⟨6, by decide⟩ 0 = 0 := by
      show (∑ i : Fin 6, v 0 i * (if (6 : ℕ) = i.val then (1 : ZMod 2) else 0)) = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (by have := i.isLt; omega), mul_zero]
    have hW : R00.W2w W ⟨6, by decide⟩ = 1 := by
      simp [R00.W2w, ell_zero, W, R00.viewOf, IOPKnowledge.Folding.cellD, hlen3, pf, Seq.take]
    simp [henc, hW]
  have hfalse : R00.chain cs (bId (ZMod 2)) verifier (4 + 1) 0 (pf.take (4 + 1) (Nat.le_succ _)) ρ = false := by
    refine Bool.eq_false_iff.mpr fun hc => ?_
    rw [R00.chain_of_ne cs _ verifier (by rw [hrounds]; omega)] at hc
    have hk : roundKind (ell 0 0) shBad (4 + 1) = .stageSum 0 := by rw [ell_zero]; rfl
    simpa [hD2, R00.claimOfKind] using (R00.claimAt_of_kind W cs _ 0 hk).mp hc
  exact absurd (lt_of_le_of_lt ((h codeHyps_shBad dc_shBad).2 4 (by rw [hrounds]; omega) 0 pf ρ
    hfalse) (declared_switch_neg 0)) (not_lt.mpr (by unfold prob; positivity))

end NonAdmissibleGF2

end Zook.Char2.Capstone.I06
