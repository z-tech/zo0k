import Zook.Char2.Capstone.Work.R04
import Zook.Char2.Capstone.Work.R07
import Zook.Char2.Capstone.Work.C02

/-!
# P02 — honest algebraic-stage completeness of `B^sm[Σ]`

Task P02 ("Honest algebraic-stage completeness"), against the FROZEN
`Zook.Char2/Capstone/TargetsRev2.lean` (rev 5: `G06R2.P02.Target`, premises `Adm p q sh`, `UHyps b sh`).

**Result.** `target cs b verifier : G06R2.P02.Target cs b (P00.prover b cs) verifier
(R00.chain cs b verifier)` for EVERY verifier slot (the verifier enters `R00.chain` only at the
terminal round `k`, never at a P02 round), every characteristic-two field, constraint system,
code family and shape; `target_params` is the H00 instantiation `(idx.denote, P.code, P.shape)`.
For a satisfying `(x, w)`, all prover coins and ALL challenge sequences (zero challenges
included), the claim chain holds on the honest prefix at rounds `1 .. ℓ+4` (τ, ε, α_j, λ, η) and
at every fold round `(s, j)`, `1 ≤ j ≤ μ_s`.

Proof structure.
1. **Prefix agreement** (§1): `AgrC m V V'` / `AgrP m V V'` (challenges / cells of rounds `≤ m`)
   and congruence of every R00 verifier-state object (`eps`, `alpha`, `frontRun`, `pub`, `D1`,
   `D2`, `theta`, `kerAt`, `runAt`, `stageIn`) — each reads only the rounds it should.
2. **Prover causality** (§2): P00's messages of round `r` depend only on challenges `< r`.
3. **Honest view** (§3): the claim view `viewOf (Π_{≤r}) (ρ_{≤r})` is `(HV).trunc r`, where `HV`
   is the view of the full honest transcript; `HV`'s cell of round `i+1` is P00's `proverKind` on
   the challenge view `(chv ρ).trunc i`.
4. **Front end** (§4–5): `W1` decodes (U at level 0, C02) to the honest LAY-DP columns, whose
   `wpart`/`frontMaskOf` read back `w`/`m` (R07, `Level0Adm`); `C1leaf` from Sat (R01); ε, α_j by
   R03.sumQ + R04.front/frontRun_eq; λ: `Φ'(λ) = 0` (char 2, `R = Q(α)` by R04.front_terminal);
   η: R07.comp.
5. **Back end** (§6–7): the honest stage words are interleaved codewords of the folded honest
   columns (`foldsN_lin`), so `Close` holds at radius 0; the stage invariant
   `PS_{s,j}(v^{(s,j)}) = run_{s,j}` by induction on `j` (M01.stageStart, R04.fold) and on `s`
   (stage end via M01.maskCoeffEq, switch via the LAY-DP pairing `pair_placeNext`/
   `msgCell_placeNext` proved here from R07 under `StepAdm`).
6. **Transfer** (§8) of each claim from `HV` to the truncated view, and the target (§9).

No `sorry`, no `axiom`, no `native_decide`.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.P02

/-! ## 1. Prefix agreement of transcript views -/

section Agree
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- two views agree on the challenges of rounds `1..m` (and on `τ` when `0 < m`) -/
def AgrC (m : ℕ) (V V' : R00.TView F p q sh) : Prop :=
  (∀ r, 0 < r → r ≤ m → V.fch r = V'.fch r) ∧ (∀ r, 0 < r → r ≤ m → V.sw r = V'.sw r) ∧
    (0 < m → V.tau = V'.tau)

/-- two views agree on the cells of rounds `1..m` -/
def AgrP (m : ℕ) (V V' : R00.TView F p q sh) : Prop :=
  ∀ r, 0 < r → r ≤ m → V.cell r = V'.cell r

theorem AgrC.mono {m m' : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : m' ≤ m) :
    AgrC m' V V' :=
  ⟨fun r h0 hr => h.1 r h0 (hr.trans hm), fun r h0 hr => h.2.1 r h0 (hr.trans hm),
    fun h0 => h.2.2 (lt_of_lt_of_le h0 hm)⟩

theorem AgrP.mono {m m' : ℕ} {V V' : R00.TView F p q sh} (h : AgrP m V V') (hm : m' ≤ m) :
    AgrP m' V V' := fun r h0 hr => h r h0 (hr.trans hm)

theorem AgrC.symm {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') : AgrC m V' V :=
  ⟨fun r h0 hr => (h.1 r h0 hr).symm, fun r h0 hr => (h.2.1 r h0 hr).symm, fun h0 => (h.2.2 h0).symm⟩

theorem AgrP.symm {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrP m V V') : AgrP m V' V :=
  fun r h0 hr => (h r h0 hr).symm

theorem agrC_trunc (V : R00.TView F p q sh) (m : ℕ) : AgrC m (V.trunc m) V := by
  refine ⟨fun r h0 hr => ?_, fun r h0 hr => ?_, fun h0 => ?_⟩
  · simp [R00.TView.trunc, h0, hr]
  · funext t n; simp [R00.TView.trunc, h0, hr]
  · simp [R00.TView.trunc, h0]

theorem agrP_trunc (V : R00.TView F p q sh) (m : ℕ) : AgrP m (V.trunc m) V := by
  intro r h0 hr
  funext i; simp [R00.TView.trunc, h0, hr]

/-! ### Front objects -/

theorem eps_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : 2 ≤ m) :
    R00.eps V = R00.eps V' := h.1 2 (by norm_num) hm

theorem alpha_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (i : Fin (ell p q))
    (hi : i.val + 3 ≤ m) : R00.alpha V i = R00.alpha V' i := h.1 _ (by omega) hi

theorem alpha_eq {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    R00.alpha V = R00.alpha V' := funext fun i => alpha_congr h i (by have := i.isLt; omega)

theorem tau_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : 1 ≤ m) :
    V.tau = V'.tau := h.2.2 hm

theorem muT_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrP m V V') (hm : 2 ≤ m) :
    R00.muT V = R00.muT V' := by
  simp only [R00.muT, h 2 (by norm_num) hm]

theorem fmsg_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrP m V V') (i : Fin (ell p q))
    (hi : i.val + 3 ≤ m) : R00.fmsg V i = R00.fmsg V' i := by
  simp only [R00.fmsg, h (i.val + 3) (by omega) hi]

omit [Fintype F] [DecidableEq F] in
theorem frontRun_congr {ℓ : ℕ} (μt : F) (msgs msgs' : Fin ℓ → FrontMsg F) (α α' : Fin ℓ → F) :
    ∀ j, (∀ i : Fin ℓ, i.val < j → msgs i = msgs' i ∧ α i = α' i) →
      frontRun μt msgs α j = frontRun μt msgs' α' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    simp only [frontRun]
    split
    · rename_i hj
      rw [ih (fun i hi => h i (by omega)), (h ⟨j, hj⟩ (by simp)).1, (h ⟨j, hj⟩ (by simp)).2]
    · exact ih (fun i hi => h i (by omega))

theorem run_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (j : ℕ) (hj : j + 2 ≤ m) :
    frontRun (R00.muT V) (R00.fmsg V) (R00.alpha V) j =
      frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') j := by
  rw [muT_congr hp (by omega)]
  exact frontRun_congr _ _ _ _ _ j fun i hi =>
    ⟨fmsg_congr hp i (by omega), alpha_congr hc i (by omega)⟩

theorem pub_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (hm : ell p q + 4 ≤ m) (x : Fin p → F) : R00.pub V x = R00.pub V' x := by
  simp only [R00.pub]
  rw [run_congr hc hp (ell p q) (by omega), tau_congr hc (by omega), eps_congr hc (by omega),
    alpha_eq hc (by omega),
    hc.1 (ell p q + 3) (by omega) (by omega), hc.1 (ell p q + 4) (by omega) hm,
    hp (ell p q + 4) (by omega) hm]

theorem D1_congr {m : ℕ} {V V' : R00.TView F p q sh} (hp : AgrP m V V') (hm : 1 ≤ m)
    (b : CodeFam F) : R00.D1 V b = R00.D1 V' b := by
  have : R00.W1w V = R00.W1w V' := by
    funext y c; simp only [R00.W1w, hp 1 (by norm_num) hm]
  simp only [R00.D1, this]

theorem D2_congr {m : ℕ} {V V' : R00.TView F p q sh} (hp : AgrP m V V') (hm : ell p q + 3 ≤ m)
    (b : CodeFam F) : R00.D2 V b = R00.D2 V' b := by
  have : R00.W2w V = R00.W2w V' := by
    funext y; simp only [R00.W2w, hp (ell p q + 3) (by omega) hm]
  simp only [R00.D2, this]

/-! ### Stage objects -/

theorem stageBase_ge (ℓ : ℕ) (sh : Shape) (s : ℕ) : ℓ + 4 ≤ stageBase ℓ sh s := by
  rw [I02.stageBase_eq]; omega

theorem stageBase_mono (ℓ : ℕ) (sh : Shape) {a b : ℕ} (h : a ≤ b) :
    stageBase ℓ sh a ≤ stageBase ℓ sh b := by
  rw [I02.stageBase_eq, I02.stageBase_eq]
  have := I02.pre_mono sh.levels a b h
  omega

theorem theta_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) : R00.theta V s j = R00.theta V' s j := by
  have := stageBase_ge (ell p q) sh s
  exact h.1 _ (by unfold foldIdx; omega) hj

omit [Fintype F] [DecidableEq F] in
theorem foldsN_congr {W : Type} [Add W] [SMul F W] (μ : ℕ) (θ θ' : ℕ → F) (g : ℕ → W) :
    ∀ j, (∀ i, 1 ≤ i → i ≤ j → θ i = θ' i) → R00.foldsN μ θ j g = R00.foldsN μ θ' j g := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    simp only [R00.foldsN]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (j + 1) (by omega) le_rfl]

/-- the thetas of stage `s` up to fold `j` agree -/
theorem thetas_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) :
    ∀ i, 1 ≤ i → i ≤ j → R00.theta V s i = R00.theta V' s i := by
  intro i _ hi
  exact theta_congr h s i (by unfold foldIdx at hj ⊢; omega)

theorem foldMsg_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrP m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) : R00.foldMsg V s j = R00.foldMsg V' s j := by
  have := stageBase_ge (ell p q) sh s
  simp only [R00.foldMsg, h _ (by unfold foldIdx; omega) hj]

theorem runAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (st : R00.StageIn F sh.K2) (s : ℕ) :
    ∀ j, foldIdx (ell p q) sh s j ≤ m → R00.runAt V st s j = R00.runAt V' st s j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [R00.runAt]
    rw [ih (by unfold foldIdx at hj ⊢; omega), foldMsg_congr hp s (j + 1) hj,
      theta_congr hc s (j + 1) hj]

theorem sigma1_congr (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (P P' : FrontPub F p (ell p q)) (hτ : P.τ = P'.τ) (hε : P.ε = P'.ε) (hα : P.α = P'.α)
    (hl : P.lam = P'.lam) (hη : P.η = P'.η) (l : LevelShape) :
    sigma1 cs P l = sigma1 cs P' l := by
  unfold sigma1; congr 1; funext i; simp only [sigma1Msg, hτ, hε, hα, hl, hη]

theorem sigma2Init_congr (P P' : FrontPub F p (ell p q)) (hτ : P.τ = P'.τ) (hε : P.ε = P'.ε)
    (hα : P.α = P'.α) (hl : P.lam = P'.lam) (hη : P.η = P'.η) (sh : Shape) :
    sigma2Init P sh = sigma2Init P' sh := by
  funext i; simp only [sigma2Init, hτ, hε, hα, hl, hη]

theorem kEnd_congr {V V' : R00.TView F p q sh} {st st' : R00.StageIn F sh.K2} (l : LevelShape) (s : ℕ)
    (hθ : ∀ i, 1 ≤ i → i ≤ (sh.levelAt s).μ → R00.theta V s i = R00.theta V' s i)
    (hk : st.ker = st'.ker) : R00.kEnd V st l s = R00.kEnd V' st' l s := by
  funext i
  simp only [R00.kEnd, R00.kerAt, hk]
  rw [foldsN_congr _ _ _ _ _ hθ]

/-- the stage-`s` kernel and `σ2` read only the challenges of rounds `≤ stageBase s` -/
theorem stageIn_kerσ_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V')
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F) :
    ∀ s, s < sh.S → stageBase (ell p q) sh s ≤ m →
      (R00.stageIn V cs b x s).ker = (R00.stageIn V' cs b x s).ker ∧
        (R00.stageIn V cs b x s).σ2 = (R00.stageIn V' cs b x s).σ2 := by
  intro s
  induction s with
  | zero =>
    intro _ hm
    have hm' : ell p q + 4 ≤ m := by simpa [stageBase] using hm
    have hτ := tau_congr hc (by omega)
    have hε := eps_congr hc (by omega)
    have hα := alpha_eq hc (by omega)
    have hl := hc.1 (ell p q + 3) (by omega) (by omega)
    have hη := hc.1 (ell p q + 4) (by omega) hm'
    simp only [R00.stageIn, R00.start0]
    exact ⟨by rw [sigma1_congr cs (R00.pub V x) (R00.pub V' x) hτ hε hα hl hη],
      sigma2Init_congr (R00.pub V x) (R00.pub V' x) hτ hε hα hl hη sh⟩
  | succ s ih =>
    intro hs hm
    have hsucc := R00.stageBase_succ (ell p q) sh s (by omega)
    obtain ⟨hk, hσ⟩ := ih (by omega) (by omega)
    have hθ : ∀ i, 1 ≤ i → i ≤ (sh.levelAt s).μ → R00.theta V s i = R00.theta V' s i :=
      thetas_congr hc s (sh.levelAt s).μ (by unfold foldIdx; omega)
    have hsw : V.sw (switchIdx (ell p q) sh s) = V'.sw (switchIdx (ell p q) sh s) :=
      hc.2.1 _ (by have := stageBase_ge (ell p q) sh s; unfold switchIdx; omega)
        (by unfold switchIdx; omega)
    have hkE : ∀ l, R00.kEnd V (R00.stageIn V cs b x s) l s = R00.kEnd V' (R00.stageIn V' cs b x s) l s :=
      fun l => kEnd_congr l s hθ hk
    have hvec : R00.thetaVec V s = R00.thetaVec V' s := by
      funext i; exact hθ (i.val + 1) (by omega) (by have := i.isLt; omega)
    refine ⟨?_, ?_⟩
    · simp only [R00.stageIn, R00.switchStep, R00.swChal, hkE, hsw]
    · simp only [R00.stageIn, R00.switchStep, R00.σ2End, hσ, hvec]

/-- the full stage input (kernel, word, `σ2`, running claim) reads only rounds `≤ stageBase s` -/
theorem stageIn_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F) :
    ∀ s, s < sh.S → stageBase (ell p q) sh s ≤ m →
      R00.stageIn V cs b x s = R00.stageIn V' cs b x s := by
  intro s
  induction s with
  | zero =>
    intro _ hm
    have hm' : ell p q + 4 ≤ m := by simpa [stageBase] using hm
    simp only [R00.stageIn, R00.start0, pub_congr hc hp hm' x, hp 1 (by norm_num) (by omega)]
  | succ s ih =>
    intro hs hm
    have hsucc := R00.stageBase_succ (ell p q) sh s (by omega)
    have hst := ih (by omega) (by omega)
    have hθ : ∀ i, 1 ≤ i → i ≤ (sh.levelAt s).μ → R00.theta V s i = R00.theta V' s i :=
      thetas_congr hc s (sh.levelAt s).μ (by unfold foldIdx; omega)
    have hb := stageBase_ge (ell p q) sh s
    have hsw : V.sw (switchIdx (ell p q) sh s) = V'.sw (switchIdx (ell p q) sh s) :=
      hc.2.1 _ (by unfold switchIdx; omega) (by unfold switchIdx; omega)
    have hcell : V.cell (switchIdx (ell p q) sh s) = V'.cell (switchIdx (ell p q) sh s) :=
      hp _ (by unfold switchIdx; omega) (by unfold switchIdx; omega)
    have hvec : R00.thetaVec V s = R00.thetaVec V' s := by
      funext i; exact hθ (i.val + 1) (by omega) (by have := i.isLt; omega)
    have hrun : R00.runEnd V (R00.stageIn V' cs b x s) s = R00.runEnd V' (R00.stageIn V' cs b x s) s :=
      runAt_congr hc hp _ s _ (by unfold foldIdx; omega)
    simp only [R00.stageIn, hst]
    simp only [R00.switchStep, R00.swChal, R00.FEnd, R00.wordAt, R00.σ2End,
      hsw, hcell, hvec, foldsN_congr _ _ _ _ _ hθ, hrun]
    rw [kEnd_congr (st := R00.stageIn V' cs b x s) (st' := R00.stageIn V' cs b x s) _ s hθ rfl]

end Agree

/-! ## 2. The honest prover reads only earlier challenges (prover-side congruence) -/

section ProverCongr
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
  (w : Fin q → F) (c : Coins F p q sh)

theorem frontMsgAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (j : ℕ)
    (hm : j + 2 ≤ m) : P00.frontMsgAt w c V cs x j = P00.frontMsgAt w c V' cs x j := by
  unfold P00.frontMsgAt
  rw [eps_congr h (by omega), tau_congr h (by omega)]
  exact P00.frontMsgOf_congr _ _ _ _ _ _ _ fun i hi => alpha_congr h i (by omega)

theorem f2H_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    P00.f2H w c V cs x = P00.f2H w c V' cs x := by
  simp only [P00.f2H, P00.aAt, P00.bAt, alpha_eq h hm]

theorem aAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    P00.aAt w V cs x = P00.aAt w V' cs x := by
  simp only [P00.aAt, alpha_eq h hm]

theorem bAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    P00.bAt w V cs x = P00.bAt w V' cs x := by
  simp only [P00.bAt, alpha_eq h hm]

theorem colsAt_congr {V V' : R00.TView F p q sh} :
    ∀ s, (∀ s', s' < s → ∀ i, 1 ≤ i → i ≤ (sh.levelAt s').μ → R00.theta V s' i = R00.theta V' s' i) →
      P00.colsAt w c V s = P00.colsAt w c V' s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro h
    simp only [P00.colsAt]
    rw [ih (fun s' hs' => h s' (by omega)), foldsN_congr _ _ _ _ _ (h s (by omega))]

/-- the thetas of every stage `< s` are read by round `stageBase s − 1` -/
theorem thetas_before {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s : ℕ) (hs : s ≤ sh.S)
    (hm : stageBase (ell p q) sh s ≤ m + 1) :
    ∀ s', s' < s → ∀ i, 1 ≤ i → i ≤ (sh.levelAt s').μ → R00.theta V s' i = R00.theta V' s' i := by
  intro s' hs' i h1 hi
  have e := R00.stageBase_succ (ell p q) sh s' (by omega)
  have mo := stageBase_mono (ell p q) sh (show s' + 1 ≤ s by omega)
  exact theta_congr h s' i (by unfold foldIdx; omega)

theorem colsAt_congr_m {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s : ℕ) (hs : s ≤ sh.S)
    (hm : stageBase (ell p q) sh s ≤ m + 1) : P00.colsAt w c V s = P00.colsAt w c V' s :=
  colsAt_congr w c s (thetas_before h s hs hm)

theorem foldMsgAt_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hs : s < sh.S) (hj : 1 ≤ j) (hm : foldIdx (ell p q) sh s j ≤ m + 1) :
    P00.foldMsgAt w c V b cs x s j = P00.foldMsgAt w c V' b cs x s j := by
  have hb : stageBase (ell p q) sh s ≤ m := by unfold foldIdx at hm; omega
  unfold P00.foldMsgAt
  have hk := (stageIn_kerσ_congr h cs b x s hs hb).1
  have hθ : ∀ i, 1 ≤ i → i ≤ j - 1 → R00.theta V s i = R00.theta V' s i :=
    thetas_congr h s (j - 1) (by unfold foldIdx at hm ⊢; omega)
  simp only [R00.kerAt, hk, colsAt_congr_m w c h s (by omega) (by omega),
    foldsN_congr _ _ _ _ _ hθ]

theorem oracleCols_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s : ℕ)
    (hs : s + 1 < sh.S) (hm : switchIdx (ell p q) sh s ≤ m + 1) :
    P00.oracleCols w c V (s + 1) = P00.oracleCols w c V' (s + 1) := by
  have e := R00.stageBase_succ (ell p q) sh s (by omega)
  unfold P00.oracleCols
  rw [colsAt_congr_m w c h (s + 1) (by omega) (by unfold switchIdx at hm; omega)]

end ProverCongr

/-! ## 3. The honest transcript view -/

section HonestView
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

/-- the full honest transcript -/
abbrev hpf : Proofs F p q sh := (mkIOP (P00.prover b cs) verifier).honest x w c ρ

/-- the view of the full honest transcript -/
abbrev HV : R00.TView F p q sh := R00.viewOf (hpf b cs verifier x w c ρ) ρ

/-- the full challenge view (what the prover sees after the last round) -/
abbrev GV : R00.TView F p q sh := P00.chv ρ

theorem agrC_HG (m : ℕ) : AgrC m (HV b cs verifier x w c ρ) (GV ρ) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem agrC_trunc_G (i : ℕ) : AgrC i ((GV ρ).trunc i) (GV ρ) := agrC_trunc _ i

theorem honest_cell (i pos : ℕ) (hi : i + 1 ≤ roundsOf p q sh) (hpos : pos < len p q sh (i + 1)) :
    (HV b cs verifier x w c ρ).cell (i + 1) pos =
      P00.proverKind b cs x w c ((GV ρ).trunc i) (roundKind (ell p q) sh (i + 1)) pos := by
  have h1 : 0 < i + 1 ∧ i + 1 ≤ roundsOf p q sh := ⟨Nat.succ_pos i, hi⟩
  simp only [HV, R00.viewOf, h1, and_self, ↓reduceDIte, R00.cellD]
  rw [dite_eq_left_of_eq_true (eq_true (by simpa using hpos))]
  change P00.prover b cs x w c i (ρ.take i (by omega)) ⟨pos, by simpa using hpos⟩ = _
  simp only [P00.prover]
  rw [P00.chv_take]

theorem rounds_ge (hne : sh.levels ≠ []) : ell p q + 6 ≤ roundsOf p q sh := by
  unfold roundsOf
  rw [length_schedule (ell p q) sh hne]
  have : 1 ≤ sh.S := by
    unfold Shape.S; cases h : sh.levels with
    | nil => exact absurd h hne
    | cons _ _ => simp
  omega

theorem honest_cell' (r pos : ℕ) (h0 : 0 < r) (hr : r ≤ roundsOf p q sh) (hpos : pos < len p q sh r) :
    (HV b cs verifier x w c ρ).cell r pos =
      P00.proverKind b cs x w c ((GV ρ).trunc (r - 1)) (roundKind (ell p q) sh r) pos := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  exact honest_cell b cs verifier x w c ρ i pos hr hpos

end HonestView

/-! ## 4. Honest front end: `W1`, `τ`, `ε`, `α_j` -/

section HonestFront
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

theorem levels_ne (hL0 : Level0Adm (N1 p q) sh.level0) : sh.levels ≠ [] := by
  intro h
  have e : sh.level0 = default := by simp [Shape.level0, h]
  unfold Level0Adm at hL0
  rw [e] at hL0
  have h1 : (default : LevelShape).body = 0 := rfl
  have h2 : (default : LevelShape).carried = 0 := rfl
  rw [h1, h2] at hL0
  unfold N1 at hL0
  omega

theorem level0_mem (hL0 : Level0Adm (N1 p q) sh.level0) : sh.level0 ∈ sh.levels := by
  have hne := levels_ne hL0
  unfold Shape.level0
  cases h : sh.levels with
  | nil => exact absurd h hne
  | cons a t => simp

theorem close_self (C : CodeFam F) (n : ℕ+) (K m rad : ℕ) (v : Fin m → Fin K → F) :
    Close C n K m rad v (encInter C n K m v) := by
  unfold Close disagreeRows; simp

theorem W1w_H : R00.W1w (HV b cs verifier x w c ρ) =
    encInter b sh.level0.n sh.level0.K sh.level0.m (P00.w1Cols w c) := by
  funext y col
  have hlt : y.val * sh.level0.m + col.val < len p q sh 1 := by
    rw [len_one]; nlinarith [y.isLt, col.isLt]
  simp only [R00.W1w]
  rw [honest_cell' b cs verifier x w c ρ 1 _ (by norm_num) (roundsOf_pos p q sh) hlt, roundKind_one]
  simp only [P00.proverKind]
  rw [show y.val * sh.level0.m + col.val = col.val + sh.level0.m * y.val by ring, P00.wordCell_flat]

theorem D1_H (hL0 : Level0Adm (N1 p q) sh.level0) (hU : UHyps b sh) :
    R00.D1 (HV b cs verifier x w c ρ) b = some (P00.w1Cols w c) := by
  unfold R00.D1
  rw [W1w_H]
  exact (C02.decSpecOfU b _ _ _ (hU.1 _ (level0_mem hL0)) _ _).1 _ (close_self _ _ _ _ _ _)

theorem wpart_w1 (hL0 : Level0Adm (N1 p q) sh.level0) : wpart sh.level0 q (P00.w1Cols w c) = w := by
  funext i
  unfold Level0Adm at hL0
  simp only [wpart, P00.w1Cols]
  rw [R07.msgCell_placeLevel0' _ _ _ _ (lt_of_lt_of_le (by unfold N1; omega) hL0)]
  simp [R07.msg1Of, i.isLt]

theorem fmask_w1 (hL0 : Level0Adm (N1 p q) sh.level0) :
    frontMaskOf sh.level0 q (ell p q) (P00.w1Cols w c) = c.1 := by
  funext i
  have hi := i.isLt
  unfold Level0Adm at hL0
  simp only [frontMaskOf, P00.w1Cols]
  rw [R07.msgCell_placeLevel0' _ _ _ _ (lt_of_lt_of_le (by unfold N1; omega) hL0)]
  simp [R07.msg1Of, coin, hi]

theorem C1leaf_of_sat (hsat : cs.Sat x w) (τ : Fin (ell p q) → F) : C1leaf cs x w τ := by
  unfold C1leaf; rw [(R01.satIff cs x w).1 hsat]; exact (MvPolynomial.eval τ).map_zero

theorem hres_of_sat (hsat : cs.Sat x w) (τ : Fin (ell p q) → F) :
    mleEval (fun bb => rowTable cs x w .A bb * rowTable cs x w .B bb + rowTable cs x w .C bb) τ = 0 :=
  (R01.C1leaf_iff_mle_charTwo cs x w τ).1 (C1leaf_of_sat cs x w hsat τ)

theorem Qp_H (hL0 : Level0Adm (N1 p q) sh.level0) (V : R00.TView F p q sh) :
    R00.Qp V cs x (P00.w1Cols w c) =
      Qfront (ell p q) (R00.eps V) V.tau (rowTable cs x w .A) (rowTable cs x w .B)
        (rowTable cs x w .C) c.1 := by
  unfold R00.Qp; rw [wpart_w1 w c hL0, fmask_w1 w c hL0]

theorem muT_H (hne : sh.levels ≠ []) : R00.muT (HV b cs verifier x w c ρ) = frontObsMu (ell p q) c.1 := by
  have hk := rounds_ge (p := p) (q := q) hne
  have hlen : 0 < len p q sh 2 := by simp [len, I02.roundKind_two, RoundKind.cells]
  simp only [R00.muT]
  rw [honest_cell' b cs verifier x w c ρ 2 0 (by norm_num) (by omega) hlen, I02.roundKind_two]
  rfl

theorem fmsg_H (hne : sh.levels ≠ []) :
    R00.fmsg (HV b cs verifier x w c ρ) =
      P00.frontMsgsFn (ell p q) (R00.eps (GV ρ)) (GV ρ).tau (rowTable cs x w .A) (rowTable cs x w .B)
        (rowTable cs x w .C) c.1 (R00.alpha (GV ρ)) := by
  have hk := rounds_ge (p := p) (q := q) hne
  funext i
  have hi := i.isLt
  have hkind : roundKind (ell p q) sh (i.val + 3) = .front (i.val + 1) := by
    rw [show i.val + 3 = 2 + (i.val + 1) by omega]
    exact I02.roundKind_front (ell p q) sh (by omega) (by omega)
  have hcell : ∀ pos, pos < 3 → (HV b cs verifier x w c ρ).cell (i.val + 3) pos =
      P00.proverKind b cs x w c (GV ρ) (.front (i.val + 1)) pos := by
    intro pos hpos
    have hlen : pos < len p q sh (i.val + 3) := by simp [len, hkind, RoundKind.cells, hpos]
    rw [honest_cell' b cs verifier x w c ρ _ pos (by omega) (by omega) hlen, hkind]
    simp only [P00.proverKind, Nat.add_sub_cancel]
    rw [frontMsgAt_congr cs x w c (agrC_trunc_G ρ (i.val + 3 - 1)) i.val (by omega)]
  simp only [R00.fmsg, hcell 0 (by norm_num), hcell 1 (by norm_num), hcell 2 (by norm_num)]
  simp only [P00.proverKind, Nat.add_sub_cancel, P00.frontMsgsFn, P00.frontMsgAt]
  simp

theorem frontClaim_H (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q)
    (j : ℕ) (hj : j ≤ ell p q) :
    frontSumAfter (R00.Qp (HV b cs verifier x w c ρ) cs x (P00.w1Cols w c))
        (R00.alpha (HV b cs verifier x w c ρ)) j =
      frontRun (R00.muT (HV b cs verifier x w c ρ)) (R00.fmsg (HV b cs verifier x w c ρ))
        (R00.alpha (HV b cs verifier x w c ρ)) j := by
  have hne := levels_ne hL0
  rw [muT_H b cs verifier x w c ρ hne, fmsg_H b cs verifier x w c ρ hne, Qp_H cs x w c hL0]
  have h0 : frontObsMu (ell p q) c.1 =
      frontSumAfter (Qfront (ell p q) (R00.eps (GV ρ)) (GV ρ).tau (rowTable cs x w .A)
        (rowTable cs x w .B) (rowTable cs x w .C) c.1) (R00.alpha (GV ρ)) 0 := by
    rw [R03.sumQ (ell p q) hℓ, hres_of_sat cs x w hsat, mul_zero, zero_add]
  rw [h0]
  exact (R04.frontRun_eq (R04.front _ _ _ _ _ _ _) _ j hj).symm

theorem R_H (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    frontRun (R00.muT (HV b cs verifier x w c ρ)) (R00.fmsg (HV b cs verifier x w c ρ))
        (R00.alpha (HV b cs verifier x w c ρ)) (ell p q) =
      Qfront (ell p q) (R00.eps (GV ρ)) (GV ρ).tau (rowTable cs x w .A) (rowTable cs x w .B)
        (rowTable cs x w .C) c.1 (R00.alpha (GV ρ)) := by
  rw [← frontClaim_H b cs verifier x w c ρ hL0 hsat hℓ (ell p q) le_rfl, Qp_H cs x w c hL0,
    R00.frontSumAfter_full]
  rfl

end HonestFront

/-! ## 5. Honest `W2`, `λ` and `η` rounds -/

section HonestMid
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

theorem W2w_H (hne : sh.levels ≠ []) :
    R00.W2w (HV b cs verifier x w c ρ) = enc b sh.aux.n2 sh.K2 (P00.f2H w c (GV ρ) cs x) := by
  have hk := rounds_ge (p := p) (q := q) hne
  funext y
  have hkind := I02.roundKind_commitW2 (ell p q) sh
  have hlen : y.val < len p q sh (ell p q + 3) := by
    simp [len, hkind, RoundKind.cells, Shape.n2]
  simp only [R00.W2w]
  rw [honest_cell' b cs verifier x w c ρ _ _ (by omega) (by omega) hlen, hkind]
  simp only [P00.proverKind, y.isLt, ↓reduceDIte]
  rw [f2H_congr cs x w c (agrC_trunc_G ρ (ell p q + 3 - 1)) (by omega)]

theorem D2_H (hne : sh.levels ≠ []) (hU : UHyps b sh) :
    R00.D2 (HV b cs verifier x w c ρ) b = some (P00.f2H w c (GV ρ) cs x) := by
  unfold R00.D2
  rw [W2w_H b cs verifier x w c ρ hne]
  have hd := (C02.decSpecOfU b sh.aux.n2 sh.K2 sh.aux.rad2 hU.2 1
    (fun y _ => enc b sh.aux.n2 sh.K2 (P00.f2H w c (GV ρ) cs x) y)).1
      (fun _ => P00.f2H w c (GV ρ) cs x) (close_self b _ _ _ _ _)
  rw [hd]
  rfl

/-- `Φ'(λ) = 0` for the honest aux cells when `R = Q(α)` (characteristic two) -/
theorem phi_zero (P : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (ρ1 ρ2 : F)
    (hR : P.R = Qfront (ell p q) P.ε P.τ (rowTable cs P.x w .A) (rowTable cs P.x w .B)
      (rowTable cs P.x w .C) M P.α) :
    PhiLam cs P w M (ρ1, ρ2, ρ1 * ρ2, ρ1 * zB cs P w + ρ2 * zA cs P w) = 0 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  unfold PhiLam zA zB zC
  rw [hR]
  unfold Qfront
  linear_combination (P.lam ^ 2 * (P.ε * eqPoly P.τ P.α * (mleEval (rowTable cs P.x w .A) P.α *
      mleEval (rowTable cs P.x w .B) P.α + mleEval (rowTable cs P.x w .C) P.α) +
      frontMask (ell p q) M P.α) + P.ε * eqPoly P.τ P.α * P.lam *
      (ρ1 * mleEval (rowTable cs P.x w .B) P.α + ρ2 * mleEval (rowTable cs P.x w .A) P.α) +
      P.ε * eqPoly P.τ P.α * (ρ1 * ρ2)) * h2

theorem auxOf_f2H (V : R00.TView F p q sh) :
    auxOf sh (P00.f2H w c V cs x) =
      (c.2.1.1, c.2.1.2, c.2.1.1 * c.2.1.2, c.2.1.1 * P00.bAt w V cs x + c.2.1.2 * P00.aAt w V cs x) := by
  rw [P00.f2H, P00.auxOf_f2Of]

theorem claimW2_H (hL0 : Level0Adm (N1 p q) sh.level0) (hU : UHyps b sh) (hsat : cs.Sat x w)
    (hℓ : 1 ≤ ell p q) :
    ∃ V1 f2, R00.D1 (HV b cs verifier x w c ρ) b = some V1 ∧
      R00.D2 (HV b cs verifier x w c ρ) b = some f2 ∧
      PhiLam cs (R00.pub (HV b cs verifier x w c ρ) x) (wpart sh.level0 q V1)
        (frontMaskOf sh.level0 q (ell p q) V1) (auxOf sh f2) = 0 := by
  have hne := levels_ne hL0
  refine ⟨P00.w1Cols w c, P00.f2H w c (GV ρ) cs x, D1_H b cs verifier x w c ρ hL0 hU,
    D2_H b cs verifier x w c ρ hne hU, ?_⟩
  rw [wpart_w1 w c hL0, fmask_w1 w c hL0, auxOf_f2H]
  exact phi_zero cs _ w c.1 _ _ (R_H b cs verifier x w c ρ hL0 hsat hℓ)

theorem gadget_cell (hne : sh.levels ≠ []) (pos : ℕ) (hpos : pos < 2) :
    (HV b cs verifier x w c ρ).cell (ell p q + 4) pos =
      P00.proverKind b cs x w c (GV ρ) .gadget pos := by
  have hk := rounds_ge (p := p) (q := q) hne
  have hkind := I02.roundKind_gadget (ell p q) sh
  have hlen : pos < len p q sh (ell p q + 4) := by simp [len, hkind, RoundKind.cells, hpos]
  rw [honest_cell' b cs verifier x w c ρ _ _ (by omega) (by omega) hlen, hkind]
  have ht := agrC_trunc_G ρ (ell p q + 4 - 1)
  simp only [P00.proverKind]
  rw [aAt_congr cs x w ht (by omega), bAt_congr cs x w ht (by omega),
    ht.1 (ell p q + 3) (by omega) (by omega)]

theorem eta_eq_H (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    (∑ c₀, ∑ i, P00.w1Cols w c c₀ i * sigma1 cs (R00.pub (HV b cs verifier x w c ρ) x) sh.level0 c₀ i) +
      (∑ i, P00.f2H w c (GV ρ) cs x i * sigma2Init (R00.pub (HV b cs verifier x w c ρ) x) sh i) =
      muBatch cs (R00.pub (HV b cs verifier x w c ρ) x) := by
  have hne := levels_ne hL0
  have hT : (R00.pub (HV b cs verifier x w c ρ) x).T =
      (auxOf sh (P00.f2H w c (GV ρ) cs x)).1 +
        (R00.pub (HV b cs verifier x w c ρ) x).lam * zA cs (R00.pub (HV b cs verifier x w c ρ) x) w := by
    show (HV b cs verifier x w c ρ).cell (ell p q + 4) 0 = _
    rw [gadget_cell b cs verifier x w c ρ hne 0 (by norm_num), auxOf_f2H]
    rfl
  have hU' : (R00.pub (HV b cs verifier x w c ρ) x).U =
      (auxOf sh (P00.f2H w c (GV ρ) cs x)).2.1 +
        (R00.pub (HV b cs verifier x w c ρ) x).lam * zB cs (R00.pub (HV b cs verifier x w c ρ) x) w := by
    show (HV b cs verifier x w c ρ).cell (ell p q + 4) 1 = _
    rw [gadget_cell b cs verifier x w c ρ hne 1 (by norm_num), auxOf_f2H]
    rfl
  exact R07.comp_holds cs sh hL0 (R00.pub (HV b cs verifier x w c ρ) x) w c.1 (P00.padsL0 c)
    (P00.f2H w c (GV ρ) cs x) (by rw [auxOf_f2H]) (by rw [auxOf_f2H]; rfl) hT hU'
    (R_H b cs verifier x w c ρ hL0 hsat hℓ)

theorem claimEta_H (hL0 : Level0Adm (N1 p q) sh.level0) (hU : UHyps b sh) (hsat : cs.Sat x w)
    (hℓ : 1 ≤ ell p q) :
    ∃ V1 f2, R00.D1 (HV b cs verifier x w c ρ) b = some V1 ∧
      R00.D2 (HV b cs verifier x w c ρ) b = some f2 ∧
      (∑ c₀, ∑ i, V1 c₀ i * sigma1 cs (R00.pub (HV b cs verifier x w c ρ) x) sh.level0 c₀ i) +
        (∑ i, f2 i * sigma2Init (R00.pub (HV b cs verifier x w c ρ) x) sh i) =
        muBatch cs (R00.pub (HV b cs verifier x w c ρ) x) :=
  ⟨P00.w1Cols w c, P00.f2H w c (GV ρ) cs x, D1_H b cs verifier x w c ρ hL0 hU,
    D2_H b cs verifier x w c ρ (levels_ne hL0) hU, eta_eq_H b cs verifier x w c ρ hL0 hsat hℓ⟩

end HonestMid

/-! ## 6. Layout, index and fold-linearity facts for the back end -/

section BackFacts
variable {F : Type} [Field F]

theorem placeNext_eq_placeLevel0 (l l' : LevelShape) (h : StepAdm l l') (v : Fin l.K → F)
    (pads : Fin l'.m → Fin l'.κ → F) : placeNext l l' v pads = placeLevel0 l' (vecD v) pads := by
  funext col
  unfold placeNext placeLevel0
  rw [h.1]

theorem K_le_step (l l' : LevelShape) (h : StepAdm l l') : l.K ≤ l'.m * (l'.body + l'.carried) := by
  have h1 := h.1
  have h2 := h.2
  unfold LevelShape.K
  rw [Nat.mul_add]
  omega

/-- LAY-DP read-back of the next level (C09.placeNextInv, proved here from R07) -/
theorem msgCell_placeNext (l l' : LevelShape) (h : StepAdm l l') (v : Fin l.K → F)
    (pads : Fin l'.m → Fin l'.κ → F) (i : Fin l.K) : msgCell l' (placeNext l l' v pads) i = v i := by
  rw [placeNext_eq_placeLevel0 l l' h,
    R07.msgCell_placeLevel0' _ _ _ _ (lt_of_lt_of_le i.isLt (K_le_step l l' h))]
  simp [vecD, i.isLt]

/-- LAY-DP pairing at the next level (C09.pairNext, proved here from R07) -/
theorem pair_placeNext (l l' : LevelShape) (h : StepAdm l l') (A : Fin l'.m → Fin l'.K → F)
    (k : Fin l.K → F) :
    (∑ c, ∑ i, A c i * placeNext l l' k (fun _ _ => 0) c i) = ∑ i : Fin l.K, msgCell l' A i * k i := by
  rw [placeNext_eq_placeLevel0 l l' h, R07.pair_placeLevel0]
  have hsub : Finset.range l.K ⊆ Finset.range (l'.m * (l'.body + l'.carried)) :=
    Finset.range_subset_range.2 (K_le_step l l' h)
  rw [← Finset.sum_subset hsub (fun n _ hn => by
    simp only [Finset.mem_range, not_lt] at hn
    simp [vecD, show ¬ n < l.K by omega])]
  rw [← Fin.sum_univ_eq_sum_range (fun n => msgCell l' A n * vecD k n)]
  simp [vecD]

theorem stepAdm_of_shape {n1 : ℕ} {sh : Shape} (hsh : ShapeAdm n1 sh) (s : ℕ) (hs : s + 1 < sh.S) :
    StepAdm (sh.levelAt s) (sh.levelAt (s + 1)) := by
  have hs' : s + 1 < sh.levels.length := hs
  have hmem : (sh.levels[s], sh.levels[s + 1]) ∈ sh.levels.zip sh.levels.tail := by
    have hlt : s < (sh.levels.zip sh.levels.tail).length := by simp; omega
    have := List.getElem_mem hlt
    simpa [List.getElem_zip, List.getElem_tail] using this
  have h := hsh.2.2.2.2 _ hmem
  rw [R00.levelAt_eq_get sh s (by omega), R00.levelAt_eq_get sh (s + 1) hs']
  exact h

theorem stageBase_S (ℓ : ℕ) (sh : Shape) : stageBase ℓ sh sh.S = ℓ + 4 + sh.sumMu + sh.S := by
  rw [I02.stageBase_eq]
  unfold Shape.S Shape.sumMu
  rw [I02.pre_length]
  omega

theorem stageBase_succ_le (ℓ : ℕ) (sh : Shape) (s : ℕ) (hs : s < sh.S) :
    stageBase ℓ sh s + (sh.levelAt s).μ + 1 ≤ stageBase ℓ sh sh.S := by
  rw [← R00.stageBase_succ ℓ sh s hs]
  exact stageBase_mono ℓ sh (by omega)

theorem roundsOf_eq {p q : ℕ} {sh : Shape} (hne : sh.levels ≠ []) :
    roundsOf p q sh = ell p q + 5 + sh.sumMu + sh.S := by
  unfold roundsOf; rw [length_schedule _ _ hne]

theorem foldIdx_lt {p q : ℕ} {sh : Shape} (hne : sh.levels ≠ []) (s j : ℕ) (hs : s < sh.S)
    (hj : j ≤ (sh.levelAt s).μ) : foldIdx (ell p q) sh s j + 2 ≤ roundsOf p q sh := by
  have := stageBase_succ_le (ell p q) sh s hs
  rw [stageBase_S] at this
  rw [roundsOf_eq hne]
  unfold foldIdx
  omega

theorem switchIdx_lt {p q : ℕ} {sh : Shape} (hne : sh.levels ≠ []) (s : ℕ) (hs : s + 1 < sh.S) :
    switchIdx (ell p q) sh s + 2 ≤ roundsOf p q sh := by
  have h1 := R00.stageBase_succ (ell p q) sh s (by omega)
  have h2 := stageBase_succ_le (ell p q) sh (s + 1) hs
  rw [stageBase_S] at h2
  rw [roundsOf_eq hne]
  unfold switchIdx
  omega

/-- folding commutes with a linear row functional (the honest word stays an interleaved codeword) -/
theorem foldsN_lin {K : ℕ} (μ : ℕ) (θ : ℕ → F) (gen : Fin K → F) (g : ℕ → F) (cols : ℕ → ℕ → F)
    (hg : ∀ col, col < 2 ^ μ → g col = ∑ i : Fin K, cols col i * gen i) :
    ∀ j, j ≤ μ → ∀ col, col < 2 ^ (μ - j) →
      R00.foldsN μ θ j g col = ∑ i : Fin K, R00.foldsN μ θ j cols col i * gen i := by
  intro j
  induction j with
  | zero => intro _ col hc; exact hg col (by simpa using hc)
  | succ j ih =>
    intro hj col hc
    have hpow : 2 ^ (μ - j) = 2 ^ (μ - (j + 1)) + 2 ^ (μ - (j + 1)) := by
      rw [show μ - j = μ - (j + 1) + 1 by omega, pow_succ]; ring
    simp only [R00.foldsN, R00.foldN, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    rw [ih (by omega) col (by omega), ih (by omega) (col + 2 ^ (μ - (j + 1))) (by omega)]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `foldCols` of ℕ-indexed columns is `foldN` -/
theorem foldCols_nat (θ : F) (r K : ℕ) (g : ℕ → ℕ → F) :
    foldCols θ (fun (bb : Fin (2 ^ (r + 1))) (i : Fin K) => g bb.val i.val) =
      fun (bb : Fin (2 ^ r)) (i : Fin K) => R00.foldN θ (2 ^ r) g bb.val i.val := rfl

end BackFacts

/-! ## 7. Honest back end: stage words, fold messages, the stage invariant -/

section HonestBack
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (b : CodeFam F) (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
  (verifier : QueryFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
  (ρ : Chals F p q sh)

theorem ker_HG (s : ℕ) (hs : s < sh.S) :
    (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).ker = (R00.stageIn (GV ρ) cs b x s).ker :=
  (stageIn_kerσ_congr (agrC_HG b cs verifier x w c ρ _) cs b x s hs le_rfl).1

theorem word_H (hne : sh.levels ≠ []) (s : ℕ) (hs : s < sh.S) (y col : ℕ) (hy : y < (sh.levelAt s).n)
    (hc : col < 2 ^ (sh.levelAt s).μ) :
    (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).word y col =
      ∑ i : Fin (sh.levelAt s).K, P00.colsAt w c (HV b cs verifier x w c ρ) s col i *
        b (sh.levelAt s).n (sh.levelAt s).K ⟨y, hy⟩ i := by
  cases s with
  | zero =>
    revert hy hc
    rw [R00.levelAt_zero]
    intro hy hc
    have hc' : col < sh.level0.m := hc
    have e := congrFun (congrFun (W1w_H b cs verifier x w c ρ) ⟨y, hy⟩) ⟨col, hc'⟩
    simp only [R00.W1w] at e
    simp only [R00.stageIn, R00.start0]
    rw [e]
    simp [encInter, enc, P00.colsAt, R00.natOf2, hc']
  | succ s =>
    have hk := switchIdx_lt (p := p) (q := q) hne s hs
    have hkind := I02.roundKind_switch (ell p q) sh hs
    have hpos : y * (sh.levelAt (s + 1)).m + col < len p q sh (switchIdx (ell p q) sh s) := by
      have hc' : col < (sh.levelAt (s + 1)).m := hc
      simp only [len, hkind, RoundKind.cells]
      nlinarith
    have hb := stageBase_ge (ell p q) sh s
    simp only [R00.stageIn, R00.switchStep]
    rw [honest_cell' b cs verifier x w c ρ _ _ (by unfold switchIdx; omega) (by omega) hpos, hkind]
    simp only [P00.proverKind]
    rw [oracleCols_congr w c (agrC_trunc_G ρ (switchIdx (ell p q) sh s - 1)) s hs (by omega)]
    have hc' : col < (sh.levelAt (s + 1)).m := hc
    rw [show y * (sh.levelAt (s + 1)).m + col = (⟨col, hc'⟩ : Fin _).val +
      (sh.levelAt (s + 1)).m * (⟨y, hy⟩ : Fin (sh.levelAt (s + 1)).n).val by simp; ring,
      P00.wordCell_flat]
    have hGH : P00.colsAt w c (GV ρ) (s + 1) = P00.colsAt w c (HV b cs verifier x w c ρ) (s + 1) :=
      colsAt_congr w c (s + 1) (fun _ _ _ _ _ => rfl)
    simp only [encInter, enc, P00.oracleCols, hGH]

theorem fold_cell (hne : sh.levels ≠ []) (s j : ℕ) (hs : s < sh.S) (hj1 : 1 ≤ j)
    (hj : j ≤ (sh.levelAt s).μ) (pos : ℕ) (hpos : pos < 2) :
    (HV b cs verifier x w c ρ).cell (foldIdx (ell p q) sh s j) pos =
      P00.proverKind b cs x w c (GV ρ) (.fold s j) pos := by
  have hk := foldIdx_lt (p := p) (q := q) hne s j hs hj
  have hkind := I02.roundKind_fold (ell p q) sh hs hj1 hj
  have hlen : pos < len p q sh (foldIdx (ell p q) sh s j) := by
    simp [len, hkind, RoundKind.cells, hpos]
  have hb := stageBase_ge (ell p q) sh s
  rw [honest_cell' b cs verifier x w c ρ _ _ (by unfold foldIdx; omega) (by omega) hlen, hkind]
  simp only [P00.proverKind]
  rw [foldMsgAt_congr b cs x w c (agrC_trunc_G ρ (foldIdx (ell p q) sh s j - 1)) s j hs hj1
    (by unfold foldIdx; omega)]

theorem foldMsg_H (hne : sh.levels ≠ []) (s j : ℕ) (hs : s < sh.S) (hj : j + 1 ≤ (sh.levelAt s).μ) :
    R00.foldMsg (HV b cs verifier x w c ρ) s (j + 1) = P00.foldMsgAt w c (GV ρ) b cs x s (j + 1) := by
  simp only [R00.foldMsg, fold_cell b cs verifier x w c ρ hne s (j + 1) hs (by omega) hj 0 (by norm_num),
    fold_cell b cs verifier x w c ρ hne s (j + 1) hs (by omega) hj 1 (by norm_num), P00.proverKind]
  simp

theorem foldObs_eq (V : R00.TView F p q sh) (s : ℕ) (hs : s < sh.S) (j : ℕ) :
    P00.foldObs c s j =
      P00.stageObsAt (sh.levelAt s).μ (stageMaskOf sh (P00.f2H w c V cs x) s (sh.levelAt s).μ) j := by
  have hs' : s < sh.levels.length := hs
  unfold P00.foldObs
  rw [dite_eq_left_of_eq_true (eq_true hs'), R00.levelAt_eq_get sh s hs', P00.f2H, P00.stageMaskOf_f2Of sh _ _ _ ⟨s, hs'⟩]

theorem sum_natOf2 (l : LevelShape) (A B : Fin l.m → Fin l.K → F) :
    (∑ bb : Fin (2 ^ l.μ), ∑ i : Fin l.K, R00.natOf2 A bb.val i.val * R00.natOf2 B bb.val i.val) =
      ∑ c₀, ∑ i, A c₀ i * B c₀ i := by
  show (∑ bb : Fin l.m, ∑ i : Fin l.K, R00.natOf2 A bb.val i.val * R00.natOf2 B bb.val i.val) = _
  exact Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun i _ => by
    simp [R00.natOf2, bb.isLt, i.isLt]

/-- the stage-start identity of the honest run at stage `s` (`⟨v^{(s)}, k^{(s)}⟩ + ⟨f2, σ2^{(s)}⟩ = run`) -/
def StartAt (s : ℕ) : Prop :=
  (∑ bb : Fin (2 ^ (sh.levelAt s).μ), ∑ i : Fin (sh.levelAt s).K,
      P00.colsAt w c (HV b cs verifier x w c ρ) s bb.val i.val *
        (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).ker bb.val i.val) +
    (∑ i, P00.f2H w c (GV ρ) cs x i * (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).σ2 i) =
    (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).run

/-- the honest stage polynomial equals the verifier's running claim after every fold `j` -/
def RunInv (s : ℕ) : Prop :=
  ∀ j r, j + r = (sh.levelAt s).μ →
    PS (sh.levelAt s).μ j r (sh.levelAt s).K
      (fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s) j
        (P00.colsAt w c (HV b cs verifier x w c ρ) s) bb.val i.val)
      (fun bb i => R00.kerAt (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s)
        s j bb.val i.val)
      (stageMaskOf sh (P00.f2H w c (GV ρ) cs x) s (sh.levelAt s).μ)
      (R00.thetaList (HV b cs verifier x w c ρ) s j)
      (∑ i, P00.f2H w c (GV ρ) cs x i * (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).σ2 i) =
    R00.runAt (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s) s j

theorem runInv_of_start (hne : sh.levels ≠ []) (s : ℕ) (hs : s < sh.S)
    (h : StartAt b cs verifier x w c ρ s) : RunInv b cs verifier x w c ρ s := by
  intro j
  induction j with
  | zero =>
    intro r hr
    obtain rfl : r = (sh.levelAt s).μ := by omega
    exact (M01.stageStart_holds _ _ _ _ _ _).trans h
  | succ j ih =>
    intro r hr
    obtain rfl : r = (sh.levelAt s).μ - (j + 1) := by omega
    have hj : j + 1 ≤ (sh.levelAt s).μ := by omega
    have hih := ih ((sh.levelAt s).μ - (j + 1) + 1) (by omega)
    have hR4 := R04.fold (sh.levelAt s).μ (sh.levelAt s).K
      (stageMaskOf sh (P00.f2H w c (GV ρ) cs x) s (sh.levelAt s).μ)
      (∑ i, P00.f2H w c (GV ρ) cs x i * (R00.stageIn (HV b cs verifier x w c ρ) cs b x s).σ2 i)
      j ((sh.levelAt s).μ - (j + 1)) (by omega)
      (fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s) j
        (P00.colsAt w c (HV b cs verifier x w c ρ) s) bb.val i.val)
      (fun bb i => R00.kerAt (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s)
        s j bb.val i.val)
      (R00.thetaList (HV b cs verifier x w c ρ) s j) (by simp [R00.thetaList])
      (R00.theta (HV b cs verifier x w c ρ) s (j + 1))
    rw [hih] at hR4
    have hmsg : P00.foldMsgFn (sh.levelAt s).μ (sh.levelAt s).K
        (stageMaskOf sh (P00.f2H w c (GV ρ) cs x) s (sh.levelAt s).μ) j ((sh.levelAt s).μ - (j + 1))
        (fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s) j
          (P00.colsAt w c (HV b cs verifier x w c ρ) s) bb.val i.val)
        (fun bb i => R00.kerAt (HV b cs verifier x w c ρ)
          (R00.stageIn (HV b cs verifier x w c ρ) cs b x s) s j bb.val i.val)
        (R00.thetaList (HV b cs verifier x w c ρ) s j) =
        R00.foldMsg (HV b cs verifier x w c ρ) s (j + 1) := by
      rw [foldMsg_H b cs verifier x w c ρ hne s j hs hj]
      have hGH : P00.colsAt w c (GV ρ) s = P00.colsAt w c (HV b cs verifier x w c ρ) s :=
        colsAt_congr w c s (fun _ _ _ _ _ => rfl)
      unfold P00.foldMsgAt P00.foldMsgFn
      simp only [Nat.add_sub_cancel, R00.kerAt, hGH, ker_HG b cs verifier x w c ρ s hs]
      rw [foldObs_eq cs x w c (GV ρ) s hs j]
      rfl
    rw [hmsg] at hR4
    rw [R00.thetaList_succ]
    exact hR4.symm

theorem startAt_zero (hL0 : Level0Adm (N1 p q) sh.level0) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    StartAt b cs verifier x w c ρ 0 := by
  unfold StartAt
  simp only [R00.stageIn, R00.start0, P00.colsAt]
  rw [R00.levelAt_zero, sum_natOf2]
  exact eta_eq_H b cs verifier x w c ρ hL0 hsat hℓ

/-- the stage-end identity: the fully folded honest claim is `⟨v', k'⟩ + ⟨f2, σ2^{(s+1)}⟩` -/
theorem end_eq (V : R00.TView F p q sh) (st : R00.StageIn F sh.K2) (s : ℕ) (f2 : Fin sh.K2 → F)
    (g kk : ℕ → ℕ → F) :
    PS (sh.levelAt s).μ (sh.levelAt s).μ 0 (sh.levelAt s).K (fun bb i => g bb.val i.val)
        (fun bb i => kk bb.val i.val) (stageMaskOf sh f2 s (sh.levelAt s).μ)
        (R00.thetaList V s (sh.levelAt s).μ) (∑ i, f2 i * st.σ2 i) =
      (∑ i : Fin (sh.levelAt s).K, g 0 i.val * kk 0 i.val) + ∑ i, f2 i * R00.σ2End V st s i := by
  rw [R00.PS_end, R00.stageX_end, R00.thetaList_prod, M01.maskCoeffEq_holds, R00.σ2End,
    R00.sigma2Next_inner]
  simp only [stageMaskOf, Fin.val_zero]
  rw [show R00.thetaVec V s = fun i => R00.theta V s (i.val + 1) from rfl]
  ring

theorem FEnd_H (hne : sh.levels ≠ []) (s : ℕ) (hs : s < sh.S) (y : Fin (sh.levelAt s).n) :
    R00.FEnd (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s) (sh.levelAt s) s y =
      ∑ i : Fin (sh.levelAt s).K, R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s)
        (sh.levelAt s).μ (P00.colsAt w c (HV b cs verifier x w c ρ) s) 0 i.val *
          b (sh.levelAt s).n (sh.levelAt s).K y i := by
  unfold R00.FEnd R00.wordAt
  exact foldsN_lin _ _ _ _ _ (fun col hc => word_H b cs verifier x w c ρ hne s hs y.val col y.isLt hc)
    _ le_rfl 0 (by simp)

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem switch_alg {ι κ : Type} [Fintype ι] [Fintype κ] (v k : ι → F) (z : κ → F) (B : κ → ι → F)
    (e : F) :
    (∑ i, v i * (k i + ∑ u, z u * B u i)) + e = (∑ i, v i * k i) + e + ∑ u, z u * ∑ i, v i * B u i := by
  have h1 : (∑ i, v i * ∑ u, z u * B u i) = ∑ u, z u * ∑ i, v i * B u i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i, v i * (k i + ∑ u, z u * B u i)) = (∑ i, v i * k i) + ∑ i, v i * ∑ u, z u * B u i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, h1]
  ring

theorem startAt_succ (hadm : Adm p q sh) (s : ℕ) (hs : s + 1 < sh.S)
    (hrun : RunInv b cs verifier x w c ρ s) : StartAt b cs verifier x w c ρ (s + 1) := by
  have hne : sh.levels ≠ [] := hadm.2.1
  have hstep := stepAdm_of_shape hadm.2 s hs
  have hEnd := hrun (sh.levelAt s).μ 0 (by omega)
  rw [end_eq] at hEnd
  unfold StartAt
  simp only [R00.stageIn, R00.switchStep, P00.colsAt]
  rw [sum_natOf2, switchKernel, pair_placeNext _ _ hstep]
  simp only [msgCell_placeNext _ _ hstep, R00.runEnd, ← hEnd, R00.swChal,
    FEnd_H b cs verifier x w c ρ hne s (by omega), R00.kEnd, R00.kerAt, Bas]
  exact switch_alg _ _ _ _ _

theorem stage_all (hadm : Adm p q sh) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q) :
    ∀ s, s < sh.S → RunInv b cs verifier x w c ρ s := by
  have hne : sh.levels ≠ [] := hadm.2.1
  intro s
  induction s with
  | zero =>
    intro hs
    exact runInv_of_start b cs verifier x w c ρ hne 0 hs
      (startAt_zero b cs verifier x w c ρ hadm.2.2.2.2.1 hsat hℓ)
  | succ s ih =>
    intro hs
    exact runInv_of_start b cs verifier x w c ρ hne (s + 1) hs
      (startAt_succ b cs verifier x w c ρ hadm s hs (ih (by omega)))

/-- **honest fold claim** `D_{s,j}` on the full honest view -/
theorem claimFold_H (hadm : Adm p q sh) (hU : UHyps b sh) (hsat : cs.Sat x w) (hℓ : 1 ≤ ell p q)
    (s j : ℕ) (hs : s < sh.S) (hj : j ≤ (sh.levelAt s).μ) :
    ∃ f2, R00.D2 (HV b cs verifier x w c ρ) b = some f2 ∧
      R00.foldClaim (HV b cs verifier x w c ρ) b (sh.levelAt s) s j
        (R00.stageIn (HV b cs verifier x w c ρ) cs b x s) f2 := by
  have hne : sh.levels ≠ [] := hadm.2.1
  refine ⟨P00.f2H w c (GV ρ) cs x, D2_H b cs verifier x w c ρ hne hU, ?_⟩
  unfold R00.foldClaim DClaim
  refine ⟨fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s) j
    (P00.colsAt w c (HV b cs verifier x w c ρ) s) bb.val i.val, ?_,
    stage_all b cs verifier x w c ρ hadm hsat hℓ s hs j _ (by omega)⟩
  have hO : encInter b (sh.levelAt s).n (sh.levelAt s).K (2 ^ ((sh.levelAt s).μ - j))
      (fun bb i => R00.foldsN (sh.levelAt s).μ (R00.theta (HV b cs verifier x w c ρ) s) j
        (P00.colsAt w c (HV b cs verifier x w c ρ) s) bb.val i.val) =
      fun y col => R00.wordAt (HV b cs verifier x w c ρ) (R00.stageIn (HV b cs verifier x w c ρ) cs b x s)
        s j y.val col.val := by
    funext y col
    unfold R00.wordAt
    rw [foldsN_lin _ _ _ _ _ (fun col' hc => word_H b cs verifier x w c ρ hne s hs y.val col' y.isLt hc)
      j hj col.val col.isLt]
    rfl
  rw [← hO]
  exact close_self _ _ _ _ _ _

end HonestBack

/-! ## 8. Transfer from the full honest view to the prefix views the claims read -/

section Transfer
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F)

theorem Qp_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : 2 ≤ m)
    (V1 : Fin sh.level0.m → Fin sh.level0.K → F) : R00.Qp V cs x V1 = R00.Qp V' cs x V1 := by
  unfold R00.Qp; rw [eps_congr h hm, tau_congr h (by omega)]

theorem commitW1_transfer {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (hm : 1 ≤ m) (a l : ℕ) (h : R00.claimOfKind V cs b x (.commitW1 a l)) :
    R00.claimOfKind V' cs b x (.commitW1 a l) := by
  simp only [R00.claimOfKind] at h ⊢
  rwa [← D1_congr hp hm b, ← tau_congr hc hm]

theorem frontClaim_transfer {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (j : ℕ) (hj : j + 2 ≤ m)
    (h : ∃ V1, R00.D1 V b = some V1 ∧
      frontSumAfter (R00.Qp V cs x V1) (R00.alpha V) j = frontRun (R00.muT V) (R00.fmsg V) (R00.alpha V) j) :
    ∃ V1, R00.D1 V' b = some V1 ∧
      frontSumAfter (R00.Qp V' cs x V1) (R00.alpha V') j =
        frontRun (R00.muT V') (R00.fmsg V') (R00.alpha V') j := by
  obtain ⟨V1, hD, he⟩ := h
  refine ⟨V1, by rw [← D1_congr hp (by omega) b]; exact hD, ?_⟩
  rw [← Qp_congr cs x hc (by omega), ← run_congr hc hp j hj,
    R00.frontSumAfter_congr _ (R00.alpha V') (R00.alpha V) j
      (fun i hi => (alpha_congr hc i (by omega)).symm)]
  exact he

theorem PhiLam_pub_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V') (hp : AgrP m V V')
    (hm : ell p q + 3 ≤ m) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F) (aux : F × F × F × F) :
    PhiLam cs (R00.pub V x) w M aux = PhiLam cs (R00.pub V' x) w M aux := by
  simp only [PhiLam, zA, zB, zC, R00.pub]
  rw [run_congr hc hp (ell p q) (by omega), tau_congr hc (by omega), eps_congr hc (by omega),
    alpha_eq hc (by omega), hc.1 (ell p q + 3) (by omega) hm]

theorem foldClaim_congr {V V' : R00.TView F p q sh} (l : LevelShape) (s j : ℕ) (st : R00.StageIn F sh.K2)
    (f2 : Fin sh.K2 → F) (hθ : ∀ i, 1 ≤ i → i ≤ j → R00.theta V s i = R00.theta V' s i)
    (hrun : R00.runAt V st s j = R00.runAt V' st s j) :
    R00.foldClaim V b l s j st f2 ↔ R00.foldClaim V' b l s j st f2 := by
  have hl : R00.thetaList V s j = R00.thetaList V' s j := by
    unfold R00.thetaList; congr 1; funext i; exact hθ (i.val + 1) (by omega) (by have := i.isLt; omega)
  unfold R00.foldClaim R00.wordAt R00.kerAt
  rw [foldsN_congr _ _ _ _ _ hθ, hl, hrun]
  simp only [foldsN_congr _ _ _ _ _ hθ]

end Transfer

/-! ## 9. The frozen target -/

section Main
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

theorem one_le_ell (h : 2 ≤ p + q) : 1 ≤ ell p q := Nat.clog_pos (by norm_num) (by omega)

/-- **P02** (frozen `G06R2.P02.Target`, rev 5: premises `Adm p q sh`, `UHyps b sh`) for the P00
honest prover and the R00 claim chain, for EVERY verifier slot, constraint system, code family and
shape: for every satisfying `(x, w)`, all coins and all challenges (zeros included), the claim
chain holds on the honest prefix at every round `1 ≤ r ≤ ℓ+4` and at every fold round. -/
theorem target [CharP F 2] (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) :
    G06R2.P02.Target cs b (P00.prover b cs) verifier (R00.chain cs b verifier) := by
  intro hadm hU x w c ρ hsat r h h1 hr
  have hne : sh.levels ≠ [] := hadm.2.1
  have hL0 : Level0Adm (N1 p q) sh.level0 := hadm.2.2.2.2.1
  have hℓ := one_le_ell hadm.1
  have hk6 := rounds_ge (p := p) (q := q) hne
  have hrk : r ≠ roundsOf p q sh := by
    rcases hr with hr | ⟨s, j, hs, _, hj, rfl⟩
    · omega
    · have := foldIdx_lt (p := p) (q := q) hne s j hs hj; omega
  rw [R00.chain_of_ne cs b verifier hrk]
  -- the claim view is the truncation of the full honest view `HV`
  change R00.claimAt (R00.viewOf ((hpf b cs verifier x w c ρ).take r h) (ρ.take r h)) cs b x r
  rw [R00.viewOf_take (hpf b cs verifier x w c ρ) ρ r h]
  have hc := agrC_trunc (HV b cs verifier x w c ρ) r
  have hp := agrP_trunc (HV b cs verifier x w c ρ) r
  rcases hr with hr | ⟨s, j, hs, hj1, hj, rfl⟩
  · rcases (show r = 1 ∨ r = 2 ∨ (3 ≤ r ∧ r ≤ ell p q + 2) ∨ r = ell p q + 3 ∨ r = ell p q + 4 by omega)
      with rfl | rfl | ⟨h3, h4⟩ | rfl | rfl
    · -- round 1 (τ): `C1leaf`
      rw [R00.claimAt, roundKind_one]
      refine commitW1_transfer cs b x hc.symm hp.symm le_rfl _ _ ?_
      simp only [R00.claimOfKind]
      refine ⟨P00.w1Cols w c, D1_H b cs verifier x w c ρ hL0 hU, ?_⟩
      rw [wpart_w1 w c hL0]
      exact C1leaf_of_sat cs x w hsat _
    · -- round 2 (ε): `Σ Q' = µ̃`
      rw [R00.claimAt, I02.roundKind_two]
      simp only [R00.claimOfKind]
      exact frontClaim_transfer cs b x hc.symm hp.symm 0 le_rfl
        ⟨P00.w1Cols w c, D1_H b cs verifier x w c ρ hL0 hU,
          frontClaim_H b cs verifier x w c ρ hL0 hsat hℓ 0 (Nat.zero_le _)⟩
    · -- rounds `2 + j` (α_j)
      obtain ⟨j, rfl⟩ : ∃ j, r = 2 + j := ⟨r - 2, by omega⟩
      rw [R00.claimAt, I02.roundKind_front (ell p q) sh (by omega) (by omega)]
      simp only [R00.claimOfKind]
      exact frontClaim_transfer cs b x hc.symm hp.symm j (by omega)
        ⟨P00.w1Cols w c, D1_H b cs verifier x w c ρ hL0 hU,
          frontClaim_H b cs verifier x w c ρ hL0 hsat hℓ j (by omega)⟩
    · -- round `ℓ+3` (λ): `Φ'(λ) = 0`
      rw [R00.claimAt, I02.roundKind_commitW2]
      simp only [R00.claimOfKind]
      obtain ⟨V1, f2, hD1, hD2, hΦ⟩ := claimW2_H b cs verifier x w c ρ hL0 hU hsat hℓ
      refine ⟨V1, f2, by rw [D1_congr hp (by omega) b]; exact hD1,
        by rw [D2_congr hp le_rfl b]; exact hD2, ?_⟩
      rw [PhiLam_pub_congr cs x hc hp le_rfl]
      exact hΦ
    · -- round `ℓ+4` (η): the batched claim
      rw [R00.claimAt, I02.roundKind_gadget]
      simp only [R00.claimOfKind]
      rw [pub_congr hc hp le_rfl x, D1_congr hp (by omega) b, D2_congr hp (by omega) b]
      exact claimEta_H b cs verifier x w c ρ hL0 hU hsat hℓ
  · -- fold rounds `(s, j)`: `D_{s,j}`
    rw [R00.claimAt, I02.roundKind_fold (ell p q) sh hs hj1 hj]
    simp only [R00.claimOfKind]
    have hb := stageBase_ge (ell p q) sh s
    have hfi : stageBase (ell p q) sh s ≤ foldIdx (ell p q) sh s j := by unfold foldIdx; omega
    rw [D2_congr hp (by omega) b, stageIn_congr hc hp cs b x s hs hfi]
    obtain ⟨f2, hD2, hcl⟩ := claimFold_H b cs verifier x w c ρ hadm hU hsat hℓ s j hs hj
    refine ⟨f2, hD2, ?_⟩
    refine (foldClaim_congr b (sh.levelAt s) s j _ f2 (thetas_congr hc s j le_rfl)
      (runAt_congr hc hp _ s j le_rfl)).2 hcl

/-- **P02 at the H00 instantiation** `(idx.denote, P.code, P.shape)` (the `Adm` premise is `P.adm`) -/
theorem target_params [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (verifier : QueryFn F p q P.shape) :
    G06R2.P02.Target idx.denote P.code (P00.prover P.code idx.denote) verifier
      (R00.chain idx.denote P.code verifier) :=
  target idx.denote P.code verifier

/-- the claims themselves, for admissible shapes (unfolded form of `target`, `Adm` taken from `P`) -/
theorem claims_params [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (verifier : QueryFn F p q P.shape) (hU : UHyps P.code P.shape) (x : Fin p → F) (w : Fin q → F)
    (c : Coins F p q P.shape) (ρ : Chals F p q P.shape) (hsat : idx.denote.Sat x w) (r : ℕ)
    (h : r ≤ roundsOf p q P.shape) (h1 : 1 ≤ r)
    (hr : r ≤ ell p q + 4 ∨ IsFoldRound (ell p q) P.shape r) :
    R00.chain idx.denote P.code verifier r x
      (((mkIOP (P00.prover P.code idx.denote) verifier).honest x w c ρ).take r h) (ρ.take r h) = true :=
  target_params P idx verifier P.adm hU x w c ρ hsat r h h1 hr

end Main

end Zook.Char2.Capstone.P02
