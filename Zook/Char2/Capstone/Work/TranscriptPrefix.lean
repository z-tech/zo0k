import Zook.Char2.Capstone.Work.R00
import Zook.Char2.Capstone.Work.I02

/-! Public challenges through the beginning of a stage determine its full kernel,
including the pad and carry coordinates, even if every proof cell differs. -/
open IOPContract Zook.Char2.Bsm2 G06R2
namespace Zook.Char2.Capstone.TranscriptPrefix
section Agree
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- two views agree on the challenges of rounds `1..m` (and on `τ` when `0 < m`) -/
def AgrC (m : ℕ) (V V' : R00.TView F p q sh) : Prop :=
  (∀ r, 0 < r → r ≤ m → V.fch r = V'.fch r) ∧ (∀ r, 0 < r → r ≤ m → V.sw r = V'.sw r) ∧
    (0 < m → V.tau = V'.tau)

theorem agrC_trunc (V : R00.TView F p q sh) (m : ℕ) : AgrC m (V.trunc m) V := by
  aesop (add simp [Zook.Char2.Capstone.TranscriptPrefix.AgrC, Zook.Char2.Capstone.R00.TView.trunc])

/-! ### Front objects -/

theorem eps_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : 2 ≤ m) :
    R00.eps V = R00.eps V' := h.1 2 (by norm_num) hm

theorem alpha_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (i : Fin (ell p q))
    (hi : i.val + 3 ≤ m) : R00.alpha V i = R00.alpha V' i := h.1 _ (by omega) hi

theorem alpha_eq {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : ell p q + 2 ≤ m) :
    R00.alpha V = R00.alpha V' := funext fun i => alpha_congr h i (by have := i.isLt; omega)

theorem tau_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (hm : 1 ≤ m) :
    V.tau = V'.tau := h.2.2 hm

/-! ### Stage objects -/

theorem stageBase_ge (ℓ : ℕ) (sh : Shape) (s : ℕ) : ℓ + 4 ≤ stageBase ℓ sh s := by
  rw [I02.stageBase_eq]; omega

theorem stageBase_mono (ℓ : ℕ) (sh : Shape) {a b : ℕ} (h : a ≤ b) :
    stageBase ℓ sh a ≤ stageBase ℓ sh b := Nat.add_le_add_left (I02.pre_mono sh.levels a b h) _

theorem theta_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) : R00.theta V s j = R00.theta V' s j :=
  h.1 _ (by unfold foldIdx stageBase; omega) hj

omit [Fintype F] [DecidableEq F] in
theorem foldsN_congr {W : Type} [Add W] [Sub W] [SMul F W] (μ : ℕ) (θ θ' : ℕ → F) (g : ℕ → W) :
    ∀ j, (∀ i, 1 ≤ i → i ≤ j → θ i = θ' i) → R00.foldsN μ θ j g = R00.foldsN μ θ' j g :=
  IOPKnowledge.Folding.foldsN_congr μ θ θ' g

/-- the thetas of stage `s` up to fold `j` agree -/
theorem thetas_congr {m : ℕ} {V V' : R00.TView F p q sh} (h : AgrC m V V') (s j : ℕ)
    (hj : foldIdx (ell p q) sh s j ≤ m) :
    ∀ i, 1 ≤ i → i ≤ j → R00.theta V s i = R00.theta V' s i :=
  fun i _ hi => theta_congr h s i (by unfold foldIdx at hj ⊢; omega)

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

/-- the stage-`s` (batched) kernel and `σ2` read only the challenges of rounds `≤ sumIdx s` -/
theorem stageIn_kerσ_congr {m : ℕ} {V V' : R00.TView F p q sh} (hc : AgrC m V V')
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (x : Fin p → F) :
    ∀ s, s ≤ sh.S → sumIdx (ell p q) sh s ≤ m →
      (R00.stageIn V cs b x s).ker = (R00.stageIn V' cs b x s).ker ∧
        (R00.stageIn V cs b x s).σ2 = (R00.stageIn V' cs b x s).σ2 := by
  intro s hs hm
  unfold sumIdx at hm
  have base := stageBase_ge (ell p q) sh s
  have b0 := stageBase_mono (ell p q) sh (Nat.zero_le s)
  have hτ := tau_congr hc (by omega)
  have hε := eps_congr hc (by omega)
  have hα := alpha_eq hc (by omega)
  have hl := hc.1 (ell p q+3) (by omega) (by omega)
  have hη := hc.1 (ell p q+4) (by omega) (by omega)
  have he0 : R00.epsS V 0 = R00.epsS V' 0 := hc.1 _ (by unfold sumIdx; omega) (by unfold sumIdx; omega)
  refine Prod.ext_iff.mp (R00.Trace.kernel_agree cs b x s (V := V) (V' := V') ?_ ?_)
  · simp only [R00.Trace.kernel, R00.stageIn, R00.batchStep, R00.start0, he0]
    rw [sigma1_congr cs (R00.pub V x) (R00.pub V' x) hτ hε hα hl hη,
      sigma2Init_congr (R00.pub V x) (R00.pub V' x) hτ hε hα hl hη]
  · intro i
    have next := R00.stageBase_succ (ell p q) sh i (by omega)
    have past := stageBase_mono (ell p q) sh (show i.val+1 ≤ s from i.isLt)
    refine Prod.ext (funext fun j => theta_congr hc i _ (by unfold foldIdx; omega)) (Prod.ext ?_ ?_)
    · simp only [R00.Trace.publicInput, R00.swChal, hc.2.1 (switchIdx (ell p q) sh i)
        (by unfold switchIdx stageBase; omega) (by unfold switchIdx; omega)]
    · exact hc.1 _ (by unfold sumIdx; omega) (by unfold sumIdx; omega)

end Agree
end Zook.Char2.Capstone.TranscriptPrefix
