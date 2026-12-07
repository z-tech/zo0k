import Zook.Char2.Capstone.Work.I06
/-! Prototype W04 applied: `step_gamma` with its index `have` block replaced by one `idx` tactic. -/
open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators
namespace Proto
open Zook.Char2.Capstone Zook.Char2.Capstone.I06
macro "idx" : tactic => `(tactic| first
  | omega
  | grind [blindIdx_eq_last, stageBase_ge, foldIdx, Shape.S, List.length_pos_iff, blind_lt_rounds])
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (verifier : QueryFn F p q sh)
open Classical in
theorem step_gamma_idx (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (hmc : G06R2.M01.maskCoeffEq (F := F)) (hU0 : (levelCode b sh.level0).U) (hne : sh.levels ≠ [])
    {ea eb : ℕ} (hUa : (levelCode b sh.last).U) (hU2 : (auxCode b sh).U)
    (hCAa : (levelCode b sh.last).CA 1 ea) (hCA2 : (auxCode b sh).CA 1 eb)
    (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) (κ : Ledger F p)
    (hκ : ∀ x, ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  have hprev : ¬ Dcl (fixView pf ρ) cs b x (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := fun hD =>
    prev_not pf ρ cs b verifier x (by idx) hfalse
      (claim_of_Dcl' hst hdec b hU0 _ cs x (by idx) le_rfl (by idx)
        ((Dcl_iff (agree_prev pf ρ) cs b x (by idx) (by idx)).mpr hD))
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
  refine prob_le_via E _ _ (fun c hc => ?_)
    ((Zook.Char2.Capstone.C06.prob_gamma_le b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 ea eb hUa hU2 hCAa hCA2
      (fun y => (fixView pf ρ).cell (blindIdx (ell p q) sh) y.val) _
      (fun y => (fixView pf ρ).cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) _ _ _
      ((fixView pf ρ).cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) _ hpre).trans (hκ x))
  have hA := agree_full pf ρ c
  have hcl := (R00.claimAt_of_kind _ cs b x hk).mp (next_claim pf ρ cs b verifier x (by idx) c hc)
  change R00.gammaClaim _ b sh.last (R00.stageIn _ cs b x (sh.S - 1)) at hcl
  rw [stageIn_eq_of hA cs b x (by idx) (by idx)] at hcl
  have hγ : (R00.viewOf pf (ρ.snoc c)).fch (blindIdx (ell p q) sh) = E c := by
    rw [← hn, fch_full pf ρ c, hE c]; rfl
  unfold R00.gammaClaim at hcl
  rw [hγ, FEnd_eq hA _ _ _ (by idx), W2w_eq hA (by idx), kEnd_eq hA _ _ _ (by idx), σ2End_eq hA _ _ (by idx),
    runEnd_eq hA _ _ (by idx), cell_full pf ρ c] at hcl
  exact decide_eq_true hcl

end Proto
