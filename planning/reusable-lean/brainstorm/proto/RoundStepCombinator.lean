import Zook.Char2.Capstone.Work.I06
/-! Prototype W02: one combinator for the field-challenge round steps of I06.
The client supplies: the round-kind equation, a local "previous claim false" fact on the fixed
view, a transport from the next claim to a local predicate on the fixed view and the field
challenge, and the local probability bound. -/
open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators
namespace Proto
open Zook.Char2.Capstone Zook.Char2.Capstone.I06

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
  (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F) (verifier : QueryFn F p q sh)

open Classical in
theorem roundStep_field {n : ℕ} (κ : Ledger F p) (hlast : n + 2 < roundsOf p q sh)
    {K : RoundKind} (hk : roundKind (ell p q) sh (n + 2) = K)
    (hK : (∃ c, K = .commitW2 c) ∨ K = .gadget ∨ (∃ s j, K = .fold s j) ∨ (∃ c, K = .blinders c))
    (Prev : (Fin p → F) → R00.TView F p q sh → Prop)
    (Next : (Fin p → F) → R00.TView F p q sh → F → Prop)
    (hprev : ∀ x pf ρ, ¬ R00.claimAt (R00.viewOf (pf.take (n + 1) (Nat.le_succ _)) ρ) cs b x (n + 1) →
      Prev x (fixView (n := n) pf ρ))
    (hnext : ∀ x pf ρ (c : Rand F p q sh (n + 2)) (e : F),
      ChalView.asField (roundKind (ell p q) sh (n + 2)) c = some e →
      R00.claimAt (R00.viewOf pf (ρ.snoc c)) cs b x (n + 2) → Next x (fixView pf ρ) e)
    (hbound : ∀ x V, Prev x V → prob (fun e : F => decide (Next x V e)) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  intro _ x pf ρ hfalse
  subst hk
  obtain ⟨E, hE⟩ := field_equiv (F := F) hK
  have hP := hprev x pf ρ (prev_not pf ρ cs b verifier x (by omega) hfalse)
  refine prob_le_via E _ _ (fun c hc => ?_) (hbound _ _ hP)
  exact decide_eq_true (hnext x pf ρ c (E c) (hE c) (next_claim pf ρ cs b verifier x (by omega) c hc))

open Classical in
/-- `step_gamma` re-proved through `roundStep_field` (original: I06.lean, 49 lines). -/
theorem step_gamma' (hst : G06R2.M01.stageStart (F := F)) (hdec : G06R2.C02.decSpecOfU (F := F))
    (hmc : G06R2.M01.maskCoeffEq (F := F)) (hU0 : (levelCode b sh.level0).U) (hne : sh.levels ≠ [])
    {ea eb : ℕ} (hUa : (levelCode b sh.last).U) (hU2 : (auxCode b sh).U)
    (hCAa : (levelCode b sh.last).CA 1 ea) (hCA2 : (auxCode b sh).CA 1 eb)
    (n : ℕ) (hn : n + 2 = blindIdx (ell p q) sh) (κ : Ledger F p)
    (hκ : ∀ x, ((max (max ea eb) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) ≤ κ (n + 2) x) :
    G06R2.I06.RoundStep (R00.chain cs b verifier) κ n := by
  have hb := blindIdx_eq_last (ell p q) sh hne
  have hbr := blind_lt_rounds (p := p) (q := q) (sh := sh)
  have hn1 : n + 1 = foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ := by omega
  have h4 := stageBase_ge (ell p q) sh (sh.S - 1)
  have hsb' : stageBase (ell p q) sh (sh.S - 1) ≤ n + 1 := by rw [hn1]; unfold foldIdx; omega
  have hm : foldIdx (ell p q) sh (sh.S - 1) (sh.levelAt (sh.S - 1)).μ ≤ n + 1 := hn1.ge
  have hS : 0 < sh.S := by unfold Shape.S; exact List.length_pos_iff.2 hne
  let st := fun (V : R00.TView F p q sh) x => R00.stageIn V cs b x (sh.S - 1)
  refine roundStep_field cs b verifier κ (by omega) (by rw [hn]; exact I02.roundKind_blind _ _)
    (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
    (fun x V => ¬ GammaPre b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 (R00.FEnd V (st V x) sh.last (sh.S - 1))
      (R00.W2w V) (R00.kEnd V (st V x) sh.last (sh.S - 1)) (R00.σ2End V (st V x) (sh.S - 1))
      (R00.runEnd V (st V x) (sh.S - 1)))
    (fun x V e => CGamma b sh.last sh.aux.n2 sh.K2 sh.aux.rad2
      (fun y => V.cell (blindIdx (ell p q) sh) y.val) (R00.FEnd V (st V x) sh.last (sh.S - 1))
      (fun y => V.cell (blindIdx (ell p q) sh) (sh.last.n + y.val)) (R00.W2w V)
      (R00.kEnd V (st V x) sh.last (sh.S - 1)) (R00.σ2End V (st V x) (sh.S - 1))
      (V.cell (blindIdx (ell p q) sh) (sh.last.n + sh.aux.n2)) e (R00.runEnd V (st V x) (sh.S - 1)))
    (fun x pf ρ hnc hg => ?_) (fun x pf ρ c e he hc => ?_)
    (fun x V hP => (Zook.Char2.Capstone.C06.prob_gamma_le b sh.last sh.aux.n2 sh.K2 sh.aux.rad2 ea eb
      hUa hU2 hCAa hCA2 _ _ _ _ _ _ _ _ hP).trans (hκ x))
  · obtain ⟨f2, hD2, hse⟩ := R00.stageEnd_of_gammaPre hdec b hU2 _ _ _ _ _ _ hg
    have hns := not_stageEnd hmc f2 hD2 (fun hD => hnc
      (claim_of_Dcl' hst hdec b hU0 _ cs x (by omega) le_rfl hn1
        ((Dcl_iff (agree_prev pf ρ) cs b x (by omega) hn1.ge).mpr hD)))
    rw [R00.levelAt_last] at hns
    exact hns hse
  · have hA := agree_full pf ρ c
    have hk : roundKind (ell p q) sh (n + 2) = .blinders (sh.last.n + sh.n2 + 1) := by
      rw [hn]; exact I02.roundKind_blind _ _
    have hcl := (R00.claimAt_of_kind _ cs b x hk).mp hc
    change R00.gammaClaim _ b sh.last (R00.stageIn _ cs b x (sh.S - 1)) at hcl
    rw [stageIn_eq_of hA cs b x (by omega) hsb'] at hcl
    have hγ : (R00.viewOf pf (ρ.snoc c)).fch (blindIdx (ell p q) sh) = e := by
      rw [← hn, fch_full pf ρ c, he]; rfl
    unfold R00.gammaClaim at hcl
    rw [hγ, FEnd_eq hA _ _ _ hm, W2w_eq hA (by omega), kEnd_eq hA _ _ _ hm, σ2End_eq hA _ _ hm,
      runEnd_eq hA _ _ hm, cell_full pf ρ c] at hcl
    exact hcl
end
end Proto
