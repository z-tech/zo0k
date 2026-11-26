import Review.IOPContract
import Bizook.Capstone.Work.I01

/-! G04 pre-research scratch (evidence only; NOT a repo module, NOT a frozen interface).

Route R1 core logic, abstracted from ArkLib's monadic encoding. `WitCert` mirrors
`Verifier.KnowledgeStateFunction` + `Extractor.RoundByRound` on the contract's alternating
round structure (afterVerifier i / afterProver i):

* `KV i`, `KP i`  : witness-indexed knowledge states (ArkLib `toFun` at even / odd positions);
* `extP`          : backward extraction across a PROVER move (ArkLib `extractMid` at a P_to_V
                    index; sees the new proof string, no new challenge);
* `extV`          : backward extraction across a CHALLENGE (ArkLib `extractMid` at a V_to_P
                    index; it SEES the challenge, which the Review extractor may not);
* `next`          : ArkLib `toFun_next`;
* `accept`        : ArkLib `toFun_full` composed with a guarded form (verdict ⇒ some state);
* `bound`         : ArkLib `rbrKnowledgeSoundnessWith` (fixed prefix, fresh challenge only),
                    already moved to the contract's rational `prob` (I00's job).

`knowledgeSound_of_witCert` shows: such a certificate PLUS the first-message factorization
`hfact : KP 0 x Π₁ ρ₀ w → R x (D x Π₁)` gives Review `KnowledgeSound` with the challenge-free
extractor `fun x Π _ => D x (Π 0)` and the SAME per-round errors. Only round 1 needs `hfact`;
`toFun_empty`/`extIn` are not needed beyond what `hfact` already encodes.
No sorry. -/

open IOPContract

namespace G04Prep.Transfer

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

theorem glue_apply_lt {α : ℕ → Type} {i n : ℕ} (s : Seq α i)
    (rest : (j : Fin n) → i ≤ j.val → α (j.val + 1)) (j : Fin n) (h : j.val < i) :
    s.glue rest j = s ⟨j.val, h⟩ := by
  simp [Seq.glue, h]

theorem prob_le_of_imp {Ω : Type} [Fintype Ω] (e e' : Ω → Bool)
    (h : ∀ ω, e ω = true → e' ω = true) : prob e ≤ prob e' := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω

theorem prob_prod_unit {A : Type} [Fintype A] (e : A → Bool) :
    prob (fun rc : A × Unit => e rc.1) = prob e := by
  unfold prob
  rw [Fintype.card_prod, Fintype.card_unit, mul_one]
  congr 2
  exact Finset.card_equiv (Equiv.prodPUnit A) (by simp)

/-- An ArkLib-shaped witness-indexed RBR knowledge certificate, stated on the contract's rounds.
`bound` is the fixed-prefix bad-transition bound, already in the contract's `prob`. -/
structure WitCert (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    (ε : ℕ → Stmt → ℚ) where
  WV : ℕ → Type
  WP : ℕ → Type
  KV : (i : ℕ) → Stmt → Seq (ProofString Sym len) i → Seq Rand i → WV i → Prop
  KP : (i : ℕ) → Stmt → Seq (ProofString Sym len) (i + 1) → Seq Rand i → WP i → Prop
  extP : (i : ℕ) → Stmt → Seq (ProofString Sym len) (i + 1) → Seq Rand i → WP i → WV i
  extV : (i : ℕ) → Stmt → Seq (ProofString Sym len) (i + 1) → Seq Rand (i + 1) → WV (i + 1) → WP i
  next : ∀ i x (pf : Seq (ProofString Sym len) i) ρ s w,
    KP i x (pf.snoc s) ρ w → KV i x pf ρ (extP i x (pf.snoc s) ρ w)
  accept : ∀ x pf ρ, π.decision x pf ρ = true → ∃ w, KV π.rounds x pf ρ w
  bound : ∀ x n, n < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n),
    open Classical in
    prob (fun r : Rand (n + 1) => decide (∃ w, ¬ KP n x pf ρ (extV n x pf (ρ.snoc r) w) ∧
      KV (n + 1) x pf (ρ.snoc r) w)) ≤ ε (n + 1) x

open Classical in
/-- The contract state induced by a witness certificate: false before the first challenge,
afterwards "some intermediate witness satisfies the knowledge state". -/
noncomputable def WitCert.toState {π : IOP Stmt Wit Sym len Rand Coins} [∀ j, Fintype (Rand j)]
    {ε : ℕ → Stmt → ℚ} (K : WitCert π ε) (hk : 0 < π.rounds) : π.StateFunction where
  afterVerifier x i pf ρ := decide (0 < i ∧ ∃ w, K.KV i x pf ρ w)
  afterProver x i pf ρ := decide (0 < i ∧ ∃ w, K.KP i x pf ρ w)
  empty x pf ρ := by simp
  proverMoves x i pf ρ _ h s := by
    simp only [decide_eq_false_iff_not, not_and, not_exists] at h ⊢
    intro hi w hw
    exact h hi _ (K.next i x pf ρ s w hw)
  full x pf ρ h := by
    by_contra hdec
    have hacc : π.decision x pf ρ = true := by simpa using hdec
    simp only [decide_eq_false_iff_not, not_and, not_exists] at h
    obtain ⟨w, hw⟩ := K.accept x pf ρ hacc
    exact h hk w hw

open Classical in
/-- **R1 core (abstract).** Witness certificate + first-message factorization ⇒ Review
`KnowledgeSound` with a challenge-free first-message extractor and the same errors. -/
theorem knowledgeSound_of_witCert [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (ε : ℕ → Stmt → ℚ) (hε : ∀ x n, n < π.rounds → 0 ≤ ε (n + 1) x)
    (K : WitCert π ε) (hk : 0 < π.rounds) (D : Stmt → ProofString Sym len 1 → Wit)
    (hfact : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) w,
      K.KP 0 x pf ρ w → R x (D x (pf ⟨0, Nat.zero_lt_one⟩))) :
    π.KnowledgeSound R ε := by
  refine Bizook.Capstone.I01.knowledgeSound_of_fiber π R ε Unit
    (fun x pfs _ => D x (pfs ⟨0, hk⟩)) (K.toState hk) hε ?_
  intro x n hn T _ _ Aux P₁ P₂ t ht
  generalize hP : P₁ t = p at ht ⊢
  obtain ⟨pf, ρ, aux⟩ := p
  dsimp only at ht ⊢
  have hg : ∀ r : Rand (n + 1), (pf.glue (P₂ aux r)) ⟨0, hk⟩ = pf ⟨0, Nat.succ_pos n⟩ :=
    fun r => glue_apply_lt _ _ _ (Nat.succ_pos n)
  refine le_trans (prob_le_of_imp _ (fun rc : Rand (n + 1) × Unit =>
      decide (∃ w, ¬ K.KP n x pf ρ (K.extV n x pf (ρ.snoc rc.1) w) ∧
        K.KV (n + 1) x pf (ρ.snoc rc.1) w)) ?_)
    ((prob_prod_unit (fun r : Rand (n + 1) => decide (∃ w, ¬ K.KP n x pf ρ
      (K.extV n x pf (ρ.snoc r) w) ∧ K.KV (n + 1) x pf (ρ.snoc r) w))).le.trans
      (K.bound x n hn pf ρ))
  intro rc hrc
  simp only [hg rc.1, WitCert.toState, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hrc
  obtain ⟨hnotR, -, w, hw⟩ := hrc
  apply decide_eq_true
  refine ⟨w, fun hKP => ?_, hw⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- round 1: the factorization turns a true prior state into a valid decoded first message
    subst h0
    exact hnotR (hfact x pf ρ _ hKP)
  · -- later rounds: the prior state was false by the conditioning event
    simp only [WitCert.toState, decide_eq_false_iff_not, not_and, not_exists] at ht
    exact ht hpos _ hKP

end G04Prep.Transfer

#print axioms G04Prep.Transfer.WitCert.toState
#print axioms G04Prep.Transfer.knowledgeSound_of_witCert
#check @G04Prep.Transfer.knowledgeSound_of_witCert
