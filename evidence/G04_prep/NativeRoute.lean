import Review.IOPContract
import Bizook.Capstone.Work.I01

/-! G04 pre-research scratch (evidence only; NOT a repo module, NOT a frozen interface).

Checks, against the frozen `Review/IOPContract.lean`, that:

1. `afterProver_zero_eq_false`: in EVERY contract state function, the state right after the
   first prover message is false, for every statement and every first message. So no proof
   string can make the state true before the first challenge; round 1 must pay for
   extraction of the first message.
2. `glue_apply_lt`: the full proof strings handed to `E` agree with the malicious prefix on
   every index below `n+1`. An extractor that reads only `Π₁` therefore sees a prefix-fixed
   value, whatever the adaptive continuation `P₂` does.
3. `knowledgeSound_of_firstMessage_badEvents`: a generic sufficient condition for
   `IOP.KnowledgeSound` (route R2 skeleton). Inputs: a decoder `D` of the FIRST proof string
   only, a family of challenge-indexed bad events `bad n` (functions of the prefix
   `Π₁..Πₙ₊₁, ρ₁..ρₙ₊₁` only), a terminal law (acceptance with invalid decoded witness
   forces some bad event) and fixed-prefix bounds on each fresh bad event. The extractor is
   `fun x Π _ => D x (Π 0)` with coins `Unit`; the state is
   `[i > 0] ∧ (R x (D x Π₁) ∨ ∃ j < i, bad j)`; empty = false for every statement.
4. `searchExtractor_fail_iff`, `knowledgeSound_of_soundness_searchExtractor`: the contract's
   `E` type admits a witness-SEARCHING extractor (no efficiency clause), which fails only
   outside the language; with it, plain round-by-round SOUNDNESS for statements outside the
   language already yields `KnowledgeSound`. The allowed-extractor restriction is therefore a
   scaffold policy that G05/G06 must freeze as a named definition; the contract does not
   enforce it.

No sorry, no axioms beyond the standard three (see NativeRoute.out). -/

open IOPContract

namespace G04Prep

/-! ## Sequence lemmas -/

section Seq
variable {α : ℕ → Type}

theorem glue_apply_lt {i n : ℕ} (s : Seq α i) (rest : (j : Fin n) → i ≤ j.val → α (j.val + 1))
    (j : Fin n) (h : j.val < i) : s.glue rest j = s ⟨j.val, h⟩ := by
  simp [Seq.glue, h]

theorem snoc_apply_lt {i : ℕ} (s : Seq α i) (a : α (i + 1)) (j : Fin (i + 1)) (h : j.val < i) :
    s.snoc a j = s ⟨j.val, h⟩ := by
  simp only [Seq.snoc, Fin.snoc, h, dite_true, cast_eq]
  rfl

theorem take_snoc_of_le {i m : ℕ} (s : Seq α i) (a : α (i + 1)) (hm : m ≤ i) :
    (s.snoc a).take m (Nat.le_succ_of_le hm) = s.take m hm := by
  funext j
  exact snoc_apply_lt s a _ (Nat.lt_of_lt_of_le j.isLt hm)

theorem take_self {n : ℕ} (s : Seq α n) : s.take n le_rfl = s := rfl

end Seq

/-! ## Finite uniform probability helpers -/

section Prob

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

theorem prob_const_false {Ω : Type} [Fintype Ω] : prob (fun _ : Ω => false) = 0 := by
  simp [prob]

end Prob

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-! ## 1. The state after the first prover message is always false -/

theorem afterProver_zero_eq_false (π : IOP Stmt Wit Sym len Rand Coins) (S : π.StateFunction)
    (hk : 0 < π.rounds) (x : Stmt) (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) :
    S.afterProver x 0 pf ρ = false := by
  have hpf : pf = Seq.snoc (fun j => Fin.elim0 j) (pf ⟨0, Nat.zero_lt_one⟩) := by
    funext j
    fin_cases j
    simp [Seq.snoc, Fin.snoc]
  rw [hpf]
  exact S.proverMoves x 0 _ ρ hk (S.empty x _ ρ) _

/-! ## 3. Native first-message route (R2 skeleton) -/

section Native

variable (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
  [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
  (bad : (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool)

/-- Some bad event at a challenge index `j < m` (contract round `j + 1`) on the prefix. -/
def badBefore (x : Stmt) {p q : ℕ} (m : ℕ) (pf : Seq (ProofString Sym len) p) (ρ : Seq Rand q)
    (hp : m ≤ p) (hq : m ≤ q) : Bool :=
  decide (∃ j : Fin m, bad j.val x (pf.take (j.val + 1) (Nat.lt_of_lt_of_le j.isLt hp))
    (ρ.take (j.val + 1) (Nat.lt_of_lt_of_le j.isLt hq)) = true)

/-- The decoded first message is a valid witness. -/
def firstValid (x : Stmt) {i : ℕ} (pf : Seq (ProofString Sym len) i) (h : 0 < i) : Bool :=
  decide (R x (D x (pf ⟨0, h⟩)))

/-- Terminal law consumed by `full`: acceptance with an invalid decoded first message forces
some bad event (this is task S05's content for a concrete protocol). -/
def TerminalLaw (hk : 0 < π.rounds) : Prop :=
  ∀ x pf ρ, π.decision x pf ρ = true →
    R x (D x (pf ⟨0, hk⟩)) ∨
      ∃ j : Fin π.rounds, bad j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true

/-- The native contract state: false before the first challenge; afterwards true iff the
decoded first message is valid or a bad event has occurred at some earlier challenge. -/
def nativeState (hk : 0 < π.rounds) (hterm : TerminalLaw π R D bad hk) : π.StateFunction where
  afterVerifier x i pf ρ :=
    if h : 0 < i then firstValid R D x pf h || badBefore bad x i pf ρ le_rfl le_rfl else false
  afterProver x i pf ρ :=
    if h : 0 < i then
      firstValid R D x pf (Nat.succ_pos i) || badBefore bad x i pf ρ (Nat.le_succ i) le_rfl
    else false
  empty x pf ρ := by simp
  proverMoves x i pf ρ _ h s := by
    by_cases h0 : 0 < i
    · have hfirst : firstValid R D x (pf.snoc s) (Nat.succ_pos i) = firstValid R D x pf h0 := by
        simp only [firstValid, snoc_apply_lt pf s ⟨0, Nat.succ_pos i⟩ h0]
      have hbad : badBefore bad x i (pf.snoc s) ρ (Nat.le_succ i) le_rfl =
          badBefore bad x i pf ρ le_rfl le_rfl := by
        unfold badBefore
        congr 1
        apply propext
        refine exists_congr fun j => ?_
        rw [take_snoc_of_le pf s (Nat.lt_of_lt_of_le j.isLt le_rfl)]
      simp only [h0, dite_true] at h ⊢
      rw [hfirst, hbad]
      exact h
    · simp [h0]
  full x pf ρ h := by
    by_contra hdec
    have hacc : π.decision x pf ρ = true := by simpa using hdec
    apply absurd h
    simp only [hk, dite_true, Bool.or_eq_false_iff, not_and, Bool.not_eq_false]
    intro hv
    rcases hterm x pf ρ hacc with hR | ⟨j, hj⟩
    · simp [firstValid, hR] at hv
    · simp only [badBefore, decide_eq_true_eq]
      exact ⟨j, hj⟩

/-- **R2 skeleton.** First-message extractor plus prefix-fixed bad events give the exact
contract `KnowledgeSound`, through I01's `knowledgeSound_of_fiber`. -/
theorem knowledgeSound_of_firstMessage_badEvents [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (hk : 0 < π.rounds) (hterm : TerminalLaw π R D bad hk)
    (κ : ℕ → Stmt → ℚ) (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (hbound : ∀ x n, n < π.rounds →
      ∀ (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n),
        ¬ R x (D x (pf ⟨0, Nat.succ_pos n⟩)) →
        (∀ j : Fin n, bad j.val x (pf.take (j.val + 1) (Nat.lt_of_lt_of_le j.isLt (Nat.le_succ n)))
          (ρ.take (j.val + 1) j.isLt) = false) →
        prob (fun r : Rand (n + 1) => bad n x pf (ρ.snoc r)) ≤ κ (n + 1) x) :
    π.KnowledgeSound R κ := by
  refine Bizook.Capstone.I01.knowledgeSound_of_fiber π R κ Unit
    (fun x pfs _ => D x (pfs ⟨0, hk⟩)) (nativeState π R D bad hk hterm) hκ ?_
  intro x n hn T _ _ Aux P₁ P₂ t ht
  generalize hP : P₁ t = p at ht ⊢
  obtain ⟨pf, ρ, aux⟩ := p
  dsimp only at ht ⊢
  -- the extractor's view of the glued strings is the prefix's first string
  have hg : ∀ r : Rand (n + 1), (pf.glue (P₂ aux r)) ⟨0, hk⟩ = pf ⟨0, Nat.succ_pos n⟩ :=
    fun r => glue_apply_lt _ _ _ (Nat.succ_pos n)
  by_cases hR : R x (D x (pf ⟨0, Nat.succ_pos n⟩))
  · -- valid decoded first message: the event is impossible
    refine le_trans (prob_le_of_imp _ (fun _ => false) ?_) (by rw [prob_const_false]; exact hκ x n hn)
    intro rc hrc
    simp only [hg rc.1, hR, decide_true, Bool.not_true, Bool.false_and] at hrc
    exact absurd hrc Bool.false_ne_true
  · -- earlier bad events are excluded by the prefix state being false
    have hprev : ∀ j : Fin n, bad j.val x (pf.take (j.val + 1)
        (Nat.lt_of_lt_of_le j.isLt (Nat.le_succ n))) (ρ.take (j.val + 1) j.isLt) = false := by
      intro j
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have ht' := ht
      simp only [nativeState, hn0, dite_true, Bool.or_eq_false_iff, badBefore,
        decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at ht'
      exact ht'.2 j
    refine le_trans (prob_le_of_imp _ (fun rc : Rand (n + 1) × Unit => bad n x pf (ρ.snoc rc.1)) ?_)
      ((prob_prod_unit (fun r : Rand (n + 1) => bad n x pf (ρ.snoc r))).le.trans
        (hbound x n hn pf ρ hR hprev))
    intro rc hrc
    simp only [hg rc.1, nativeState, Nat.succ_pos, dite_true, firstValid, hR, decide_false,
      Bool.not_false, Bool.true_and, Bool.false_or, badBefore, decide_eq_true_eq] at hrc
    obtain ⟨⟨j, hj⟩, hbadj⟩ := hrc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exfalso
      have hρj : (ρ.snoc rc.1).take (j + 1) (Nat.lt_of_lt_of_le hj le_rfl) =
          ρ.take (j + 1) hlt := take_snoc_of_le ρ rc.1 hlt
      rw [hρj] at hbadj
      have := hprev ⟨j, hlt⟩
      simp only at this
      rw [this] at hbadj
      exact Bool.false_ne_true hbadj
    · subst heq
      exact hbadj

end Native

/-! ## 4. The contract admits a witness-searching extractor (policy, not contract) -/

open Classical in
/-- The witness-SEARCHING extractor: ignores the proof strings and coins. Its type is exactly
the contract's `E`. Scaffold policy forbids it (I04 hints); the contract does not. -/
noncomputable def searchExtractor [Inhabited Wit] (R : Stmt → Wit → Prop) {k : ℕ} :
    Stmt → Seq (ProofString Sym len) k → Unit → Wit :=
  fun x _ _ => if h : ∃ w, R x w then h.choose else default

open Classical in
theorem searchExtractor_fail_iff [Inhabited Wit] (R : Stmt → Wit → Prop) {k : ℕ} (x : Stmt)
    (pf : Seq (ProofString Sym len) k) :
    ¬ R x (searchExtractor (Sym := Sym) (len := len) R x pf ()) ↔ ¬ ∃ w, R x w := by
  unfold searchExtractor
  by_cases h : ∃ w, R x w
  · simp only [h, dite_true, not_true_eq_false, iff_false, not_not]
    exact h.choose_spec
  · simp only [h, dite_false, not_false_eq_true, iff_true]
    exact fun hR => h ⟨_, hR⟩

open Classical in
/-- **The search loophole, formally.** ANY contract state function `S` whose fresh transitions
are bounded for statements OUTSIDE the language (plain round-by-round soundness, no extraction)
already gives the contract's `KnowledgeSound`, with the witness-searching extractor. Hence the
contract type alone does not force knowledge extraction from proof strings: G04 must freeze the
permitted extractor as a named definition and S06 must prove the bound for THAT extractor. -/
theorem knowledgeSound_of_soundness_searchExtractor [Inhabited Wit]
    [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (S : π.StateFunction) (κ : ℕ → Stmt → ℚ) (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (hsound : ∀ x, (¬ ∃ w, R x w) → ∀ n, n < π.rounds →
      ∀ (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n),
        S.afterProver x n pf ρ = false →
        prob (fun r : Rand (n + 1) => S.afterVerifier x (n + 1) pf (ρ.snoc r)) ≤ κ (n + 1) x) :
    π.KnowledgeSound R κ := by
  refine Bizook.Capstone.I01.knowledgeSound_of_fiber π R κ Unit
    (searchExtractor (Sym := Sym) (len := len) R) S hκ ?_
  intro x n hn T _ _ Aux P₁ P₂ t ht
  by_cases hL : ∃ w, R x w
  · -- in the language the search never fails, so the event is empty
    refine le_trans (prob_le_of_imp _ (fun _ => false) ?_) (by rw [prob_const_false]; exact hκ x n hn)
    intro rc hrc
    have hok : R x (searchExtractor (Sym := Sym) (len := len) R x
        ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1)) rc.2) := by
      have := (searchExtractor_fail_iff (Sym := Sym) (len := len) R x
        ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1))).not.mpr (not_not.mpr hL)
      simpa using this
    simp only [hok, decide_true, Bool.not_true, Bool.false_and] at hrc
    exact absurd hrc Bool.false_ne_true
  · -- outside the language the event is the plain soundness transition
    refine le_trans (prob_le_of_imp _ (fun rc : Rand (n + 1) × Unit =>
        S.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc rc.1)) ?_)
      ((prob_prod_unit (fun r : Rand (n + 1) =>
        S.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc r))).le.trans
        (hsound x hL n hn (P₁ t).1 (P₁ t).2.1 ht))
    intro rc hrc
    simp only [Bool.and_eq_true] at hrc
    exact hrc.2

end G04Prep

#print axioms G04Prep.afterProver_zero_eq_false
#print axioms G04Prep.glue_apply_lt
#print axioms G04Prep.nativeState
#print axioms G04Prep.knowledgeSound_of_firstMessage_badEvents
#print axioms G04Prep.searchExtractor_fail_iff
#print axioms G04Prep.knowledgeSound_of_soundness_searchExtractor
#check @G04Prep.knowledgeSound_of_soundness_searchExtractor
#check @G04Prep.knowledgeSound_of_firstMessage_badEvents
#check @G04Prep.TerminalLaw
#check @G04Prep.nativeState
#check @G04Prep.afterProver_zero_eq_false
