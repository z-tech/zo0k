import Review.IOPContract
import Bizook.Capstone.Work.I01

/-! G03_smallmask_review scratch: VERBATIM copy of evidence/G03_recursive_soundness/ChainLaw.lean (sha256 afd19558…), namespace G03RS -> G03SMRChain, re-run against the small-mask claim chain (the statements are protocol-agnostic). Original header follows. G03_recursive_soundness scratch (EVIDENCE ONLY; not a repo module, not a frozen interface).

Part A (`namespace G03SMRChain`, sections Seq/Prob/Native) is a VERBATIM copy of the G04 dossier scratch
`evidence/G04_prep/NativeRoute.lean` (sha256 7ccfc81c…f65466), lines from `namespace G04Prep` to
`end Native`, with the namespace renamed `G04Prep` -> `G03RS`. It is copied (not imported) because
scratch files are not Lake modules.

Part B (new here): a CLAIM CHAIN `C 1, …, C k` (claim after challenge `j`, a function of the prefix
`Π₁..Πⱼ, ρ₁..ρⱼ`) with `C k = decision` yields
* `terminalLaw_of_chain`: the G04 `TerminalLaw` for `chainBad C` (`bad₀ = C₁`, `bad_j = ¬C_j ∧ C_{j+1}`),
  with NO protocol-specific input (S05 is automatic for a chain whose last claim is the decision);
* `hbound_of_chain`: F3's per-round hypothesis reduces to (i) the round-1 EXTRACTION bound
  `¬R x (D x Π₁) → Pr_{ρ₁}[C₁] ≤ κ₁` and (ii) LOCAL transitions `C_n = false → Pr_{ρ_{n+1}}[C_{n+1}] ≤ κ_{n+1}`
  for every prefix (no earlier-bad or ¬Valid hypothesis needed for n ≥ 1);
* `knowledgeSound_of_claimChain`: the exact contract `KnowledgeSound` from (i)+(ii)+`C k = decision`,
  with the first-message extractor `fun x Π _ => D x (Π 0)` and coins `Unit`.
No sorry; see ChainLaw.out for `#print axioms`. -/

open IOPContract

namespace G03SMRChain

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

/-! ## Part B: claim chains (new) -/

section Chain

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- Bad events of a claim chain: `bad 0 = C 1`, `bad (j+1) = ¬C (j+1) ∧ C (j+2)`. `C j` is the claim
after challenge `j`, evaluated on the length-`j` prefix. -/
def chainBad (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) :
    (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool
  | 0, x, pf, ρ => C 1 x pf ρ
  | j + 1, x, pf, ρ =>
      !(C (j + 1) x (pf.take (j + 1) (Nat.le_succ _)) (ρ.take (j + 1) (Nat.le_succ _))) &&
        C (j + 2) x pf ρ

theorem take_take {α : ℕ → Type} {n a b : ℕ} (s : Seq α n) (ha : a ≤ n) (hb : b ≤ a) :
    (s.take a ha).take b hb = s.take b (le_trans hb ha) := rfl

open Classical in
/-- **S05 is automatic for a claim chain.** If the last claim is the decision bit, acceptance forces
some chain bad event (first index at which the claim is true). No protocol input. -/
theorem terminalLaw_of_chain (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ) :
    TerminalLaw π R D (chainBad C) hk := by
  intro x pf ρ hacc
  right
  let P : ℕ → Prop := fun i => ∃ h : i ≤ π.rounds, 1 ≤ i ∧ C i x (pf.take i h) (ρ.take i h) = true
  have hP : ∃ i, P i := ⟨π.rounds, le_rfl, hk, by rw [hlast]; exact hacc⟩
  obtain ⟨i, hPi, hmin⟩ : ∃ i, P i ∧ ∀ i' < i, ¬ P i' :=
    ⟨Nat.find hP, Nat.find_spec hP, fun i' h => Nat.find_min hP h⟩
  obtain ⟨hle, h1, hC⟩ := hPi
  rcases i with _ | _ | j
  · omega
  · exact ⟨⟨0, hk⟩, hC⟩
  · have hjk : j + 1 < π.rounds := by omega
    refine ⟨⟨j + 1, hjk⟩, ?_⟩
    have hprev : C (j + 1) x (pf.take (j + 1) (by omega)) (ρ.take (j + 1) (by omega)) = false := by
      have := hmin (j + 1) (by omega)
      simp only [P, not_exists, not_and] at this
      simpa using this (by omega) (by omega)
    simp only [chainBad, take_take, hprev, Bool.not_false, Bool.true_and]
    exact hC

/-- **F3's per-round hypothesis from a claim chain.** Round 1 needs the extraction bound; every later
round only a LOCAL transition bound (claim false before ⇒ next claim unlikely), for every prefix. -/
theorem hbound_of_chain (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
    [∀ j, Fintype (Rand j)]
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (κ : ℕ → Stmt → ℚ) (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) →
        prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    ∀ x n, n < π.rounds →
      ∀ (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n),
        ¬ R x (D x (pf ⟨0, Nat.succ_pos n⟩)) →
        (∀ j : Fin n, chainBad C j.val x (pf.take (j.val + 1)
          (Nat.lt_of_lt_of_le j.isLt (Nat.le_succ n))) (ρ.take (j.val + 1) j.isLt) = false) →
        prob (fun r : Rand (n + 1) => chainBad C n x pf (ρ.snoc r)) ≤ κ (n + 1) x := by
  intro x n hn pf ρ hR _
  rcases n with _ | m
  · exact h1 x pf ρ hR
  · have hρ : ∀ r : Rand (m + 2), (ρ.snoc r).take (m + 1) (Nat.le_succ _) = ρ := fun r =>
      (take_snoc_of_le ρ r le_rfl).trans (take_self ρ)
    by_cases hc : C (m + 1) x (pf.take (m + 1) (Nat.le_succ _)) ρ = true
    · refine le_trans (prob_le_of_imp _ (fun _ => false) ?_)
        (by rw [prob_const_false]; exact hκ x (m + 1) hn)
      intro r hr
      simp only [chainBad, hρ r, hc, Bool.not_true, Bool.false_and] at hr
      exact hr
    · have hc' : C (m + 1) x (pf.take (m + 1) (Nat.le_succ _)) ρ = false := by simpa using hc
      refine le_trans (prob_le_of_imp _ (fun r => C (m + 2) x pf (ρ.snoc r)) ?_)
        (hstep x m hn pf ρ hc')
      intro r hr
      simp only [chainBad, hρ r, Bool.and_eq_true] at hr
      exact hr.2

/-- **Knowledge soundness from a claim chain** (G04 F3 instantiated with `chainBad`). Extractor
`fun x Π _ => D x (Π 0)`, coins `Unit`, state `nativeState … (chainBad C) …`. -/
theorem knowledgeSound_of_claimChain [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (κ : ℕ → Stmt → ℚ) (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) →
        prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    π.KnowledgeSound R κ :=
  knowledgeSound_of_firstMessage_badEvents π R D (chainBad C) hk
    (terminalLaw_of_chain π R D hk C hlast) κ hκ
    (hbound_of_chain π R D C κ hκ h1 hstep)

end Chain

end G03SMRChain

#print axioms G03SMRChain.terminalLaw_of_chain
#print axioms G03SMRChain.hbound_of_chain
#print axioms G03SMRChain.knowledgeSound_of_claimChain
#check @G03SMRChain.knowledgeSound_of_claimChain
