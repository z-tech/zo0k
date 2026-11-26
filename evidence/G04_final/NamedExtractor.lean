import Review.IOPContract
import Bizook.Capstone.Work.I01

/-! G04_final scratch (EVIDENCE ONLY; not a repo module, not a frozen interface; PROVISIONAL, G04
cannot be integrated before G03 closes).

Part A+B (`namespace G04Final`, sections Seq/Prob/Native/Chain) are a VERBATIM copy of
`evidence/G03_recursive_soundness/ChainLaw.lean` (sha256 afd19558…50b9) lines 22–307, with the namespace
renamed `G03RS` -> `G04Final`. (ChainLaw Part A is itself a verbatim copy of the G04 dossier scratch
`evidence/G04_prep/NativeRoute.lean`.) Copied, not imported, because scratch files are not Lake modules.

Part C (new): the NAMED-extractor target form proposed for G06 (`KnowledgeSoundWith`): definitionally the
body of `IOP.KnowledgeSound` for given coins, extractor and state; `KnowledgeSound ↔ ∃ C E S, KnowledgeSoundWith`
by `Iff.rfl`; the R2 skeleton and the claim-chain theorem restated so that they conclude the NAMED target
for the first-message extractor and the native chain state (not merely the existential).

Part D (new): extractor ACCESS lemmas for the first-message extractor (glued adaptive continuations,
later strings and coins are irrelevant).

Part E (new): an abstract model of `E_B` (SPEC v3 §7.3): per-column explicit decoder `decCol`, common
agreement check, witness projection `wpart`, total default. Proved: AGR (`anaDec y = some V → E_B = wpart V`)
from decoder completeness (DC) and the radius relation `n ≤ need + e` only, and EXACT equality
`E_B = (anaDec y).elim dflt wpart` with the analysis decoder `anaDec` (Classical, used only inside claims).
Then the round-1 extraction bound is derived from analysis-decoder statements, and the named target is
concluded for `E_B` itself (`knowledgeSoundWith_EB_of_claimChain`).
The instantiation with ArkLib `BerlekampWelch.decoder` (DC = `decoder_eq_some`) and the novel-basis code is
NOT done here (C07/I04). No sorry; axioms printed at the end (NamedExtractor.out). -/

open IOPContract

namespace G04Final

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


/-! ## Part C (new): the named-extractor target form (proposed G04-D3 for G06) -/

section Named

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- The body of `IOP.KnowledgeSound` for GIVEN extractor coins `C`, extractor `E` and state `S`.
No new semantics: `KnowledgeSound ↔ ∃ C E S, KnowledgeSoundWith …` is `Iff.rfl`. -/
def KnowledgeSoundWith (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ)
    (C : Type) [Fintype C] (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
    (S : π.StateFunction) : Prop :=
  ∀ (x : Stmt) (n : ℕ), n < π.rounds →
    ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
      (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
      (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
        ProofString Sym len (j.val + 1)),
      condProb (Ω := T × Rand (n + 1) × C)
        (fun ω =>
          !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
            S.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
        (fun ω => !S.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
        ≤ κ (n + 1) x

/-- The contract predicate is EXACTLY the existential closure of the named target (definitional). -/
theorem knowledgeSound_iff_exists_with (π : IOP Stmt Wit Sym len Rand Coins)
    [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ) :
    π.KnowledgeSound R κ ↔
      ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
        (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit) (S : π.StateFunction),
        KnowledgeSoundWith π R κ C E S :=
  Iff.rfl

/-- The named target implies the contract (no change of contract or target). -/
theorem KnowledgeSoundWith.toKnowledgeSound {π : IOP Stmt Wit Sym len Rand Coins}
    [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    {R : Stmt → Wit → Prop} [∀ x w, Decidable (R x w)] {κ : ℕ → Stmt → ℚ}
    {C : Type} [Fintype C] [Nonempty C] {E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit}
    {S : π.StateFunction} (h : KnowledgeSoundWith π R κ C E S) : π.KnowledgeSound R κ :=
  ⟨C, inferInstance, inferInstance, E, S, h⟩

/-- I01's `knowledgeSound_of_fiber`, concluding the NAMED target (same proof, via I01's
`rbr_round_condProb_le_of_fiber`). -/
theorem knowledgeSoundWith_of_fiber (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) (C : Type) [Fintype C]
    (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit) (S : IOP.StateFunction π)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h : ∀ (x : Stmt) (n : ℕ), n < π.rounds →
      ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
        (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
        (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
          ProofString Sym len (j.val + 1)) (t : T),
        S.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
        prob (fun rc : Rand (n + 1) × C =>
          !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1)) rc.2)) &&
            S.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc rc.1)) ≤ κ (n + 1) x) :
    KnowledgeSoundWith π R κ C E S :=
  fun x n hn T _ _ Aux P₁ P₂ =>
    Bizook.Capstone.I01.rbr_round_condProb_le_of_fiber π R E S x n P₁ P₂ (hκ x n hn)
      fun t ht => h x n hn T Aux P₁ P₂ t ht

/-- The first-message extractor: reads ONLY `Π₁`; no challenge argument exists in its type; coins `Unit`. -/
def firstMessageExtractor (π : IOP Stmt Wit Sym len Rand Coins) (D : Stmt → ProofString Sym len 1 → Wit)
    (hk : 0 < π.rounds) : Stmt → Seq (ProofString Sym len) π.rounds → Unit → Wit :=
  fun x pfs _ => D x (pfs ⟨0, hk⟩)

/-- **R2 skeleton, named form.** As `knowledgeSound_of_firstMessage_badEvents`, but concluding the
named target for `firstMessageExtractor π D hk` and `nativeState π R D bad hk hterm`. -/
theorem knowledgeSoundWith_of_firstMessage_badEvents [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit)
    (bad : (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool)
    (hk : 0 < π.rounds) (hterm : TerminalLaw π R D bad hk)
    (κ : ℕ → Stmt → ℚ) (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (hbound : ∀ x n, n < π.rounds →
      ∀ (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n),
        ¬ R x (D x (pf ⟨0, Nat.succ_pos n⟩)) →
        (∀ j : Fin n, bad j.val x (pf.take (j.val + 1) (Nat.lt_of_lt_of_le j.isLt (Nat.le_succ n)))
          (ρ.take (j.val + 1) j.isLt) = false) →
        prob (fun r : Rand (n + 1) => bad n x pf (ρ.snoc r)) ≤ κ (n + 1) x) :
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk) (nativeState π R D bad hk hterm) := by
  refine knowledgeSoundWith_of_fiber π R κ Unit (firstMessageExtractor π D hk)
    (nativeState π R D bad hk hterm) hκ ?_
  intro x n hn T _ _ Aux P₁ P₂ t ht
  generalize hP : P₁ t = p at ht ⊢
  obtain ⟨pf, ρ, aux⟩ := p
  dsimp only [firstMessageExtractor] at ht ⊢
  have hg : ∀ r : Rand (n + 1), (pf.glue (P₂ aux r)) ⟨0, hk⟩ = pf ⟨0, Nat.succ_pos n⟩ :=
    fun r => glue_apply_lt _ _ _ (Nat.succ_pos n)
  by_cases hR : R x (D x (pf ⟨0, Nat.succ_pos n⟩))
  · refine le_trans (prob_le_of_imp _ (fun _ => false) ?_) (by rw [prob_const_false]; exact hκ x n hn)
    intro rc hrc
    simp only [hg rc.1, hR, decide_true, Bool.not_true, Bool.false_and] at hrc
    exact absurd hrc Bool.false_ne_true
  · have hprev : ∀ j : Fin n, bad j.val x (pf.take (j.val + 1)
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

/-- **Claim chain, named form** (`knowledgeSound_of_claimChain` concluding the named target).
State: `nativeState π R D (chainBad C) hk (terminalLaw_of_chain π R D hk C hlast)`. -/
theorem knowledgeSoundWith_of_claimChain [∀ j, Fintype (Rand j)]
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
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad C) hk (terminalLaw_of_chain π R D hk C hlast)) :=
  knowledgeSoundWith_of_firstMessage_badEvents π R D (chainBad C) hk
    (terminalLaw_of_chain π R D hk C hlast) κ hκ
    (hbound_of_chain π R D C κ hκ h1 hstep)

/-! ## Part D (new): extractor access for the first-message extractor -/

/-- Adaptive continuations are invisible: at every round index `n`, the extractor applied to the
glued strings equals `D` of the malicious prefix's FIRST string. -/
theorem firstMessageExtractor_glue (π : IOP Stmt Wit Sym len Rand Coins)
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds) (x : Stmt) {n : ℕ}
    (pf : Seq (ProofString Sym len) (n + 1))
    (rest : (j : Fin π.rounds) → n + 1 ≤ j.val → ProofString Sym len (j.val + 1)) (c : Unit) :
    firstMessageExtractor π D hk x (pf.glue rest) c = D x (pf ⟨0, Nat.succ_pos n⟩) := by
  simp only [firstMessageExtractor]
  rw [glue_apply_lt pf rest ⟨0, hk⟩ (Nat.succ_pos n)]

/-- Only `Π₁` matters: strings `Π₂..Π_k` and the coins are irrelevant. -/
theorem firstMessageExtractor_congr (π : IOP Stmt Wit Sym len Rand Coins)
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds) (x : Stmt)
    (pfs pfs' : Seq (ProofString Sym len) π.rounds) (c c' : Unit)
    (h : pfs ⟨0, hk⟩ = pfs' ⟨0, hk⟩) :
    firstMessageExtractor π D hk x pfs c = firstMessageExtractor π D hk x pfs' c' := by
  simp only [firstMessageExtractor, h]

end Named

/-! ## Part E (new): abstract `E_B` (explicit decoder) and agreement with the analysis decoder -/

section Decoder

variable {F : Type} [DecidableEq F] {n m K : ℕ}

/-- Rows on which every column of the interleaved codeword `Enc^m V` agrees with the word `y`
(rows `Fin n`, columns `Fin m`; cell `x·m + c` of `Π₁` is `y x c` after the I03 reshape). -/
def agreeSet (enc : (Fin K → F) → Fin n → F) (V : Fin m → Fin K → F) (y : Fin n → Fin m → F) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ c, enc (V c) x = y x c

/-- `Close^m_δ(Enc V, y)` with `need = ⌈n(1−δ)⌉` (SPEC §3.1). -/
def Close (enc : (Fin K → F) → Fin n → F) (need : ℕ) (V : Fin m → Fin K → F)
    (y : Fin n → Fin m → F) : Prop :=
  need ≤ (agreeSet enc V y).card

open Classical in
/-- The ANALYSIS decoder `dec^m_δ` (Classical; used only inside claims, never by the extractor). -/
noncomputable def anaDec (enc : (Fin K → F) → Fin n → F) (need : ℕ) (y : Fin n → Fin m → F) :
    Option (Fin m → Fin K → F) :=
  if h : ∃ V, Close enc need V y then some h.choose else none

/-- Hamming distance of one column. -/
def colDist (enc : (Fin K → F) → Fin n → F) (v : Fin K → F) (z : Fin n → F) : ℕ :=
  (Finset.univ.filter fun x => enc v x ≠ z x).card

/-- Column `c` of the word. -/
def col (y : Fin n → Fin m → F) (c : Fin m) : Fin n → F := fun x => y x c

/-- Explicit decoding of every column (FAIL = `none` if some column fails). -/
def decAll (decCol : (Fin n → F) → Option (Fin K → F)) (y : Fin n → Fin m → F) :
    Option (Fin m → Fin K → F) :=
  if h : ∀ c, (decCol (col y c)).isSome then some (fun c => (decCol (col y c)).get (h c)) else none

/-- **Abstract `E_B` core** (SPEC v3 §7.3): decode every column with the explicit decoder, check
common agreement `≥ need`, project the witness part; total default otherwise. Mentions no relation,
no challenge, no coin. (`decCol` returning a message vector models "decode + explicit `deg < K0`
check + novel-basis coefficients".) -/
def extractCore {W : Type} (decCol : (Fin n → F) → Option (Fin K → F))
    (enc : (Fin K → F) → Fin n → F) (need : ℕ) (wpart : (Fin m → Fin K → F) → W) (dflt : W)
    (y : Fin n → Fin m → F) : W :=
  match decAll decCol y with
  | some V => if need ≤ (agreeSet enc V y).card then wpart V else dflt
  | none => dflt

theorem colDist_le_of_close {enc : (Fin K → F) → Fin n → F} {need : ℕ} {V : Fin m → Fin K → F}
    {y : Fin n → Fin m → F} (hC : Close enc need V y) (c : Fin m) :
    colDist enc (V c) (col y c) + need ≤ n := by
  have hsub : (Finset.univ.filter fun x => enc (V c) x ≠ col y c x) ⊆
      Finset.univ \ agreeSet enc V y := by
    intro x hx
    have hx' : enc (V c) x ≠ y x c := (Finset.mem_filter.1 hx).2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, agreeSet, Finset.mem_filter, not_forall]
    exact ⟨c, hx'⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (agreeSet enc V y).card ≤ n := by
    simpa using Finset.card_le_univ (agreeSet enc V y)
  unfold colDist
  unfold Close at hC
  omega

theorem anaDec_some_close {enc : (Fin K → F) → Fin n → F} {need : ℕ} {y : Fin n → Fin m → F}
    {V : Fin m → Fin K → F} (h : anaDec enc need y = some V) : Close enc need V y := by
  classical
  unfold anaDec at h
  split_ifs at h with hex
  · cases h
    exact hex.choose_spec

theorem anaDec_none {enc : (Fin K → F) → Fin n → F} {need : ℕ} {y : Fin n → Fin m → F}
    (h : anaDec enc need y = none) : ¬ ∃ V, Close enc need V y := by
  classical
  unfold anaDec at h
  split_ifs at h with hex
  exact hex

/-- **AGR** (the only direction soundness needs): if the analysis decoder returns `V`, the explicit
extractor outputs `wpart V`. Hypotheses: decoder completeness (DC) at radius `e` and `n ≤ need + e`
(i.e. `e ≥ ⌊δn⌋` when `need = ⌈n(1−δ)⌉`). DC is what ArkLib `BerlekampWelch.decoder_eq_some` gives
under `2e < n−K+1` (C07 instantiation, not done here). -/
theorem extractCore_of_anaDec_some {W : Type} {decCol : (Fin n → F) → Option (Fin K → F)}
    {enc : (Fin K → F) → Fin n → F} {need e : ℕ} (wpart : (Fin m → Fin K → F) → W) (dflt : W)
    (hDC : ∀ v z, colDist enc v z ≤ e → decCol z = some v) (hrad : n ≤ need + e)
    {y : Fin n → Fin m → F} {V : Fin m → Fin K → F} (h : anaDec enc need y = some V) :
    extractCore decCol enc need wpart dflt y = wpart V := by
  have hC := anaDec_some_close h
  have hcol : ∀ c, decCol (col y c) = some (V c) := fun c =>
    hDC _ _ (by have := colDist_le_of_close hC c; omega)
  have hall : decAll decCol y = some V := by
    have hs : ∀ c, (decCol (col y c)).isSome := fun c => by rw [hcol c]; rfl
    unfold decAll
    rw [dif_pos hs]
    congr 1
    funext c
    simp only [hcol c, Option.get_some]
  unfold extractCore
  rw [hall]
  simp only
  unfold Close at hC
  rw [if_pos hC]

/-- **Exact agreement with the analysis decoder**: `E_B = (anaDec y).elim dflt wpart` on every word. -/
theorem extractCore_eq_anaDec {W : Type} {decCol : (Fin n → F) → Option (Fin K → F)}
    {enc : (Fin K → F) → Fin n → F} {need e : ℕ} (wpart : (Fin m → Fin K → F) → W) (dflt : W)
    (hDC : ∀ v z, colDist enc v z ≤ e → decCol z = some v) (hrad : n ≤ need + e)
    (y : Fin n → Fin m → F) :
    extractCore decCol enc need wpart dflt y = (anaDec enc need y).elim dflt wpart := by
  cases h : anaDec enc need y with
  | some V => exact extractCore_of_anaDec_some wpart dflt hDC hrad h
  | none =>
    have hno := anaDec_none h
    simp only [Option.elim]
    unfold extractCore
    split
    · rename_i V _
      split_ifs with hc
      · exact absurd ⟨V, hc⟩ hno
      · rfl
    · rfl

end Decoder

/-! ## Part F (new): the named target for `E_B` itself -/

section EB

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  {F : Type} [DecidableEq F] {n m K : ℕ}

/-- `E_B` as a contract extractor: `firstMessageExtractor` of the explicit-decoder core composed with
the I03 cell reshape `rows : Π₁ ↦ (row x ↦ column c ↦ cell x·m+c)`. -/
def EB (π : IOP Stmt Wit Sym len Rand Coins) (hk : 0 < π.rounds)
    (rows : ProofString Sym len 1 → Fin n → Fin m → F)
    (decCol : (Fin n → F) → Option (Fin K → F)) (enc : (Fin K → F) → Fin n → F) (need : ℕ)
    (wpart : (Fin m → Fin K → F) → Wit) (dflt : Wit) :
    Stmt → Seq (ProofString Sym len) π.rounds → Unit → Wit :=
  firstMessageExtractor π (fun _ p => extractCore decCol enc need wpart dflt (rows p)) hk

/-- **Round 1 from analysis-decoder statements.** The protocol proves round 1 about `anaDec` (claim
`C 1` false when `anaDec = none`; `¬R x (wpart V) → Pr_τ[C 1] ≤ κ 1` when `anaDec = some V`); AGR
turns this into the round-1 hypothesis for the EXPLICIT extractor. -/
theorem round1_of_anaDec [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (rows : ProofString Sym len 1 → Fin n → Fin m → F)
    {decCol : (Fin n → F) → Option (Fin K → F)} {enc : (Fin K → F) → Fin n → F} {need e : ℕ}
    (wpart : (Fin m → Fin K → F) → Wit) (dflt : Wit)
    (hDC : ∀ v z, colDist enc v z ≤ e → decCol z = some v) (hrad : n ≤ need + e)
    (C1 : Stmt → Seq (ProofString Sym len) 1 → Seq Rand 1 → Bool) (κ1 : Stmt → ℚ)
    (hκ1 : ∀ x, 0 ≤ κ1 x)
    (hnone : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 1),
      anaDec enc need (rows (pf ⟨0, Nat.succ_pos 0⟩)) = none → C1 x pf ρ = false)
    (hsome : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) V,
      anaDec enc need (rows (pf ⟨0, Nat.succ_pos 0⟩)) = some V → ¬ R x (wpart V) →
        prob (fun r : Rand 1 => C1 x pf (ρ.snoc r)) ≤ κ1 x) :
    ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (extractCore decCol enc need wpart dflt (rows (pf ⟨0, Nat.succ_pos 0⟩))) →
        prob (fun r : Rand 1 => C1 x pf (ρ.snoc r)) ≤ κ1 x := by
  intro x pf ρ hR
  cases h : anaDec enc need (rows (pf ⟨0, Nat.succ_pos 0⟩)) with
  | none =>
    refine le_trans (prob_le_of_imp _ (fun _ => false) ?_) (by rw [prob_const_false]; exact hκ1 x)
    intro r hr
    rw [hnone x pf (ρ.snoc r) h] at hr
    exact hr
  | some V =>
    rw [extractCore_of_anaDec_some wpart dflt hDC hrad h] at hR
    exact hsome x pf ρ V h hR

/-- **The G06 named target for `E_B`, from a claim chain.** Remaining inputs are exactly the
protocol obligations: the chain `C` with `C k = decision` (P01/I03 for the decision), round 1 stated
about the analysis decoder (R01/R02 + C07), local transitions (I06/I07 with the R- and C-tasks), decoder
completeness `hDC` (C07, from ArkLib BW) and the radius relation `hrad` (F04). -/
theorem knowledgeSoundWith_EB_of_claimChain [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (hk : 0 < π.rounds)
    (rows : ProofString Sym len 1 → Fin n → Fin m → F)
    {decCol : (Fin n → F) → Option (Fin K → F)} {enc : (Fin K → F) → Fin n → F} {need e : ℕ}
    (wpart : (Fin m → Fin K → F) → Wit) (dflt : Wit)
    (hDC : ∀ v z, colDist enc v z ≤ e → decCol z = some v) (hrad : n ≤ need + e)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (κ : ℕ → Stmt → ℚ) (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (hnone : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 1),
      anaDec enc need (rows (pf ⟨0, Nat.succ_pos 0⟩)) = none → C 1 x pf ρ = false)
    (hsome : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) V,
      anaDec enc need (rows (pf ⟨0, Nat.succ_pos 0⟩)) = some V → ¬ R x (wpart V) →
        prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    KnowledgeSoundWith π R κ Unit (EB π hk rows decCol enc need wpart dflt)
      (nativeState π R (fun _ p => extractCore decCol enc need wpart dflt (rows p)) (chainBad C) hk
        (terminalLaw_of_chain π R (fun _ p => extractCore decCol enc need wpart dflt (rows p)) hk C hlast)) :=
  knowledgeSoundWith_of_claimChain π R (fun _ p => extractCore decCol enc need wpart dflt (rows p)) hk
    C hlast κ hκ
    (round1_of_anaDec R rows wpart dflt hDC hrad (C 1) (κ 1) (fun x => hκ x 0 hk) hnone hsome)
    hstep

end EB

end G04Final

#print axioms G04Final.knowledgeSound_iff_exists_with
#print axioms G04Final.KnowledgeSoundWith.toKnowledgeSound
#print axioms G04Final.knowledgeSoundWith_of_fiber
#print axioms G04Final.knowledgeSoundWith_of_firstMessage_badEvents
#print axioms G04Final.knowledgeSoundWith_of_claimChain
#print axioms G04Final.firstMessageExtractor_glue
#print axioms G04Final.firstMessageExtractor_congr
#print axioms G04Final.extractCore_of_anaDec_some
#print axioms G04Final.extractCore_eq_anaDec
#print axioms G04Final.round1_of_anaDec
#print axioms G04Final.knowledgeSoundWith_EB_of_claimChain
#print axioms G04Final.terminalLaw_of_chain
#print axioms G04Final.knowledgeSound_of_claimChain
#check @G04Final.KnowledgeSoundWith
#check @G04Final.knowledgeSoundWith_of_claimChain
#check @G04Final.extractCore_eq_anaDec
#check @G04Final.knowledgeSoundWith_EB_of_claimChain
