import Bizook

/-!
# H02 delta — the nine-size headline's RBR knowledge soundness has teeth (ordinary soundness ≤ 2^-100)

Independent auditor check (not a project deliverable). Run from the Lake root of the clean clone:
`lake env lean <repo>/evidence/H02/delta/SoundnessAll.lean`.

* The GENERIC part (`rbr_soundness`: any IOP of `Review/IOPContract.lean` with `π.KnowledgeSound R κ`,
  statement without witness ⇒ every fixed proof sequence is accepted with probability
  `≤ Σ_{j<k} κ_{j+1}(x)`) is copied VERBATIM from the H02 (r2) auditor's
  `evidence/H02/r2/Soundness.lean` (sections `SeqLemmas`, `exists_flip`, `prob_fst_dummy`, `swapAt`,
  `Main`) and re-checked here by the kernel; only the nine-size instantiation below is new.
* `profileAll_soundness`: at EVERY nine-size GF(2^128) profile (`16 ≤ k ≤ 24`, both modes), for every
  R1CS index and every public input WITHOUT a witness, every fixed proof sequence for the named Bizook
  verifier is accepted with probability `≤ 2^-100`.
* `cIdx` / `unsat_one` / `sat_zero`: a concrete index of the nine-size type (`p = 64`, any `q`) with
  a false statement `x = 1` and a true statement `x = 0`, so the soundness hypothesis is satisfiable
  at every size and the instance is not degenerate; `concrete_soundness` instantiates it at all nine
  sizes.
-/

open IOPContract

namespace H02DeltaSound
section SeqLemmas
variable {α : ℕ → Type}

theorem snoc_apply_lt' {i : ℕ} (s : Seq α i) (a : α (i + 1)) (j : Fin (i + 1)) (h : j.val < i) :
    s.snoc a j = s ⟨j.val, h⟩ := by
  simp only [Seq.snoc, Fin.snoc, h, dite_true, cast_eq]
  rfl

theorem take_succ_eq_snoc {k : ℕ} (s : Seq α k) (n : ℕ) (hn : n < k) :
    s.take (n + 1) hn = (s.take n hn.le).snoc (s ⟨n, hn⟩) := by
  funext j
  rcases Nat.lt_or_ge j.val n with hj | hj
  · rw [snoc_apply_lt' _ _ j hj]; rfl
  · have hjn : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst hjn
    simp only [Seq.snoc, Fin.snoc_last]
    rfl

end SeqLemmas

/-- discrete intermediate value: a Boolean sequence false at `0` and true at `k` flips somewhere -/
theorem exists_flip (f : ℕ → Bool) : ∀ k, f 0 = false → f k = true →
    ∃ n < k, f n = false ∧ f (n + 1) = true
  | 0, h0, hk => by simp [h0] at hk
  | k + 1, h0, hk => by
    by_cases h : f k = true
    · obtain ⟨n, hn, h1, h2⟩ := exists_flip f k h0 h
      exact ⟨n, by omega, h1, h2⟩
    · exact ⟨k, by omega, by simpa using h, hk⟩

/-- an event of the first coordinate has the same probability on `A × B` (`B` finite nonempty) -/
theorem prob_fst_dummy {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (e : A → Bool) :
    prob (fun z : A × B => e z.1) = prob e := by
  unfold prob
  have h := Bizook.Capstone.I01.FiberConditioning.card_filter_prod_fst (R := B)
    (fun a : A => e a = true)
  rw [h, Fintype.card_prod]
  have hB : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  push_cast
  rw [mul_div_mul_right _ _ hB]

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- the involution `(t, r) ↦ (t[n := r], t_n)` on `Seq Rand k × Rand (n+1)` -/
def swapAt {k n : ℕ} (hn : n < k) (tr : Seq Rand k × Rand (n + 1)) : Seq Rand k × Rand (n + 1) :=
  (Function.update tr.1 ⟨n, hn⟩ tr.2, tr.1 ⟨n, hn⟩)

theorem swapAt_involutive {k n : ℕ} (hn : n < k) : Function.Involutive (swapAt (Rand := Rand) hn) := by
  rintro ⟨t, r⟩
  simp [swapAt]

theorem take_update_lt {k n : ℕ} (hn : n < k) (t : Seq Rand k) (r : Rand (n + 1)) :
    Seq.take (Function.update t ⟨n, hn⟩ r) n hn.le = t.take n hn.le := by
  funext j
  simp only [Seq.take]
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem take_succ_update {k n : ℕ} (hn : n < k) (t : Seq Rand k) (r : Rand (n + 1)) :
    Seq.take (Function.update t ⟨n, hn⟩ r) (n + 1) hn = (t.take n hn.le).snoc r := by
  rw [take_succ_eq_snoc, take_update_lt]
  congr 1
  exact Function.update_self _ _ _

section Main
variable [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]

/-- **one round**: for a witness-free statement and a fixed proof sequence, the probability over
the FULL uniform challenge vector that the contract state flips at round `n + 1` is `≤ κ (n+1) x` -/
theorem flip_prob_le (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ) (C : Type) [Fintype C] [Nonempty C]
    (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit) (S : π.StateFunction)
    (hKS : ∀ (x : Stmt) (n : ℕ), n < π.rounds →
      ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
        (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
        (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
          ProofString Sym len (j.val + 1)),
        condProb (Ω := T × Rand (n + 1) × C)
          (fun ω =>
            !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
              S.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
          (fun ω => !S.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
          ≤ κ (n + 1) x)
    (x : Stmt) (hx : ∀ w, ¬ R x w) (pf : Seq (ProofString Sym len) π.rounds) (n : ℕ)
    (hn : n < π.rounds) :
    prob (fun ρ : Seq Rand π.rounds =>
      !S.afterProver x n (pf.take (n + 1) hn) (ρ.take n hn.le) &&
        S.afterVerifier x (n + 1) (pf.take (n + 1) hn) (ρ.take (n + 1) hn)) ≤ κ (n + 1) x := by
  classical
  -- the KS clause for the prover whose private randomness is the whole challenge vector `t`
  let e : Seq Rand π.rounds × Rand (n + 1) × C → Bool := fun ω =>
    !decide (R x (E x ((pf.take (n + 1) hn).glue (fun j _ => pf j)) ω.2.2)) &&
      S.afterVerifier x (n + 1) (pf.take (n + 1) hn) ((ω.1.take n hn.le).snoc ω.2.1)
  let c : Seq Rand π.rounds × Rand (n + 1) × C → Bool := fun ω =>
    !S.afterProver x n (pf.take (n + 1) hn) (ω.1.take n hn.le)
  have hb : condProb e c ≤ κ (n + 1) x :=
    hKS x n hn (Seq Rand π.rounds) Unit
      (fun t => (pf.take (n + 1) hn, t.take n hn.le, ())) (fun _ _ j _ => pf j)
  let B : Seq Rand π.rounds → Bool := fun ρ =>
    !S.afterProver x n (pf.take (n + 1) hn) (ρ.take n hn.le) &&
      S.afterVerifier x (n + 1) (pf.take (n + 1) hn) (ρ.take (n + 1) hn)
  let G : Seq Rand π.rounds × Rand (n + 1) → Bool := fun tr =>
    !S.afterProver x n (pf.take (n + 1) hn) (tr.1.take n hn.le) &&
      S.afterVerifier x (n + 1) (pf.take (n + 1) hn) ((tr.1.take n hn.le).snoc tr.2)
  -- (1) the KS event-and-condition is `G` of the first two coordinates
  have h1 : (fun ω => e ω && c ω) = fun ω => G (ω.1, ω.2.1) := by
    funext ω
    have hR : decide (R x (E x ((pf.take (n + 1) hn).glue (fun j _ => pf j)) ω.2.2)) = false := by
      simp [hx]
    simp only [e, c, G, hR, Bool.not_false, Bool.true_and]
    cases S.afterVerifier x (n + 1) (pf.take (n + 1) hn) ((ω.1.take n hn.le).snoc ω.2.1) <;>
      cases S.afterProver x n (pf.take (n + 1) hn) (ω.1.take n hn.le) <;> rfl
  -- (2) `G` is `B` after the involution
  have h2 : ∀ tr, G tr = B (swapAt hn tr).1 := by
    rintro ⟨t, r⟩
    simp only [G, B, swapAt, take_update_lt, take_succ_update]
  -- (3) Pr_Ω[e ∧ c] = Pr[B]
  have hnum : prob (fun ω => e ω && c ω) = prob B := by
    rw [h1]
    have hA := Bizook.Capstone.M00.prob_bijective (Equiv.prodAssoc (Seq Rand π.rounds) (Rand (n + 1)) C)
      (Equiv.bijective _) (fun ω : Seq Rand π.rounds × Rand (n + 1) × C => G (ω.1, ω.2.1))
    rw [← hA]
    have hfst : (fun a : (Seq Rand π.rounds × Rand (n + 1)) × C =>
        G ((Equiv.prodAssoc _ _ _ a).1, (Equiv.prodAssoc _ _ _ a).2.1)) = fun a => G a.1 := by
      funext a; rfl
    rw [hfst, prob_fst_dummy G]
    have hS := Bizook.Capstone.M00.prob_bijective (swapAt (Rand := Rand) hn)
      (swapAt_involutive hn).bijective (fun tr : Seq Rand π.rounds × Rand (n + 1) => B tr.1)
    have hG : G = fun tr => B (swapAt hn tr).1 := funext h2
    rw [hG, hS, prob_fst_dummy B]
  -- (4) conclude: Pr[B] = Pr[e ∧ c] ≤ Pr[e ∧ c] / Pr[c] = condProb ≤ κ
  rw [Bizook.Capstone.I00.condProb_eq_prob_div] at hb
  rcases (Bizook.Capstone.I00.prob_nonneg c).eq_or_lt with h0 | hpos
  · -- zero conditioning mass: `Pr[e ∧ c] = 0`, and `condProb = 0 ≤ κ`
    have hz : prob (fun ω => e ω && c ω) = 0 := by
      rw [Bizook.Capstone.I00.prob_eq_zero_iff]
      intro ω
      have hc := (Bizook.Capstone.I00.prob_eq_zero_iff c).1 h0.symm ω
      simp [hc]
    rw [← h0, div_zero] at hb
    rw [← hnum, hz]
    exact hb
  · rw [← hnum]
    exact (le_div_self (Bizook.Capstone.I00.prob_nonneg _) hpos
      (Bizook.Capstone.I00.prob_le_one c)).trans hb

/-- **RBR knowledge soundness ⇒ soundness** (non-adaptive provers): for a statement without a
witness, every fixed proof sequence is accepted with probability at most `Σ_{j<k} κ (j+1) x`. -/
theorem rbr_soundness (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ) (hKS : π.KnowledgeSound R κ)
    (x : Stmt) (hx : ∀ w, ¬ R x w) (pf : Seq (ProofString Sym len) π.rounds) :
    prob (fun ρ : Seq Rand π.rounds => π.decision x pf ρ) ≤ ∑ j : Fin π.rounds, κ (j.val + 1) x := by
  classical
  obtain ⟨C, hCf, hCn, E, S, hsound⟩ := hKS
  let _ := hCf
  let _ := hCn
  -- the per-round flip events
  let B : Fin π.rounds → Seq Rand π.rounds → Bool := fun j ρ =>
    !S.afterProver x j.val (pf.take (j.val + 1) j.isLt) (ρ.take j.val j.isLt.le) &&
      S.afterVerifier x (j.val + 1) (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt)
  -- acceptance ⊆ ⋃_j B_j
  have hcover : ∀ ρ, π.decision x pf ρ = true → ∃ j, B j ρ = true := by
    intro ρ hacc
    let f : ℕ → Bool := fun i =>
      if h : i ≤ π.rounds then S.afterVerifier x i (pf.take i h) (ρ.take i h) else true
    have f0 : f 0 = false := by
      simp only [f, Nat.zero_le, dite_true]; exact S.empty x _ _
    have fk : f π.rounds = true := by
      simp only [f, le_refl, dite_true]
      cases hv : S.afterVerifier x π.rounds (pf.take π.rounds le_rfl) (ρ.take π.rounds le_rfl)
      · have hd : π.decision x pf ρ = false := S.full x pf ρ hv
        rw [hacc] at hd; exact absurd hd (by decide)
      · rfl
    obtain ⟨n, hn, hf0, hf1⟩ := exists_flip f π.rounds f0 fk
    refine ⟨⟨n, hn⟩, ?_⟩
    have hv0 : S.afterVerifier x n (pf.take n hn.le) (ρ.take n hn.le) = false := by
      simpa [f, hn.le] using hf0
    have hv1 : S.afterVerifier x (n + 1) (pf.take (n + 1) hn) (ρ.take (n + 1) hn) = true := by
      simpa [f, Nat.succ_le_of_lt hn] using hf1
    have hp := S.proverMoves x n (pf.take n hn.le) (ρ.take n hn.le) hn hv0 (pf ⟨n, hn⟩)
    rw [← take_succ_eq_snoc] at hp
    simp only [B, hp, hv1, Bool.not_false, Bool.true_and]
  -- union bound
  have hcard : (Finset.univ.filter fun ρ => π.decision x pf ρ = true).card ≤
      ∑ j : Fin π.rounds, (Finset.univ.filter fun ρ => B j ρ = true).card := by
    calc (Finset.univ.filter fun ρ => π.decision x pf ρ = true).card
        ≤ (Finset.univ.biUnion fun j : Fin π.rounds =>
            Finset.univ.filter fun ρ => B j ρ = true).card := by
          apply Finset.card_le_card
          intro ρ hρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
          obtain ⟨j, hj⟩ := hcover ρ hρ
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨j, hj⟩
      _ ≤ _ := Finset.card_biUnion_le
  have hT : (0 : ℚ) < Fintype.card (Seq Rand π.rounds) := by exact_mod_cast Fintype.card_pos
  calc prob (fun ρ : Seq Rand π.rounds => π.decision x pf ρ)
      ≤ ∑ j : Fin π.rounds, prob (fun ρ : Seq Rand π.rounds => B j ρ) := by
        unfold prob
        rw [← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ hT.le
        exact_mod_cast hcard
    _ ≤ ∑ j : Fin π.rounds, κ (j.val + 1) x := by
        apply Finset.sum_le_sum
        intro j _
        exact flip_prob_le π R κ C E S hsound x hx pf j.val j.isLt

end Main

/-! ## Instantiation at the NINE-size headline (GF(2^128), `16 ≤ k ≤ 24`, both modes) -/

section ProfileAll
open Bizook.Bsm2 G06R2 Bizook.Capstone

attribute [local instance] Bizook.Capstone.H04All.instDecidableEqField128

/-- **the nine-size KS is not vacuous**: at every `k ∈ [16, 24]` and both G-4 modes, for every R1CS
index and every public input `x` with NO witness, every fixed proof sequence for the named Bizook
verifier is accepted with probability `≤ 2^-100` over the verifier's challenges. -/
theorem profileAll_soundness (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) (x : Fin 64 → Field128)
    (hx : ∀ w, ¬ idx.denote.Sat x w)
    (pf : Proofs Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape) :
    prob (fun ρ : Chals Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape =>
      (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode).protocol.decision x pf ρ) ≤
        1 / 2 ^ 100 := by
  obtain ⟨⟨⟨_, hks, _, _⟩, hb⟩, _, _⟩ := H04All.corollary_profileAll mode k h16 h24 idx
  let _ := (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode).randomFinite
  let _ := (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode).randomNonempty
  let _ := (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode).relationDecidable
  exact (rbr_soundness _ _ _ hks x hx pf).trans ((hb x).2.2.2.2.2.2.1)

/-- a concrete index at `p = 64` and ANY `q`: the single constraint `0 · 0 = x₀` (row `inl 0` of
`C` is `e_{inl 0}`; `A = B = 0`) -/
noncomputable def cIdx (q : ℕ) : SparseIndex Field128 64 q := ⟨[], [], [(Sum.inl 0, Sum.inl 0, 1)]⟩

theorem cIdx_C_row (q : ℕ) (z : Fin 64 ⊕ Fin q → Field128) :
    (cIdx q).denote.C.mulVec z (Sum.inl 0) = z (Sum.inl 0) := by
  simp only [Matrix.mulVec, dotProduct, SparseIndex.denote, denoteMat, cIdx]
  rw [Finset.sum_eq_single (Sum.inl 0)]
  · simp
  · intro b _ hb
    have hb' : decide ((Sum.inl 0 : Fin 64 ⊕ Fin q) = b) = false := by
      simp only [decide_eq_false_iff_not]
      exact fun h => hb h.symm
    rw [mul_eq_zero]
    left
    simp [hb']
  · simp

theorem cIdx_C_other (q : ℕ) (z : Fin 64 ⊕ Fin q → Field128) (i : Fin 64 ⊕ Fin q)
    (hi : i ≠ Sum.inl 0) : (cIdx q).denote.C.mulVec z i = 0 := by
  simp only [Matrix.mulVec, dotProduct, SparseIndex.denote, denoteMat, cIdx]
  apply Finset.sum_eq_zero
  intro j _
  have : ¬ ((Sum.inl 0 : Fin 64 ⊕ Fin q) = i ∧ (Sum.inl 0 : Fin 64 ⊕ Fin q) = j) :=
    fun h => hi h.1.symm
  simp [this]

theorem cIdx_AB (q : ℕ) (z : Fin 64 ⊕ Fin q → Field128) (i : Fin 64 ⊕ Fin q) :
    (cIdx q).denote.A.mulVec z i = 0 ∧ (cIdx q).denote.B.mulVec z i = 0 := by
  constructor <;> simp [Matrix.mulVec, dotProduct, SparseIndex.denote, denoteMat, cIdx]

/-- `x = 1` has NO witness (the constraint forces `x₀ = 0`) -/
theorem unsat_one (q : ℕ) : ∀ w, ¬ (cIdx q).denote.Sat (fun _ => 1) w := by
  intro w h
  have h0 := h (Sum.inl 0)
  rw [(cIdx_AB q _ _).1, (cIdx_AB q _ _).2, cIdx_C_row] at h0
  simp at h0

/-- `x = 0` is satisfiable with EVERY witness (the index is not degenerate) -/
theorem sat_zero (q : ℕ) (w : Fin q → Field128) : (cIdx q).denote.Sat (fun _ => 0) w := by
  intro i
  rw [(cIdx_AB q _ _).1, (cIdx_AB q _ _).2, zero_mul]
  by_cases hi : i = Sum.inl 0
  · subst hi; rw [cIdx_C_row]; rfl
  · rw [cIdx_C_other q _ i hi]

/-- **concrete soundness at all nine sizes**: for the false statement `x = 1` of `0 · 0 = x₀`, every
fixed proof sequence for the GF(2^128) named Bizook verifier is accepted with probability `≤ 2^-100` -/
theorem concrete_soundness (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (pf : Proofs Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape) :
    prob (fun ρ : Chals Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape =>
      (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) (cIdx _) mode).protocol.decision
        (fun _ => 1) pf ρ) ≤ 1 / 2 ^ 100 :=
  profileAll_soundness mode k h16 h24 (cIdx _) (fun _ => 1) (unsat_one _) pf

end ProfileAll

end H02DeltaSound

#print axioms H02DeltaSound.rbr_soundness
#print axioms H02DeltaSound.profileAll_soundness
#print axioms H02DeltaSound.unsat_one
#print axioms H02DeltaSound.sat_zero
#print axioms H02DeltaSound.concrete_soundness
