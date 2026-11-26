import Bizook

/-!
# H02 (r2) — the contract's RBR knowledge soundness has teeth: ordinary soundness ≤ Σκ

Independent auditor check (not a project deliverable). Run from the Lake root:
`lake env lean evidence/H02/r2/Soundness.lean`.

* `rbr_soundness` (GENERIC, any IOP of `Review/IOPContract.lean`): if `π.KnowledgeSound R κ` holds
  and the statement `x` has NO witness, then EVERY fixed proof sequence `pf` (a non-adaptive cheating
  prover) is accepted with probability at most `Σ_{r=1}^{k} κ_r(x)` over uniformly random verifier
  challenges. Proof: the contract state starts false (`empty`), is true at the end of an accepting
  transcript (`full`, contrapositive), cannot flip on a prover move (`proverMoves`); so some
  verifier round flips it; each flip is bounded by the KS clause instantiated with the prover
  whose private randomness is the challenge vector, through the explicit measure-preserving
  involution `(t, r) ↦ (t[n := r], t_n)`; union bound over rounds.
* `profile_soundness`: at every exhibited GF(2^128) profile of `H04.corollary_profile`, every R1CS
  index and every public input WITHOUT a witness, a fixed proof sequence is accepted with
  probability `≤ 2^-100`.
* `tiny_soundness`: the same at a hand-made tiny instance (`p = q = 1`, GF(2^128)) for the concrete
  false statement `x = (1)` of the R1CS `x₀·x₀ = 0` (`unsat_one`; `sat_zero` shows `x = (0)` is
  satisfiable, so the index is not degenerate).

So the KS conjunct of the headline is not vacuous (compare `Bizook/ContractAudit.lean`, the
one-round always-accept regression).
-/

open IOPContract

namespace H02Sound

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


/-! ## Instantiation at the headline (GF(2^128), exhibited profiles) -/

section Profile
open Bizook.Bsm2 G06R2 Bizook.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- **the headline KS is not vacuous**: at every exhibited GF(2^128) profile, for every R1CS index
and every public input `x` with NO witness, every fixed proof sequence for the named Bizook
verifier is accepted with probability `≤ 2^-100` over the verifier's challenges. -/
theorem profile_soundness (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) (x : Fin 64 → Field128)
    (hx : ∀ w, ¬ idx.denote.Sat x w)
    (pf : Proofs Field128 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape) :
    prob (fun ρ : Chals Field128 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape =>
      (P05.bizookModel128 (V04.rsParams mode k hk) idx mode).protocol.decision x pf ρ) ≤
        1 / 2 ^ 100 := by
  obtain ⟨⟨⟨_, hks, _, _⟩, hb⟩, _, _⟩ := H04.corollary_profile mode k hk idx
  let _ := (P05.bizookModel128 (V04.rsParams mode k hk) idx mode).randomFinite
  let _ := (P05.bizookModel128 (V04.rsParams mode k hk) idx mode).randomNonempty
  let _ := (P05.bizookModel128 (V04.rsParams mode k hk) idx mode).relationDecidable
  exact (rbr_soundness _ _ _ hks x hx pf).trans ((hb x).2.2.2.2.2.2.1)

end Profile

/-! ## A tiny concrete false statement (`p = q = 1`, GF(2^128)) -/

section Tiny
open Bizook.Bsm2 G06R2 Bizook.Capstone

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- one level, no folds; the same data as `r2/Semantics.lean` `tinyShape` -/
def tinyShape : Shape where
  levels := [{ μ := 0, body := 256, κ := 140, carried := 0, n := 2048, rad := 826, t := 140 }]
  aux := { κ2 := 130, n2 := 1024, rad2 := 445, t2 := 130 }

theorem tiny_v04shape (mode : G4Mode) : RS.V04shape mode {} 1 1 tinyShape := by
  unfold RS.V04shape
  rw [N1_one_one, ell_one_one]
  cases mode <;> decide +kernel

noncomputable def tinyRS : RSParams Field128 1 1 where
  field := G06R2.Profiles.gf128Field
  shape := tinyShape
  adm := ⟨by norm_num, by rw [N1_one_one]; exact (tiny_v04shape .factor1).1⟩
  rsLevels := (tiny_v04shape .factor1).2.1
  rsAux := (tiny_v04shape .factor1).2.2.1
  basisIndep := G06R2.Profiles.gf128_betaIndependent
  terminalOK := (tiny_v04shape .factor1).2.2.2.1
  knowledgeBudget := 1 / 2 ^ 100

/-- the one-constraint R1CS `x₀ · x₀ = 0` (other row `0 · 0 = 0`), `p = q = 1` -/
noncomputable def unsatIdx : SparseIndex Field128 1 1 :=
  ⟨[(Sum.inl 0, Sum.inl 0, 1)], [(Sum.inl 0, Sum.inl 0, 1)], []⟩

/-- the public input `x = (1)` has NO witness -/
theorem unsat_one : ∀ w, ¬ unsatIdx.denote.Sat (fun _ => 1) w := by
  intro w h
  have h0 := h (Sum.inl 0)
  simp [unsatIdx, SparseIndex.denote, denoteMat, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type] at h0

/-- … while `x = (0)` is satisfiable with every witness (the index is not degenerate) -/
theorem sat_zero (w : Fin 1 → Field128) : unsatIdx.denote.Sat (fun _ => 0) w := by
  intro i
  rcases i with i | i <;> fin_cases i <;>
    simp [unsatIdx, SparseIndex.denote, denoteMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **tiny soundness**: for the false statement `x = (1)` of `x₀² = 0`, EVERY fixed proof sequence
for the GF(2^128) named Bizook verifier at the tiny shape is accepted with probability `≤ 2^-100` -/
theorem tiny_soundness (mode : G4Mode) (pf : Proofs Field128 1 1 tinyShape) :
    prob (fun ρ : Chals Field128 1 1 tinyShape =>
      (P05.bizookModel128 tinyRS unsatIdx mode).protocol.decision (fun _ => 1) pf ρ) ≤
        1 / 2 ^ 100 := by
  have hB := Bizook.Capstone.V03.budgetHyp_of_V04shape tinyRS mode {} field128_fintype_card.ge
    (tiny_v04shape mode) rfl
  obtain ⟨⟨⟨_, hks, _, _⟩, hb⟩, _, _⟩ :=
    H04.corollary_bizookModel128 mode tinyRS unsatIdx (by norm_num) rfl hB
  let _ := (P05.bizookModel128 tinyRS unsatIdx mode).randomFinite
  let _ := (P05.bizookModel128 tinyRS unsatIdx mode).randomNonempty
  let _ := (P05.bizookModel128 tinyRS unsatIdx mode).relationDecidable
  exact (rbr_soundness _ _ _ hks (fun _ => 1) unsat_one pf).trans ((hb (fun _ => 1)).2.2.2.2.2.2.1)

end Tiny

end H02Sound

#print axioms H02Sound.rbr_soundness
#print axioms H02Sound.profile_soundness
#print axioms H02Sound.unsat_one
#print axioms H02Sound.sat_zero
#print axioms H02Sound.tiny_v04shape
#print axioms H02Sound.tiny_soundness
