import Bizook

/-!
# H02 (r2) — semantic closure checks (independent auditor scratch; read-only on the repo)

Run from the Lake root: `lake env lean evidence/H02/r2/Semantics.lean`.

1. EXACT types of the headline theorems (`#check @…`, all binders incl. instance binders) and the
   definitions they unfold to (`#print`).
2. `profile_contract` / `generic_contract`: the auditor's own reading of the headline, written in
   the CONTRACT's vocabulary (`IOP.Complete`, `IOP.KnowledgeSound`, `IOP.ZeroKnowledge`,
   `IOP.QueryComplexity`, the `BoundsValid` sum, `KnowledgeSoundWith`, `prob`), proved from
   `H04.profile` / `H00.target` by projections and definitional unfolding ONLY.
3. Independence: the named model is the same object for every Q4 terminal accounting and every
   knowledge budget (protocol/bounds), and has no decoder argument.
4. The field is Mathlib's `GaloisField 2 128` with Mathlib's `Field`/`CharP` instances.
5. `denote_surjective`: every square Review R1CS is `idx.denote` for some `SparseIndex`.
6. TINY instance `p = q = 1` (`N = 2`) over GF(2^128), hand-made one-level shape (`μ = 0`): every
   `Params`/RS/numeric premise is discharged, so the GF(2^128) capstone and the H04 body hold there
   with NO hypothesis — outside the five SM-R exhibited sizes (the exhibited-size restriction is a
   property of the SM-R parameter RULE, not of the theorem).
-/

open IOPContract Bizook.Bsm2 G06R2

namespace H02r2Sem

/-! ## 1. Exact types -/

#check @Bizook.Capstone.H00.target
#check @Bizook.Capstone.H00.rs
#check @Bizook.Capstone.H00.capstone_profile
#check @Bizook.Capstone.H04.target
#check @Bizook.Capstone.H04.profile
#check @Bizook.Capstone.H04.corollary_bizookModel128
#check @Bizook.Capstone.H04.corollary_profile
#print G06R2.H00.Target
#print G06R2.H04.Target
#print G06R2.S06.Target
#print G06R2.mkModel
#print G06R2.mkIOP
#print G06R2.EB
#print G06R2.DB
#print G06R2.firstMessageExtractor
#print G06R2.extractCore
#print G06R2.M03.simOf
#print G06R2.privacyWithFor
#print G06R2.knowledgeWithFor
#print G06R2.declaredLedger
#print G06R2.kappaProfile
#print G06R2.V03.budgetHyp
#print G06R2.V03.closedForm
#print G06R2.CodeHyps
#print G06R2.C07.DC
#print Bizook.Bsm2.Params
#print Bizook.Bsm2.RSParams
#print Bizook.Bsm2.SparseIndex.denote
#print Bizook.Bsm2.queries
#print Bizook.Bsm2.queriesOf
#print Bizook.Bsm2.privacyBudget
#print Bizook.Capstone.Generic.Targets.capstoneFor
#print Bizook.Capstone.Generic.Candidate
#print ProofTargets.Model.Capstone
#print ProofTargets.Model.Contract
#print ProofTargets.Model.BoundsValid
#print Bizook.Capstone.Field128
#print Bizook.Capstone.P05.bizookModel128
#print Bizook.Capstone.P05.bizookModel
#print Bizook.Capstone.V04.rsParams
#print G06R2.Profiles.gf128Field
#print Bizook.Capstone.P01.verifier
#print Bizook.Capstone.P01.decisionCore
#print Bizook.Capstone.C07.decColRS
#print Bizook.Capstone.C07.bwDecCol
#print Bizook.Capstone.M03.sim

/-! ## 4. The field -/

theorem field128_is_galoisField : Bizook.Capstone.Field128 = GaloisField 2 128 := rfl
#synth CharP Bizook.Capstone.Field128 2
#synth Field Bizook.Capstone.Field128
theorem field128_card : Fintype.card Bizook.Capstone.Field128 = 2 ^ 128 :=
  Bizook.Capstone.field128_fintype_card
/-- every `Fintype` instance is the model's (subsingleton), so `|F| = 2^128` is instance-free -/
theorem field128_fintype_unique (i : Fintype Bizook.Capstone.Field128) :
    i = Bizook.Capstone.field128Fintype := Subsingleton.elim _ _
theorem field128_dim : Module.finrank (ZMod 2) Bizook.Capstone.Field128 = 128 :=
  Bizook.Capstone.field128_finrank

/-! ## 2. Contract-vocabulary restatements -/

section Profile
open Bizook.Capstone
attribute [local instance] Bizook.Capstone.H04.instDecidableEqField128

/-- **`H04.profile` in the contract's own words** (GF(2^128), `p = 64`, `q = 2^k − 64`,
`k ∈ {16,19,20,23,24}`, both G-4 modes, every sparse index): (0) the round count; (1) perfect
completeness; (2) RBR knowledge soundness with the declared errors `κ` — the UNCHANGED contract
predicate; (3) HVZK with error `0`; (4) per-string field-cell query bounds; (5) `0 ≤ κ_r`,
`Σ_r κ_r ≤ 2^-100`; (6) the KS body for the NAMED straight-line extractor `x, Π, () ↦ D_B(Π₁)`;
(7) the NAMED simulator (input `x` + its own coins) has EXACTLY the honest view law. -/
theorem profile_contract (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    let P := V04.rsParams mode k hk
    let π := mkIOP (P00.prover (rsFam P.field.β) idx.denote) (P01.verifier (rsFam P.field.β) idx.denote)
    let κ := declaredLedger (F := Field128) (p := 64) (caOf mode) P.shape.aux.n2 (2 ^ k - 64) P.shape
    π.rounds = roundsOf 64 (2 ^ k - 64) P.shape ∧
    π.Complete idx.denote.Sat ∧
    π.KnowledgeSound idx.denote.Sat κ ∧
    π.ZeroKnowledge idx.denote.Sat (fun _ => 0) ∧
    π.QueryComplexity (queries (F := Field128) 64 (2 ^ k - 64) P.shape) ∧
    (∀ x, (∀ j : Fin π.rounds, 0 ≤ κ (j.val + 1) x) ∧
      (∑ j : Fin π.rounds, κ (j.val + 1) x) ≤ 1 / 2 ^ 100) ∧
    (∃ S : π.StateFunction, KnowledgeSoundWith π idx.denote.Sat κ Unit
        (fun x pf _ => DB (rsFam P.field.β) (C07.decColRS P) x
          (pf ⟨0, roundsOf_pos 64 (2 ^ k - 64) P.shape⟩)) S) ∧
    (∀ x w, idx.denote.Sat x w →
      ∀ test : View (Fin 64 → Field128) (fun _ => Field128) (len 64 (2 ^ k - 64) P.shape)
          (Rand Field128 64 (2 ^ k - 64) P.shape) π.rounds → Bool,
        prob (fun cρ : Coins Field128 64 (2 ^ k - 64) P.shape × Chals Field128 64 (2 ^ k - 64) P.shape =>
            test (π.view x w cρ.1 cρ.2)) =
          prob (fun c : Chals Field128 64 (2 ^ k - 64) P.shape ×
                SimCoins Field128 (ell 64 (2 ^ k - 64)) P.shape =>
            test (M03.simOf (P01.verifier (rsFam P.field.β) idx.denote)
              (M02.psi (rsFam P.field.β) idx.denote) M02.canon x c))) := by
  intro P π κ
  obtain ⟨⟨⟨hc, hks, hzk, hq⟩, hb⟩, ⟨_, hnamed⟩, hsim⟩ := Bizook.Capstone.H04.profile mode k hk idx
  refine ⟨rfl, hc, hks, hzk, hq, fun x => ⟨(hb x).1, (hb x).2.2.2.2.2.2.1⟩, ⟨_, hnamed⟩,
    fun x w hw test => ?_⟩
  have h0 : |prob (fun cρ : Coins Field128 64 (2 ^ k - 64) P.shape × Chals Field128 64 (2 ^ k - 64) P.shape =>
            test (π.view x w cρ.1 cρ.2)) -
          prob (fun c : Chals Field128 64 (2 ^ k - 64) P.shape ×
                SimCoins Field128 (ell 64 (2 ^ k - 64)) P.shape =>
            test (M03.simOf (P01.verifier (rsFam P.field.β) idx.denote)
              (M02.psi (rsFam P.field.β) idx.denote) M02.canon x c))| ≤ 0 := hsim x w hw test
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end Profile

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **`H00.target` in the contract's own words** (any finite char-2 field, `P : Params`, sparse
index, decoder slot, CA counts): under exactly `CodeHyps`, `C07.DC`, `budgetHyp`. -/
theorem generic_contract (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    let π := mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote)
    let κ := declaredLedger (F := F) (p := p) ca ca2 q P.shape
    π.Complete idx.denote.Sat ∧ π.KnowledgeSound idx.denote.Sat κ ∧
    π.ZeroKnowledge idx.denote.Sat (fun _ => 0) ∧ π.QueryComplexity (queries (F := F) p q P.shape) ∧
    (∀ x, (∑ j : Fin π.rounds, κ (j.val + 1) x) ≤ P.knowledgeBudget) ∧ P.knowledgeBudget < 1 ∧
    (∃ S : π.StateFunction, KnowledgeSoundWith π idx.denote.Sat κ Unit
        (fun x pf _ => DB P.code decCol x (pf ⟨0, roundsOf_pos p q P.shape⟩)) S) := by
  intro π κ
  obtain ⟨⟨⟨hc, hks, hzk, hq⟩, hb⟩, hS06, _⟩ :=
    Bizook.Capstone.H00.target P idx decCol ca ca2 hC hDC hB
  obtain ⟨_, hnamed⟩ := hS06 hC hDC
  exact ⟨hc, hks, hzk, hq, fun x => (hb x).2.2.2.2.2.2.1, hB.2, ⟨_, hnamed⟩⟩

/-! ## 3. Independence -/

/-- the named model is literally the same object for EVERY terminal accounting (Q4 reading) -/
theorem q4_irrelevant (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (acct : TerminalAcct) (h : TerminalOK acct P.shape) :
    Bizook.Capstone.P05.bizookModel { P with terminal := acct, terminalOK := h } idx mode =
      Bizook.Capstone.P05.bizookModel P idx mode := rfl

/-- the knowledge budget enters only `budgets.knowledge` -/
theorem budget_only_in_budgets (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) (b : ℚ) :
    (Bizook.Capstone.P05.bizookModel { P with knowledgeBudget := b } idx mode).protocol =
        (Bizook.Capstone.P05.bizookModel P idx mode).protocol ∧
      (Bizook.Capstone.P05.bizookModel { P with knowledgeBudget := b } idx mode).bounds =
        (Bizook.Capstone.P05.bizookModel P idx mode).bounds := ⟨rfl, rfl⟩

/-- the CA counts change the ledger only, never the protocol -/
theorem protocol_indep_ca (P : Params F p q) (idx : SparseIndex F p q) (ca ca' : CACounts)
    (ca2 ca2' : ℕ) :
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).protocol =
      (Bizook.Capstone.P05.bizookModelCA P idx ca' ca2').protocol := rfl

/-- the model has no decoder argument (the decoder enters only the named-extractor conjunct) -/
theorem decoder_not_in_model (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    Bizook.Capstone.P05.bizookModelCA P idx ca ca2 =
      mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape) := rfl

/-! ## 5. Every square R1CS is a `SparseIndex` denotation -/

theorem sum_filter_map {α β : Type} [AddCommMonoid β] (L : List α) (r : α → Bool) (g : α → β) :
    ((L.filter r).map g).sum = (L.map fun a => if r a then g a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : r a <;> simp [List.filter_cons, h, ih]

/-- the entry list of a dense matrix -/
noncomputable def entriesOf (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F) : List (Entry F p q) :=
  (Finset.univ : Finset ((Fin p ⊕ Fin q) × (Fin p ⊕ Fin q))).toList.map
    (fun ij => (ij.1, ij.2, M ij.1 ij.2))

theorem denoteMat_entriesOf (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F) :
    denoteMat (entriesOf M) = M := by
  funext i j
  simp only [denoteMat, entriesOf, List.filter_map, List.map_map]
  rw [sum_filter_map, Finset.sum_map_toList]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro b _ hb
    have : ¬ (b.1 = i ∧ b.2 = j) := fun h => hb (Prod.ext h.1 h.2)
    simp [Function.comp_def, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **every** `Zook.R1CS F (Fin p) (Fin q)` is `idx.denote` for some sparse index -/
theorem denote_surjective (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    ∃ idx : SparseIndex F p q, idx.denote = cs :=
  ⟨⟨entriesOf cs.A, entriesOf cs.B, entriesOf cs.C⟩, by
    simp only [SparseIndex.denote, denoteMat_entriesOf]⟩

/-- the model's relation is literally the Review `Zook.R1CS.Sat` with the public input bound -/
example (idx : SparseIndex F p q) (x : Fin p → F) (w : Fin q → F) :
    idx.denote.Sat x w ↔ ∀ i, (denoteMat idx.A).mulVec (Sum.elim x w) i *
      (denoteMat idx.B).mulVec (Sum.elim x w) i = (denoteMat idx.C).mulVec (Sum.elim x w) i :=
  Iff.rfl

end Generic

/-! ## 6. TINY instance `p = q = 1` over GF(2^128) -/

section Tiny
open Bizook.Capstone
attribute [local instance] Bizook.Capstone.H04.instDecidableEqField128

/-- one level, no folds (`μ = 0`, `m = 1`), RS length 2048 (`K = 396`, `rad = 826`, `t = κ = 140`);
`W2` length 1024 (`K2 = 134`, `rad2 = 445`, `t2 = κ2 = 130`) -/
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

theorem tiny_budgetHyp (mode : G4Mode) :
    V03.budgetHyp (caOf mode) tinyRS.shape.aux.n2 tinyRS.toParams :=
  Bizook.Capstone.V03.budgetHyp_of_V04shape tinyRS mode {} field128_fintype_card.ge
    (tiny_v04shape mode) rfl

/-- **the GF(2^128) capstone at `N = p + q = 2` with NO hypothesis** (every sparse index) -/
theorem tiny_capstone (mode : G4Mode) (idx : SparseIndex Field128 1 1) :
    Bizook.Capstone.Targets.capstoneFor (cs := idx.denote)
      (Bizook.Capstone.P05.bizookModel128 tinyRS idx mode) :=
  Bizook.Capstone.H00.capstone_bizookModel128 tinyRS idx mode (tiny_budgetHyp mode)

/-- the full H04 body (capstone ∧ named extractor ∧ named simulator) at the tiny instance -/
theorem tiny_h04 (mode : G4Mode) (idx : SparseIndex Field128 1 1) :
    Bizook.Capstone.Targets.capstoneFor (cs := idx.denote) (P05.bizookModel128 tinyRS idx mode) ∧
      (∃ hterm, knowledgeWithFor (P05.bizookModel128 tinyRS idx mode) Unit
        (EB (rsFam tinyRS.field.β) (C07.decColRS tinyRS) (P05.bizookProver tinyRS.toParams idx)
          (P05.bizookVerifier tinyRS.toParams idx))
        (nativeState (P05.bizookIOP tinyRS.toParams idx) idx.denote.Sat
          (DB (rsFam tinyRS.field.β) (C07.decColRS tinyRS))
          (chainBad (P05.bizookChain tinyRS.toParams idx)) (roundsOf_pos 1 1 tinyRS.shape) hterm)) ∧
      privacyWithFor (P05.bizookModel128 tinyRS idx mode)
        (Chals Field128 1 1 tinyRS.shape × SimCoins Field128 (ell 1 1) tinyRS.shape)
        (P05.bizookSim tinyRS.toParams idx) :=
  Bizook.Capstone.H04.corollary_bizookModel128 mode tinyRS idx (by norm_num) rfl (tiny_budgetHyp mode)

/-- the tiny protocol has `ℓ + 5 + Σμ + S = 1 + 5 + 0 + 1 = 7` rounds -/
example : roundsOf 1 1 tinyShape = 7 := by rw [roundsOf, ell_one_one]; decide

end Tiny

end H02r2Sem

#print axioms H02r2Sem.profile_contract
#print axioms H02r2Sem.generic_contract
#print axioms H02r2Sem.q4_irrelevant
#print axioms H02r2Sem.budget_only_in_budgets
#print axioms H02r2Sem.protocol_indep_ca
#print axioms H02r2Sem.decoder_not_in_model
#print axioms H02r2Sem.denote_surjective
#print axioms H02r2Sem.field128_is_galoisField
#print axioms H02r2Sem.tiny_v04shape
#print axioms H02r2Sem.tiny_capstone
#print axioms H02r2Sem.tiny_h04
