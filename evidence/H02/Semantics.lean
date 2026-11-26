import Bizook
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# H02 — independent semantic-closure checks (read-only on the repo)

Run from the Lake root: `lake env lean evidence/H02/Semantics.lean`.

0. Exact types of the headline theorems and the definitions they unfold to (`#check @`, `#print`).
1. The GF(2^128) field IS Mathlib's `GaloisField 2 128` (and its `CharP`/`Field` instances are
   Mathlib's); its cardinality is `2^128` for every `Fintype` instance.
2. **Contract restatement** — the auditor's own reading of the GF(2^128) headline written in the
   CONTRACT's vocabulary (`IOP.Complete`, `IOP.KnowledgeSound`, `IOP.ZeroKnowledge` with `ζ = 0`,
   `IOP.QueryComplexity`, `Σκ ≤ 2^-100`, the named straight-line extractor reading only `Π₁`, and the
   named simulator taking only `x`, with EXACT equality of laws), proved from `H04.profile` by
   unfolding only.  Same for the generic `H00.target`.
3. Q4 / terminal accounting does not enter the model (`rfl`), nor do the proof fields of `Params`.
4. Every square R1CS over `Fin p ⊕ Fin q` is the denotation of some `SparseIndex` (so `idx` ranges
   over ALL R1CS instances of that size; the relation is the original `Zook.R1CS.Sat`, public
   inputs bound).
5. A TINY instance `p = q = 1` (`N = 2`) over GF(2^128) with a hand-made one-level shape: every
   `Params`/RS/numeric premise discharged, so the GF(2^128) capstone (and the H04 body) holds there
   with NO hypothesis — outside the five SM-R exhibited sizes.
6. Generic contract lemma (auditor's own, independent of all worker code): the UNCHANGED contract
   `IOP.KnowledgeSound R κ` implies plain soundness against every FIXED proof sequence:
   `(∀ w, ¬ R x w) → Pr_ρ[V accepts pf] ≤ Σ_r κ_r`.
7. Consequences of the headline (adversarial non-vacuity): at every exhibited GF(2^128) profile and
   at the tiny instance, every fixed proof of a FALSE statement is accepted with probability
   `≤ 2^-100`; at the tiny instance with the concrete index `x₀·x₀ = 0` the statement `x = 1` is
   false (no witness) while `x = 0` is true and honestly accepted with probability `1`.
-/

open IOPContract Bizook.Bsm2 G06R2

namespace H02Sem

/-! ## 0. Exact statement types -/

#check @Bizook.Capstone.H00.target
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
#print Bizook.Capstone.P01.verifier
#print Bizook.Capstone.P01.decisionCore
#print Bizook.Capstone.C07.decColRS
#print Bizook.Capstone.C07.bwDecCol
#print Bizook.Capstone.M03.sim
#print Bizook.Capstone.H04.slotDecCol

/-! ## 1. The field -/

example : Bizook.Capstone.Field128 = GaloisField 2 128 := rfl
#synth CharP Bizook.Capstone.Field128 2
#synth Field Bizook.Capstone.Field128
example : Fintype.card Bizook.Capstone.Field128 = 2 ^ 128 := Bizook.Capstone.field128_fintype_card
/-- every `Fintype` instance gives `2^128` (instances are a subsingleton) -/
example (i : Fintype Bizook.Capstone.Field128) : @Fintype.card _ i = 2 ^ 128 := by
  rw [show i = Bizook.Capstone.field128Fintype from Subsingleton.elim _ _]
  exact Bizook.Capstone.field128_fintype_card
example : Module.finrank (ZMod 2) Bizook.Capstone.Field128 = 128 := Bizook.Capstone.field128_finrank

/-! ## 2. Contract restatement (auditor's reading), proved from the headline by unfolding -/

section Profile
open Bizook.Capstone
attribute [local instance] Bizook.Capstone.H04.instDecidableEqField128

/-- **What `H04.profile` says, in the contract's own words** (GF(2^128), `p = 64`,
`q = 2^k − 64`, `k ∈ {16,19,20,23,24}`, both G-4 modes, every sparse index):
for the protocol `π = mkIOP (P00.prover …) (P01.verifier …)` and the declared ledger `κ`,
(1) perfect completeness, (2) round-by-round knowledge soundness with errors `κ` (contract
predicate UNCHANGED), (3) HVZK with error `0`, (4) per-string query bounds `queries`,
(5) `0 ≤ κ_r` and `Σ_r κ_r ≤ 2^-100`, (6) (2) holds with the NAMED straight-line extractor
`x, Π, () ↦ D_B(Π₁)` (Unit coins, reads only the first proof string), (7) the NAMED simulator
`simOf` — a function of `x` and its own coins only — has EXACTLY the honest view law. -/
theorem profile_semantics (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    let P := V04.rsParams mode k hk
    let π := mkIOP (P00.prover (rsFam P.field.β) idx.denote) (P01.verifier (rsFam P.field.β) idx.denote)
    let κ := declaredLedger (F := Field128) (p := 64) (caOf mode) P.shape.aux.n2 (2 ^ k - 64) P.shape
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
  refine ⟨hc, hks, hzk, hq, fun x => ⟨(hb x).1, (hb x).2.2.2.2.2.2.1⟩, ⟨_, hnamed⟩,
    fun x w hw test => ?_⟩
  have h := hsim x w hw test
  have h0 : |prob (fun cρ : Coins Field128 64 (2 ^ k - 64) P.shape × Chals Field128 64 (2 ^ k - 64) P.shape =>
            test (π.view x w cρ.1 cρ.2)) -
          prob (fun c : Chals Field128 64 (2 ^ k - 64) P.shape ×
                SimCoins Field128 (ell 64 (2 ^ k - 64)) P.shape =>
            test (M03.simOf (P01.verifier (rsFam P.field.β) idx.denote)
              (M02.psi (rsFam P.field.β) idx.denote) M02.canon x c))| ≤ 0 := h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end Profile

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **What `H00.target` says, in the contract's own words** (any finite char-2 field, any
`P : Params`, any sparse index, any decoder slot, any CA counts): under exactly `CodeHyps`,
`C07.DC` and the numeric `budgetHyp`, the protocol of the named model is complete,
RBR-knowledge-sound with the declared ledger (named extractor `D_B(Π₁)`), perfectly HVZK
with the named simulator, meets the query bounds, and `Σκ ≤ P.knowledgeBudget < 1`. -/
theorem generic_semantics (P : Params F p q) (idx : SparseIndex F p q)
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

/-! ## 3. Q4 / terminal accounting and the `Params` proof fields do not enter the model -/

/-- the named model is literally the same object for EVERY terminal accounting (Q4 reading) -/
theorem q4_irrelevant (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (acct : TerminalAcct) (h : TerminalOK acct P.shape) :
    Bizook.Capstone.P05.bizookModel { P with terminal := acct, terminalOK := h } idx mode =
      Bizook.Capstone.P05.bizookModel P idx mode := rfl

/-- … and for every CA-count parameter (the CA counts change the LEDGER only, never the protocol) -/
theorem protocol_indep_ca (P : Params F p q) (idx : SparseIndex F p q) (ca ca' : CACounts)
    (ca2 ca2' : ℕ) :
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).protocol =
      (Bizook.Capstone.P05.bizookModelCA P idx ca' ca2').protocol := rfl

/-! ## 4. Every square R1CS is a `SparseIndex` denotation -/

theorem sum_filter_map {α β : Type} [AddCommMonoid β] (L : List α) (r : α → Bool) (g : α → β) :
    ((L.filter r).map g).sum = (L.map fun a => if r a then g a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : r a <;> simp [h, ih]

/-- the entry list of a dense matrix (every position listed once) -/
noncomputable def entriesOf (M : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → F) : List (Entry F p q) :=
  (Finset.univ : Finset ((Fin p ⊕ Fin q) × (Fin p ⊕ Fin q))).toList.map
    (fun ij => (ij.1, ij.2, M ij.1 ij.2))

theorem denoteMat_entriesOf (M : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → F) :
    denoteMat (entriesOf M) = (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F) := by
  funext i j
  simp only [denoteMat, entriesOf, List.filter_map, List.map_map]
  rw [sum_filter_map, Finset.sum_map_toList, Finset.sum_eq_single (i, j)]
  · simp
  · intro b _ hb
    have : ¬ (b.1 = i ∧ b.2 = j) := fun h => hb (Prod.ext h.1 h.2)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **every** `Zook.R1CS F (Fin p) (Fin q)` (the Review relation's constraint systems at this size)
is `idx.denote` for some sparse index: the theorems' `∀ idx` ranges over all R1CS instances -/
theorem denote_surjective (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    ∃ idx : SparseIndex F p q, idx.denote = cs := by
  refine ⟨⟨entriesOf cs.A, entriesOf cs.B, entriesOf cs.C⟩, ?_⟩
  have hA := denoteMat_entriesOf (F := F) (p := p) (q := q) cs.A
  have hB := denoteMat_entriesOf (F := F) (p := p) (q := q) cs.B
  have hC := denoteMat_entriesOf (F := F) (p := p) (q := q) cs.C
  show (⟨denoteMat (entriesOf cs.A), denoteMat (entriesOf cs.B), denoteMat (entriesOf cs.C)⟩ :
    Zook.R1CS F (Fin p) (Fin q)) = cs
  rw [hA, hB, hC]

/-- the relation of the model is the Review R1CS relation `Zook.R1CS.Sat` (public input `x` bound) -/
example (idx : SparseIndex F p q) (x : Fin p → F) (w : Fin q → F) :
    idx.denote.Sat x w ↔ ∀ i, (denoteMat idx.A).mulVec (Sum.elim x w) i *
      (denoteMat idx.B).mulVec (Sum.elim x w) i = (denoteMat idx.C).mulVec (Sum.elim x w) i :=
  Iff.rfl

end Generic

/-! ## 5. A tiny instance `p = q = 1` over GF(2^128): every premise discharged -/

section Tiny
open Bizook.Capstone
attribute [local instance] Bizook.Capstone.H04.instDecidableEqField128

/-- one level, no folds (`μ = 0`), RS length 2048, rate ≈ 1/5; `W2` length 1024 -/
def tinyShape : Shape where
  levels := [{ μ := 0, body := 256, κ := 140, carried := 0, n := 2048, rad := 826, t := 140 }]
  aux := { κ2 := 130, n2 := 1024, rad2 := 445, t2 := 130 }

theorem tiny_shapeAdm : ShapeAdm 5 tinyShape := by decide
theorem tiny_adm : Adm 1 1 tinyShape := ⟨by norm_num, by rw [N1_one_one]; exact tiny_shapeAdm⟩
theorem tiny_rs : (∀ l ∈ tinyShape.levels, RSLevel 128 l) ∧ RSAux 128 tinyShape := by decide
theorem tiny_term : TerminalOK {} tinyShape := by decide

noncomputable def tinyRS : RSParams Field128 1 1 where
  field := G06R2.Profiles.gf128Field
  shape := tinyShape
  adm := tiny_adm
  rsLevels := tiny_rs.1
  rsAux := tiny_rs.2
  basisIndep := G06R2.Profiles.gf128_betaIndependent
  terminalOK := tiny_term
  knowledgeBudget := 1 / 2 ^ 100

theorem tiny_closedForm (mode : G4Mode) :
    V03.closedForm (caOf mode) (tinyShape.aux.n2 : ℕ) tinyShape (ell 1 1) (2 ^ 128) ≤ 1 / 2 ^ 100 := by
  rw [ell_one_one]
  cases mode <;> decide +kernel

theorem tiny_budgetHyp (mode : G4Mode) :
    V03.budgetHyp (caOf mode) tinyRS.shape.aux.n2 tinyRS.toParams :=
  Bizook.Capstone.V03.budgetHyp_of_card_ge tinyRS.toParams _ _ (c := 2 ^ 128) (by positivity)
    Bizook.Capstone.field128_fintype_card.ge (tiny_closedForm mode)
    (show (1 : ℚ) / 2 ^ 100 < 1 by norm_num)

/-- **the GF(2^128) capstone at `N = p + q = 2` with NO hypothesis** (every sparse index) -/
theorem tiny_capstone (mode : G4Mode) (idx : SparseIndex Field128 1 1) :
    Bizook.Capstone.Targets.capstoneFor (cs := idx.denote)
      (Bizook.Capstone.P05.bizookModel128 tinyRS idx mode) :=
  Bizook.Capstone.H00.capstone_bizookModel128 tinyRS idx mode (tiny_budgetHyp mode)

/-- the full H04 body (capstone ∧ named extractor ∧ named simulator) at the tiny instance -/
theorem tiny_h04 (mode : G4Mode) (idx : SparseIndex Field128 1 1) :
    Bizook.Capstone.Targets.capstoneFor (cs := idx.denote)
        (Bizook.Capstone.P05.bizookModel128 tinyRS idx mode) ∧
      (∃ hterm, knowledgeWithFor (Bizook.Capstone.P05.bizookModel128 tinyRS idx mode) Unit
        (EB (rsFam tinyRS.field.β) (C07.decColRS tinyRS)
          (Bizook.Capstone.P05.bizookProver tinyRS.toParams idx)
          (Bizook.Capstone.P05.bizookVerifier tinyRS.toParams idx))
        (nativeState (Bizook.Capstone.P05.bizookIOP tinyRS.toParams idx) idx.denote.Sat
          (DB (rsFam tinyRS.field.β) (C07.decColRS tinyRS))
          (chainBad (Bizook.Capstone.P05.bizookChain tinyRS.toParams idx))
          (roundsOf_pos 1 1 tinyRS.shape) hterm)) ∧
      privacyWithFor (Bizook.Capstone.P05.bizookModel128 tinyRS idx mode)
        (Chals Field128 1 1 tinyRS.shape × SimCoins Field128 (ell 1 1) tinyRS.shape)
        (Bizook.Capstone.P05.bizookSim tinyRS.toParams idx) :=
  Bizook.Capstone.H04.corollary_bizookModel128 mode tinyRS idx (by norm_num) rfl (tiny_budgetHyp mode)

/-- the tiny protocol's round count: `ℓ + 5 + Σμ + S = 1 + 5 + 0 + 1 = 7` -/
example : roundsOf 1 1 tinyShape = 7 := by rw [roundsOf, ell_one_one]; decide

end Tiny

end H02Sem

/-! ## 6. RBR knowledge soundness (contract) ⇒ soundness against fixed proofs (generic) -/

namespace H02Sound

section Prefix
variable {α : ℕ → Type} {k : ℕ}

theorem snoc_lt {i : ℕ} (s : Seq α i) (a : α (i + 1)) (j : Fin (i + 1)) (h : j.val < i) :
    s.snoc a j = s ⟨j.val, h⟩ := by
  simp only [Seq.snoc, Fin.snoc, h, dite_true, cast_eq]
  rfl

theorem take_succ_eq_snoc (s : Seq α k) (i : Fin k) :
    s.take (i.val + 1) i.isLt = (s.take i.val (le_of_lt i.isLt)).snoc (s i) := by
  funext j
  by_cases hj : j.val < i.val
  · rw [snoc_lt _ _ j hj]; rfl
  · have hjn : j = Fin.last i.val := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
    subst hjn
    simp only [Seq.snoc, Fin.snoc_last]
    rfl

theorem take_update_of_le (s : Seq α k) (i : Fin k) (r : α (i.val + 1)) :
    Seq.take (Function.update s i r : Seq α k) i.val (le_of_lt i.isLt) =
      s.take i.val (le_of_lt i.isLt) := by
  funext j
  simp only [Seq.take]
  rw [Function.update_of_ne]
  intro h
  have := congrArg Fin.val h
  simp only at this
  exact absurd this (Nat.ne_of_lt j.isLt)

theorem take_update_succ (s : Seq α k) (i : Fin k) (r : α (i.val + 1)) :
    Seq.take (Function.update s i r : Seq α k) (i.val + 1) i.isLt =
      (s.take i.val (le_of_lt i.isLt)).snoc r := by
  rw [take_succ_eq_snoc, take_update_of_le, Function.update_self]

end Prefix

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- **RBR knowledge soundness ⇒ soundness** for a FIXED (non-adaptive) proof sequence. -/
theorem accept_le_sum (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) (hKS : π.KnowledgeSound R κ) (x : Stmt) (hx : ∀ w, ¬ R x w)
    (pf : Seq (ProofString Sym len) π.rounds) :
    prob (fun ρ : Seq Rand π.rounds => π.decision x pf ρ) ≤
      ∑ n : Fin π.rounds, κ (n.val + 1) x := by
  classical
  obtain ⟨C, hCf, hCn, E, S, hS⟩ := hKS
  -- the per-round flip events
  let A : Fin π.rounds → Seq Rand π.rounds → Bool := fun n ρ =>
    !S.afterProver x n.val (pf.take (n.val + 1) n.isLt) (ρ.take n.val (le_of_lt n.isLt)) &&
      S.afterVerifier x (n.val + 1) (pf.take (n.val + 1) n.isLt) (ρ.take (n.val + 1) n.isLt)
  -- Step 1: acceptance forces some flip (empty / proverMoves / full)
  have step1 : ∀ ρ, π.decision x pf ρ = true → ∃ n, A n ρ = true := by
    intro ρ hdec
    by_contra hno
    simp only [not_exists, Bool.not_eq_true] at hno
    have hAV : ∀ m (hm : m ≤ π.rounds),
        S.afterVerifier x m (pf.take m hm) (ρ.take m hm) = false := by
      intro m
      induction m with
      | zero => intro hm; exact S.empty x _ _
      | succ m ih =>
        intro hm
        have hmk : m < π.rounds := hm
        have hAP := S.proverMoves x m (pf.take m (le_of_lt hmk)) (ρ.take m (le_of_lt hmk)) hmk
          (ih (le_of_lt hmk)) (pf ⟨m, hmk⟩)
        rw [← take_succ_eq_snoc pf ⟨m, hmk⟩] at hAP
        have hA := hno ⟨m, hmk⟩
        simp only [A, hAP, Bool.not_false, Bool.true_and] at hA
        exact hA
    have hfull := S.full x pf ρ (hAV π.rounds le_rfl)
    rw [hdec] at hfull
    exact Bool.noConfusion hfull
  -- Step 3: each flip event has probability at most κ
  have step3 : ∀ n : Fin π.rounds, ((Finset.univ.filter fun ρ => A n ρ = true).card : ℚ) /
      Fintype.card (Seq Rand π.rounds) ≤ κ (n.val + 1) x := by
    intro n
    let _ := hCf
    have _ := hCn
    let Q : Seq Rand π.rounds × Rand (n.val + 1) × C → Bool := fun ω =>
      !S.afterProver x n.val (pf.take (n.val + 1) n.isLt) (ω.1.take n.val (le_of_lt n.isLt))
    let P : Seq Rand π.rounds × Rand (n.val + 1) × C → Bool := fun ω =>
      S.afterVerifier x (n.val + 1) (pf.take (n.val + 1) n.isLt)
        ((ω.1.take n.val (le_of_lt n.isLt)).snoc ω.2.1) && Q ω
    have hb : ((Finset.univ.filter fun ω => P ω = true).card : ℚ) /
        (Finset.univ.filter fun ω => Q ω = true).card ≤ κ (n.val + 1) x := by
      have hb0 := hS x n.val n.isLt (Seq Rand π.rounds) Unit
        (fun ρ => (pf.take (n.val + 1) n.isLt, ρ.take n.val (le_of_lt n.isLt), ()))
        (fun _ _ j _ => pf j)
      refine le_trans (le_of_eq ?_) hb0
      unfold condProb
      congr 3
      · ext ω
        simp [P, Q, hx]
    -- the swap bijection Φ(ρ, r, c) = (ρ[n := r], ρ n, c) (an involution)
    let Φ : Seq Rand π.rounds × Rand (n.val + 1) × C ≃ Seq Rand π.rounds × Rand (n.val + 1) × C :=
      { toFun := fun ω => (Function.update ω.1 n ω.2.1, ω.1 n, ω.2.2)
        invFun := fun ω => (Function.update ω.1 n ω.2.1, ω.1 n, ω.2.2)
        left_inv := fun ω => by
          rcases ω with ⟨ρ, r, c⟩
          simp
        right_inv := fun ω => by
          rcases ω with ⟨ρ, r, c⟩
          simp }
    have hset : (Finset.univ.filter fun ω => P ω = true) =
        ((Finset.univ.filter fun ρ => A n ρ = true) ×ˢ
          (Finset.univ : Finset (Rand (n.val + 1) × C))).map Φ.toEmbedding := by
      ext ω
      rcases ω with ⟨ρ, r, c⟩
      rw [Finset.mem_map_equiv]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      show P (ρ, r, c) = true ↔ A n (Function.update ρ n r) = true
      simp only [P, Q, A]
      rw [take_update_succ ρ n r, take_update_of_le ρ n r, Bool.and_comm]
    have hnumeq : (Finset.univ.filter fun ω => P ω = true).card =
        (Finset.univ.filter fun ρ => A n ρ = true).card *
          (Fintype.card (Rand (n.val + 1)) * Fintype.card C) := by
      rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_prod]
    have hnum_le : (Finset.univ.filter fun ω => P ω = true).card ≤
        (Finset.univ.filter fun ω => Q ω = true).card := by
      apply Finset.card_le_card
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Bool.and_eq_true] at hω ⊢
      exact hω.2
    have hden_le : (Finset.univ.filter fun ω => Q ω = true).card ≤
        Fintype.card (Seq Rand π.rounds) * (Fintype.card (Rand (n.val + 1)) * Fintype.card C) := by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Finset.card_le_univ _
    have hRC : (0 : ℚ) < Fintype.card (Rand (n.val + 1)) * Fintype.card C := by
      have h1 := Fintype.card_pos (α := Rand (n.val + 1))
      have h2 := Fintype.card_pos (α := C)
      positivity
    have hΩ : (0 : ℚ) < Fintype.card (Seq Rand π.rounds) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hΩ]
    rcases Nat.eq_zero_or_pos (Finset.univ.filter fun ω => Q ω = true).card with h0 | hpos
    · -- empty conditioning event: numerator empty, and `0 ≤ κ`
      have hk0 : 0 ≤ κ (n.val + 1) x := by simpa [h0] using hb
      have hn0 : (Finset.univ.filter fun ω => P ω = true).card = 0 := Nat.le_zero.mp (h0 ▸ hnum_le)
      rw [hnumeq] at hn0
      have hRCn : Fintype.card (Rand (n.val + 1)) * Fintype.card C ≠ 0 := by
        have h1 := Fintype.card_pos (α := Rand (n.val + 1))
        have h2 := Fintype.card_pos (α := C)
        positivity
      have hc0 : (Finset.univ.filter fun ρ => A n ρ = true).card = 0 :=
        (Nat.mul_eq_zero.mp hn0).resolve_right hRCn
      rw [hc0]; simp only [Nat.cast_zero]; positivity
    · have hdenQ : (0 : ℚ) < (Finset.univ.filter fun ω => Q ω = true).card := by exact_mod_cast hpos
      have hb' := (div_le_iff₀ hdenQ).mp hb
      have hk0 : 0 ≤ κ (n.val + 1) x := le_trans (div_nonneg (Nat.cast_nonneg _) hdenQ.le) hb
      have h1 : ((Finset.univ.filter fun ρ => A n ρ = true).card : ℚ) *
          (Fintype.card (Rand (n.val + 1)) * Fintype.card C) =
          (Finset.univ.filter fun ω => P ω = true).card := by
        rw [hnumeq]; push_cast; ring
      have h2 : ((Finset.univ.filter fun ω => Q ω = true).card : ℚ) ≤
          Fintype.card (Seq Rand π.rounds) * (Fintype.card (Rand (n.val + 1)) * Fintype.card C) := by
        exact_mod_cast hden_le
      have h3 : ((Finset.univ.filter fun ρ => A n ρ = true).card : ℚ) *
          (Fintype.card (Rand (n.val + 1)) * Fintype.card C) ≤
          (κ (n.val + 1) x * Fintype.card (Seq Rand π.rounds)) *
            (Fintype.card (Rand (n.val + 1)) * Fintype.card C) := by
        rw [h1]
        calc ((Finset.univ.filter fun ω => P ω = true).card : ℚ)
            ≤ κ (n.val + 1) x * (Finset.univ.filter fun ω => Q ω = true).card := hb'
          _ ≤ κ (n.val + 1) x * (Fintype.card (Seq Rand π.rounds) *
                (Fintype.card (Rand (n.val + 1)) * Fintype.card C)) :=
              mul_le_mul_of_nonneg_left h2 hk0
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 hRC
  -- Step 2: union bound
  have hsub : (Finset.univ.filter fun ρ => π.decision x pf ρ = true) ⊆
      Finset.univ.biUnion (fun n => Finset.univ.filter fun ρ => A n ρ = true) := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨n, hn⟩ := step1 ρ hρ
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨n, hn⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hΩ : (0 : ℚ) < Fintype.card (Seq Rand π.rounds) := by exact_mod_cast Fintype.card_pos
  unfold prob
  calc ((Finset.univ.filter fun ρ => π.decision x pf ρ = true).card : ℚ) /
        Fintype.card (Seq Rand π.rounds)
      ≤ (∑ n : Fin π.rounds, ((Finset.univ.filter fun ρ => A n ρ = true).card : ℚ)) /
          Fintype.card (Seq Rand π.rounds) := by
        apply div_le_div_of_nonneg_right _ hΩ.le
        rw [← Nat.cast_sum]
        exact_mod_cast hcard
    _ = ∑ n : Fin π.rounds, ((Finset.univ.filter fun ρ => A n ρ = true).card : ℚ) /
          Fintype.card (Seq Rand π.rounds) := by
        rw [Finset.sum_div]
    _ ≤ ∑ n : Fin π.rounds, κ (n.val + 1) x := Finset.sum_le_sum fun n _ => step3 n

end H02Sound

/-! ## 7. Consequences of the headline: false statements are rejected (non-vacuity) -/

namespace H02Sem
open Bizook.Capstone
attribute [local instance] Bizook.Capstone.H04.instDecidableEqField128

/-- at every exhibited GF(2^128) profile, every index, every statement WITHOUT a witness and every
fixed proof sequence: the named verifier accepts with probability `≤ 2^-100` -/
theorem profile_soundness (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) (x : Fin 64 → Field128)
    (hx : ∀ w, ¬ idx.denote.Sat x w)
    (pf : Proofs Field128 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape) :
    prob (fun ρ : Chals Field128 64 (2 ^ k - 64) (V04.rsParams mode k hk).shape =>
      (mkIOP (P00.prover (rsFam (V04.rsParams mode k hk).field.β) idx.denote)
        (P01.verifier (rsFam (V04.rsParams mode k hk).field.β) idx.denote)).decision x pf ρ) ≤
      1 / 2 ^ 100 := by
  obtain ⟨_, hks, _, _, hb, _, _⟩ := profile_semantics mode k hk idx
  exact (H02Sound.accept_le_sum _ _ _ hks x hx pf).trans (hb x).2

/-- a concrete index at `p = q = 1`: the single nontrivial constraint `x₀ · x₀ = 0` -/
noncomputable def idxU : SparseIndex Field128 1 1 := ⟨[(.inl 0, .inl 0, 1)], [(.inl 0, .inl 0, 1)], []⟩

/-- `x = 1` has NO witness -/
theorem idxU_unsat (w : Fin 1 → Field128) : ¬ idxU.denote.Sat (fun _ => 1) w := by
  intro h
  have h0 := h (.inl 0)
  simp [idxU, SparseIndex.denote, denoteMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h0

/-- `x = 0` is satisfied by EVERY witness -/
theorem idxU_sat (w : Fin 1 → Field128) : idxU.denote.Sat (fun _ => 0) w := by
  intro i
  rcases i with i | i <;> fin_cases i <;>
    simp [idxU, SparseIndex.denote, denoteMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- tiny instance, FALSE statement: every fixed proof is accepted with probability `≤ 2^-100` -/
theorem tiny_soundness (mode : G4Mode) (pf : Proofs Field128 1 1 tinyShape) :
    prob (fun ρ : Chals Field128 1 1 tinyShape =>
      (Bizook.Capstone.P05.bizookIOP tinyRS.toParams idxU).decision (fun _ => 1) pf ρ) ≤
      1 / 2 ^ 100 := by
  obtain ⟨⟨_, hks, _, _⟩, hb⟩ := tiny_capstone mode idxU
  have hks' : (Bizook.Capstone.P05.bizookIOP tinyRS.toParams idxU).KnowledgeSound idxU.denote.Sat
      (declaredLedger (F := Field128) (p := 1) (caOf mode) tinyRS.shape.aux.n2 1 tinyRS.shape) := hks
  exact (H02Sound.accept_le_sum _ _ _ hks' _ idxU_unsat pf).trans (hb (fun _ => 1)).2.2.2.2.2.2.1

/-- tiny instance, TRUE statement: the honest prover is accepted with probability exactly `1` -/
theorem tiny_completeness (mode : G4Mode) (w : Fin 1 → Field128) :
    prob (fun cρ : Coins Field128 1 1 tinyShape × Chals Field128 1 1 tinyShape =>
      (Bizook.Capstone.P05.bizookIOP tinyRS.toParams idxU).decision (fun _ => 0)
        ((Bizook.Capstone.P05.bizookIOP tinyRS.toParams idxU).honest (fun _ => 0) w cρ.1 cρ.2)
        cρ.2) = 1 := by
  obtain ⟨⟨hc, _, _, _⟩, _⟩ := tiny_capstone mode idxU
  exact hc (fun _ => 0) w (idxU_sat w)

end H02Sem

#print axioms H02Sem.profile_semantics
#print axioms H02Sem.generic_semantics
#print axioms H02Sem.q4_irrelevant
#print axioms H02Sem.denote_surjective
#print axioms H02Sem.tiny_capstone
#print axioms H02Sem.tiny_h04
#print axioms H02Sound.accept_le_sum
#print axioms H02Sem.profile_soundness
#print axioms H02Sem.idxU_unsat
#print axioms H02Sem.idxU_sat
#print axioms H02Sem.tiny_soundness
#print axioms H02Sem.tiny_completeness
