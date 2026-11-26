import Bizook

/-!
# H02 delta — semantic closure of the nine-size GF(2^128) capstone (`Work/H04All`, `Work/V04All`)

Independent auditor file (not a project deliverable). Run from the Lake root of the clean clone:
`lake env lean <repo>/evidence/H02/delta/Semantics.lean`.

1. Exact elaborated types of the delta headlines and of the definitions they rest on.
2. `profileAll_contract`: the auditor's OWN reading of `H04All.profileAll`, written in the
   vocabulary of the UNCHANGED contract (`Review/IOPContract.lean`): perfect completeness,
   round-by-round knowledge soundness with `κ = declaredLedger`, HVZK with `ζ = 0`, per-string
   query bounds, `0 ≤ κ_r` and `Σκ ≤ 2^-100`, the named straight-line extractor `E_B` (reads only
   `Π₁`, coins `Unit`), and the named simulator whose view law is EXACTLY the honest one — at every
   `k ∈ [16, 24]`, both G-4 modes, every sparse index. Proved by projections and `rfl` only.
3. The named-model form (`corollary_profileAll`) is about the SAME model, extractor and simulator.
4. The frozen `G06R2.H04.Target` (rev 7) at the integrated slot families — with the producer
   definitions written INLINE — specialises to the nine bundles with every premise discharged.
5. Bundle data: field GF(2^128) (Mathlib `GaloisField 2 128`), `e = 128`, Q4 reading (A) bound 512,
   budget `2^-100`, one bundle for both modes; relation to the five H02-audited H04 profiles
   (equal shapes at 16/19/20/23; at 2^24 the nine-size bundle uses `smr24fb` in BOTH modes,
   while `H04.profile .factor1 24` was about `smr24`).
6. Non-degeneracy: every shape non-empty and RS-admissible, `Σκ ≥ 2^-101 > 0` (no zero ledger),
   no premise, `k` ranges over exactly `16 … 24`.
-/

open IOPContract Bizook.Bsm2 G06R2

namespace H02DeltaSem

/-! ## 1. Exact types -/

#check @Bizook.Capstone.H04All.profileAll
#check @Bizook.Capstone.H04All.corollary_profileAll
#check @Bizook.Capstone.H04All.capstone_profileAll128
#check @Bizook.Capstone.H04All.corollary_profileAll_both
#check @Bizook.Capstone.V04All.v04profileAll
#check @Bizook.Capstone.V04All.h04_premisesAll
#check @Bizook.Capstone.V04All.admissibleN_allRule
#check @Bizook.Capstone.V04All.rule_eq_allTable
#check @Bizook.Capstone.V04All.gridAll
#print Bizook.Capstone.V04All.V04profileAll
#print Bizook.Capstone.V04All.rsParamsAll
#print Bizook.Capstone.V04All.allTable
#print Bizook.Capstone.V04All.allProfile
#print Bizook.Capstone.V04All.admissibleNAll
#print Bizook.Capstone.V04All.allRule
#print Bizook.Capstone.V04All.lamAll
#print Bizook.Capstone.V04All.lamOKAll
#print Bizook.Capstone.V04All.genAt
#print Bizook.Capstone.V04All.level0All
#print Bizook.Capstone.V04All.stagesAll
#print Bizook.Capstone.V04All.switchLevel
#print Bizook.Capstone.V04All.pick
#print Bizook.Capstone.V04All.mkLevelOut
#print Bizook.Capstone.V04All.fixLevel
#print Bizook.Capstone.V04All.fixAux
#print Bizook.Capstone.V04All.noShape
#print G06R2.RS.V04shape
#print G06R2.RS.RSAdmissible
#print G06R2.RS.admissibleN
#print Bizook.Bsm2.ShapeAdm
#print Bizook.Bsm2.RSLevel
#print Bizook.Bsm2.RSAux
#print Bizook.Bsm2.TerminalOK
#print Bizook.Capstone.V04.minT
#print Bizook.Capstone.V04.dom4
#print Bizook.Capstone.V04.smrB0
#print Bizook.Capstone.V04.smrC0
#print Bizook.Capstone.V04.lamGrid

/-! ## 2. The headline in the contract's own words, nine sizes, both modes -/

section Profile
open Bizook.Capstone
attribute [local instance] Bizook.Capstone.H04All.instDecidableEqField128

/-- **`H04All.profileAll` in the contract's own words** (GF(2^128), `p = 64`, `q = 2^k − 64`,
EVERY `k` with `16 ≤ k ≤ 24`, both G-4 modes, every sparse index), with the producers written
inline: (0) round count; (1) perfect completeness; (2) RBR knowledge soundness with the declared
errors `κ` — the UNCHANGED contract predicate; (3) HVZK with error `0`; (4) per-string field-cell
query bounds; (5) `0 ≤ κ_r` and `Σ_r κ_r ≤ 2^-100`; (6) the KS body for the NAMED straight-line
extractor `x, Π, () ↦ D_B(Π₁)` with the Berlekamp–Welch column decoder `C07.decColRS`; (7) the
NAMED simulator (input `x` and its own coins only) has EXACTLY the honest view law. -/
theorem profileAll_contract (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    let P := V04All.rsParamsAll mode k h16 h24
    let π := mkIOP (Bizook.Capstone.P00.prover (rsFam P.field.β) idx.denote)
      (Bizook.Capstone.P01.verifier (rsFam P.field.β) idx.denote)
    let κ := declaredLedger (F := Field128) (p := 64) (caOf mode) P.shape.aux.n2 (2 ^ k - 64) P.shape
    π.rounds = roundsOf 64 (2 ^ k - 64) P.shape ∧
    π.Complete idx.denote.Sat ∧
    π.KnowledgeSound idx.denote.Sat κ ∧
    π.ZeroKnowledge idx.denote.Sat (fun _ => 0) ∧
    π.QueryComplexity (queries (F := Field128) 64 (2 ^ k - 64) P.shape) ∧
    (∀ x, (∀ j : Fin π.rounds, 0 ≤ κ (j.val + 1) x) ∧
      (∑ j : Fin π.rounds, κ (j.val + 1) x) ≤ 1 / 2 ^ 100) ∧
    (∃ S : π.StateFunction, KnowledgeSoundWith π idx.denote.Sat κ Unit
        (fun x pf _ => DB (rsFam P.field.β) (Bizook.Capstone.C07.decColRS P) x
          (pf ⟨0, roundsOf_pos 64 (2 ^ k - 64) P.shape⟩)) S) ∧
    (∀ x w, idx.denote.Sat x w →
      ∀ test : View (Fin 64 → Field128) (fun _ => Field128) (len 64 (2 ^ k - 64) P.shape)
          (Rand Field128 64 (2 ^ k - 64) P.shape) π.rounds → Bool,
        prob (fun cρ : Coins Field128 64 (2 ^ k - 64) P.shape × Chals Field128 64 (2 ^ k - 64) P.shape =>
            test (π.view x w cρ.1 cρ.2)) =
          prob (fun c : Chals Field128 64 (2 ^ k - 64) P.shape ×
                SimCoins Field128 (ell 64 (2 ^ k - 64)) P.shape =>
            test (M03.simOf (Bizook.Capstone.P01.verifier (rsFam P.field.β) idx.denote)
              (Bizook.Capstone.M02.psi (rsFam P.field.β) idx.denote) Bizook.Capstone.M02.canon x c))) := by
  intro P π κ
  obtain ⟨⟨⟨hc, hks, hzk, hq⟩, hb⟩, ⟨_, hnamed⟩, hsim⟩ :=
    Bizook.Capstone.H04All.profileAll mode k h16 h24 idx
  refine ⟨rfl, hc, hks, hzk, hq, fun x => ⟨(hb x).1, (hb x).2.2.2.2.2.2.1⟩, ⟨_, hnamed⟩,
    fun x w hw test => ?_⟩
  have h0 : |prob (fun cρ : Coins Field128 64 (2 ^ k - 64) P.shape × Chals Field128 64 (2 ^ k - 64) P.shape =>
            test (π.view x w cρ.1 cρ.2)) -
          prob (fun c : Chals Field128 64 (2 ^ k - 64) P.shape ×
                SimCoins Field128 (ell 64 (2 ^ k - 64)) P.shape =>
            test (M03.simOf (Bizook.Capstone.P01.verifier (rsFam P.field.β) idx.denote)
              (Bizook.Capstone.M02.psi (rsFam P.field.β) idx.denote) Bizook.Capstone.M02.canon x c))| ≤ 0 :=
    hsim x w hw test
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- the model's other `BoundsValid` fields: privacy error `0 ≤ 0`, knowledge budget `2^-100 < 1` -/
theorem profileAll_budgets (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    let m := P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode
    ∀ x, m.bounds.privacyError x = 0 ∧ m.budgets.privacy x = 0 ∧ m.budgets.knowledge x = 1 / 2 ^ 100 ∧
      m.budgets.knowledge x < 1 := by
  intro m x
  exact ⟨rfl, rfl, rfl, by norm_num [m, P05.bizookModel128, P05.bizookModel, P05.bizookModelCA, mkModel,
    V04All.rsParamsAll, RSParams.toParams]⟩

/-! ## 3. The named-model form is about the same objects -/

/-- `corollary_profileAll`'s model IS `profileAll`'s (`rfl`) -/
theorem named_model_eq (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode =
      mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
        (H04.slotProver (V04All.rsParamsAll mode k h16 h24) idx)
        (H04.slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)
        (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
          (V04All.rsParamsAll mode k h16 h24).shape) := rfl

/-- … and its named simulator IS the frozen `M03.simOf` at the slot families (`rfl`) -/
theorem named_sim_eq (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    P05.bizookSim (V04All.rsParamsAll mode k h16 h24).toParams idx =
      M03.simOf (H04.slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)
        (H04.slotPsi (V04All.rsParamsAll mode k h16 h24) idx)
        (H04.slotCanon (V04All.rsParamsAll mode k h16 h24) idx) :=
  P05.bizookSim_eq _ _

/-- the GF(2^128) `Targets.capstoneFor` used by H04All is the generic `Generic.Targets.capstoneFor`
that SPEC §13.4 names (definitionally) -/
theorem capstoneFor_generic (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Bizook.Capstone.Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode) ↔
      Bizook.Capstone.Generic.Targets.capstoneFor
        (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode) := Iff.rfl

/-! ## 4. The frozen `H04.Target`, producers INLINE, specialised to the nine bundles -/

/-- the frozen `G06R2.H04.Target` (rev 7) at the producer definitions themselves (not the H04
abbrevs), for both modes … -/
theorem frozen_target_inline (mode : G4Mode) :
    G06R2.H04.Target mode
      (fun P idx => Bizook.Capstone.P00.prover P.toParams.code idx.denote)
      (fun P idx => Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
      (fun P => Bizook.Capstone.C07.decColRS P)
      (fun P idx => Bizook.Capstone.R00.chain idx.denote P.toParams.code
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote))
      (fun P idx => Bizook.Capstone.M02.psi P.toParams.code idx.denote)
      (fun _ _ => Bizook.Capstone.M02.canon) :=
  Bizook.Capstone.H04.target mode

/-- … whose three premises hold at every nine-size bundle (so the body of the frozen target is
delivered with NO hypothesis at `k = 16 … 24`); this is exactly `H04All.profileAll`'s statement -/
theorem frozen_premises_hold (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    64 + (2 ^ k - 64) ≤ 2 ^ 24 ∧ (V04All.rsParamsAll mode k h16 h24).knowledgeBudget = 1 / 2 ^ 100 ∧
      V03.budgetHyp (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2
        (V04All.rsParamsAll mode k h16 h24).toParams :=
  V04All.h04_premisesAll mode k h16 h24

/-- `profileAll`'s EXACT statement (`type_of%`) re-derived from the INLINE frozen target and the
premises: the kernel accepts this term only if `profileAll` states the frozen `H04.Target` body at
`P := rsParamsAll mode k`, with the producer definitions — not a weakening -/
theorem profileAll_from_frozen (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    type_of% (Bizook.Capstone.H04All.profileAll mode k h16 h24 idx) :=
  let h := frozen_premises_hold mode k h16 h24
  frozen_target_inline mode 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24) idx h.1 h.2.1 h.2.2

/-- same for the named-model form -/
theorem corollaryAll_from_frozen (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    type_of% (Bizook.Capstone.H04All.corollary_profileAll mode k h16 h24 idx) :=
  let h := frozen_premises_hold mode k h16 h24
  frozen_target_inline mode 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24) idx h.1 h.2.1 h.2.2

/-! ## 5. Bundle data -/

theorem field128_is_galoisField : Bizook.Capstone.Field128 = GaloisField 2 128 := rfl
theorem field128_card : Fintype.card Bizook.Capstone.Field128 = 2 ^ 128 :=
  Bizook.Capstone.field128_fintype_card

theorem bundle_data (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    (V04All.rsParamsAll mode k h16 h24).field = G06R2.Profiles.gf128Field ∧
    (V04All.rsParamsAll mode k h16 h24).field.e = 128 ∧
    (V04All.rsParamsAll mode k h16 h24).shape = V04All.allTable k ∧
    (V04All.rsParamsAll mode k h16 h24).terminal = { reading := .ua, bound := 512 } ∧
    (V04All.rsParamsAll mode k h16 h24).knowledgeBudget = 1 / 2 ^ 100 ∧
    (V04All.rsParamsAll mode k h16 h24).toParams.code = rsFam G06R2.Profiles.gf128Field.β :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- one bundle for both ledgers -/
theorem bundle_mode_indep (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    V04All.rsParamsAll .factor1 k h16 h24 = V04All.rsParamsAll .columnUnion k h16 h24 := rfl

/-- per size, the bundle's shape is the named SPEC v3.4 table entry -/
theorem allTable_entries :
    V04All.allTable 16 = G06R2.Profiles.smr16 ∧ V04All.allTable 17 = V04All.smr17 ∧
    V04All.allTable 18 = V04All.smr18 ∧ V04All.allTable 19 = G06R2.Profiles.smr19 ∧
    V04All.allTable 20 = G06R2.Profiles.smr20 ∧ V04All.allTable 21 = V04All.smr21 ∧
    V04All.allTable 22 = V04All.smr22 ∧ V04All.allTable 23 = G06R2.Profiles.smr23 ∧
    V04All.allTable 24 = G06R2.Profiles.smr24fb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- relation to the five H02-audited H04 bundles: at 16/19/20/23 the shapes coincide with BOTH of
V04's tables; at 2^24 the nine-size bundle equals V04's COLUMN-UNION bundle (`smr24fb`), and differs
from V04's FACTOR-1 bundle (`smr24`): `H04All.profileAll .factor1 24` is NOT `H04.profile .factor1 24` -/
theorem relation_to_H04 :
    (∀ k (hk : k ∈ G06R2.RS.smrExps) (h16 : 16 ≤ k) (h24 : k ≤ 24),
      (V04All.rsParamsAll .columnUnion k h16 h24).shape = (V04.rsParams .columnUnion k hk).shape) ∧
    (∀ k (hk : k ∈ ([16, 19, 20, 23] : List ℕ)) (h16 : 16 ≤ k) (h24 : k ≤ 24),
      (V04All.rsParamsAll .factor1 k h16 h24).shape =
        (V04.rsParams .factor1 k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide)).shape) ∧
    (V04All.rsParamsAll .factor1 24 (by norm_num) le_rfl).shape ≠
      (V04.rsParams .factor1 24 (by decide)).shape := by
  refine ⟨fun k hk _ _ => V04All.allTable_eq_smrProfileFb k hk, fun k hk _ _ => ?_, ?_⟩
  · exact V04All.allTable_eq_smrProfile k hk
  · exact V04All.allTable_24_ne_smr24

/-! ## 6. Non-degeneracy -/

/-- every nine-size shape: non-empty, RS-admissible, terminal OK, ledger within budget — both modes
(the frozen per-shape card) -/
theorem card_both (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    RS.V04shape .factor1 {} 64 (2 ^ k - 64) (V04All.allTable k) ∧
      RS.V04shape .columnUnion {} 64 (2 ^ k - 64) (V04All.allTable k) :=
  V04All.v04shape_allTable k h16 h24

theorem levels_nonempty (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) : (V04All.allTable k).levels ≠ [] :=
  (card_both k h16 h24).1.1.1

/-- the ledger is NOT degenerate: `Σκ ≥ 2^-101` (strictly positive) under both ledgers at all nine
sizes; with `Σκ ≤ 2^-100` the margin is `< 1` bit at every size -/
theorem ledger_lower :
    ∀ k ∈ V04All.allExps,
      1 / 2 ^ 101 ≤ V03.closedForm (caOf .factor1) (V04All.allTable k).aux.n2 (V04All.allTable k)
          (ell 64 (2 ^ k - 64)) (2 ^ 128) ∧
      1 / 2 ^ 101 ≤ V03.closedForm (caOf .columnUnion) (V04All.allTable k).aux.n2 (V04All.allTable k)
          (ell 64 (2 ^ k - 64)) (2 ^ 128) := by
  decide +kernel

/-- `ell = k` at the nine sizes (so `queries`/`rounds` use the right `ℓ`) -/
theorem ell_all : ∀ k ∈ V04All.allExps, ell 64 (2 ^ k - 64) = k := by decide +kernel

end Profile

end H02DeltaSem

#print axioms H02DeltaSem.profileAll_contract
#print axioms H02DeltaSem.profileAll_budgets
#print axioms H02DeltaSem.named_model_eq
#print axioms H02DeltaSem.named_sim_eq
#print axioms H02DeltaSem.capstoneFor_generic
#print axioms H02DeltaSem.frozen_target_inline
#print axioms H02DeltaSem.profileAll_from_frozen
#print axioms H02DeltaSem.corollaryAll_from_frozen
#print axioms H02DeltaSem.bundle_data
#print axioms H02DeltaSem.relation_to_H04
#print axioms H02DeltaSem.card_both
#print axioms H02DeltaSem.ledger_lower
#print axioms H02DeltaSem.ell_all
