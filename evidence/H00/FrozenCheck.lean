import Bizook.Capstone.Work.H00

/-! H00 frozen check (TargetsRev2 rev 7, sha256 f892871d…). Each `example` restates a FROZEN type
and closes it with a delivered H00 theorem.

1. `G06R2.H00.Target` at the integrated slots (prover P00, verifier P01, C R00, Psi/canon M02,
   ledger `declaredLedger ca ca2 q P.shape`), and its body unfolded BY HAND (three premises; three
   conclusions), with the contract capstone unfolded to `Model.Contract ∧ Model.BoundsValid` and
   further to `IOP.Fulfils` with the model's own instances and bounds.
2. SAME MODEL: the contract's `capstone_of_parts` instantiated at ONE `m`, each premise closed by
   the delivered `*_part` at that `m`; the P05 model equations (protocol, rounds, coins, challenge
   types, oracle layout `len`, ledger, privacy error, queries, budgets) for that `m`.
3. P05 named-model forms (`bizookModelCA`, `bizookModel`), the frozen target at P05's slot names.
4. RS bundles: only `budgetHyp` left (`CodeHyps` via S06.codeHyps_rs, DC via C07.c07_target).
5. GF(2^128): `bizookModel128` (generic and retained `Capstone.Targets` names); non-vacuity at the
   V04 exhibited SM-R profiles with NO hypothesis. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.H00.Target

section Slots
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ### 1. The frozen target at the integrated slots -/

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote)
      (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
      (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon ca ca2 :=
  Bizook.Capstone.H00.target P idx decCol ca ca2

/-- the frozen body unfolded BY HAND: the three premises are exactly CodeHyps, C07.DC, budgetHyp -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    CodeHyps P.code P.shape ca ca2 →
    C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
    V03.budgetHyp ca ca2 P →
      Bizook.Capstone.Generic.Targets.capstoneFor
          (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
            (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape)) ∧
        G06R2.S06.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape)
          (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
          ca ca2 ∧
        privacyWithFor
          (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
            (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape))
          (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
          (M03.simOf (Bizook.Capstone.P01.verifier P.code idx.denote)
            (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon) :=
  Bizook.Capstone.H00.target P idx decCol ca ca2

/-- the capstone conjunct unfolded to the contract: `Model.Capstone = Contract ∧ BoundsValid`,
`Contract` = `IOP.Fulfils R κ ζ queries` under the model's own instances -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    let m := mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape)
    (letI := m.coinsFinite; letI := m.coinsNonempty; letI := m.randomFinite;
      letI := m.randomNonempty; letI := m.relationDecidable;
      m.protocol.Fulfils idx.denote.Sat m.bounds.knowledgeError m.bounds.privacyError
        m.bounds.queries) ∧ m.BoundsValid :=
  (Bizook.Capstone.H00.target P idx decCol ca ca2 hC hDC hB).1

/-- the named-extractor conjunct with its premises applied (E_B, Unit coins, nativeState) and the
named simulator conjunct (`M03.simOf`, error 0) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ∃ hterm : TerminalLaw (mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote)) idx.denote.Sat (DB P.code decCol)
        (chainBad (Bizook.Capstone.R00.chain idx.denote P.code
          (Bizook.Capstone.P01.verifier P.code idx.denote))) (roundsOf_pos p q P.shape),
      knowledgeWithFor
        (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape))
        Unit
        (EB P.code decCol (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote))
        (nativeState (mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
            (Bizook.Capstone.P01.verifier P.code idx.denote)) idx.denote.Sat (DB P.code decCol)
          (chainBad (Bizook.Capstone.R00.chain idx.denote P.code
            (Bizook.Capstone.P01.verifier P.code idx.denote))) (roundsOf_pos p q P.shape) hterm) :=
  Bizook.Capstone.H00.named_extractor P idx decCol ca ca2 hC hDC

/-! ### 2. Same model: `capstone_of_parts` at ONE `m`; P05 model equations of that `m` -/

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).Capstone :=
  ProofTargets.Model.capstone_of_parts (Bizook.Capstone.P05.bizookModelCA P idx ca ca2)
    (Bizook.Capstone.H00.completeness_part P idx ca ca2)
    (Bizook.Capstone.H00.knowledge_part P idx decCol ca ca2 hC hDC)
    (Bizook.Capstone.H00.zk_part P idx ca ca2 hC)
    (Bizook.Capstone.H00.query_part P idx ca ca2)
    (Bizook.Capstone.H00.bounds_part P idx ca ca2 hB)

/-- the `m` of every part IS P05's named model (frozen `mkModel`, frozen `declaredLedger`) -/
example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape) =
      Bizook.Capstone.P05.bizookModelCA P idx ca ca2 :=
  (Bizook.Capstone.P05.bizookModelCA_eq P idx ca ca2).symm

/-- parameters, coins, challenges, oracle layout, query program, ledger, budgets of that `m` -/
example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    let m := Bizook.Capstone.P05.bizookModelCA P idx ca ca2
    m.protocol = mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote) ∧
      m.protocol.rounds = roundsOf p q P.shape ∧
      m.len = len p q P.shape ∧ m.Rand = Rand F p q P.shape ∧ m.Coins = Coins F p q P.shape ∧
      m.bounds.knowledgeError = declaredLedger ca ca2 q P.shape ∧
      m.bounds.privacyError = (fun _ => 0) ∧
      m.bounds.queries = queries (F := F) p q P.shape ∧
      m.budgets.knowledge = (fun _ => P.knowledgeBudget) :=
  ⟨Bizook.Capstone.P05.protocol_eq P idx ca ca2, Bizook.Capstone.P05.rounds_eq P idx ca ca2,
    Bizook.Capstone.P05.len_eq P idx ca ca2, Bizook.Capstone.P05.Rand_eq P idx ca ca2,
    Bizook.Capstone.P05.Coins_eq P idx ca ca2, Bizook.Capstone.P05.knowledgeError_eq P idx ca ca2,
    Bizook.Capstone.P05.privacyError_eq P idx ca ca2, Bizook.Capstone.P05.queries_eq P idx ca ca2,
    Bizook.Capstone.P05.knowledgeBudget_eq P idx ca ca2⟩

/-- the ledger of that `m` is the V02-verified declared ledger (decl ∧ dom ∧ just ∧ nonneg), and
V02's named package (V02 ∧ S06 ∧ M08 targets) is at the same named slots and ledger -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.V02.Target P idx.denote ca ca2
        (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).bounds.knowledgeError ∧
      G06R2.S06.Target P idx decCol (Bizook.Capstone.P05.bizookProver P idx)
        (Bizook.Capstone.P05.bizookVerifier P idx)
        (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).bounds.knowledgeError
        (Bizook.Capstone.P05.bizookChain P idx) ca ca2 :=
  ⟨(Bizook.Capstone.V02.named_package P idx decCol ca ca2).1,
    (Bizook.Capstone.V02.named_package P idx decCol ca ca2).2.1⟩

/-- the audit conjunction of the five parts about ONE `m` -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    let m := Bizook.Capstone.P05.bizookModelCA P idx ca ca2
    Bizook.Capstone.Generic.Targets.completenessFor m ∧
      Bizook.Capstone.Generic.Targets.knowledgeFor m ∧
      Bizook.Capstone.Generic.Targets.privacyFor m ∧
      Bizook.Capstone.Generic.Targets.queriesFor m ∧
      Bizook.Capstone.Generic.Targets.budgetsFor m :=
  Bizook.Capstone.H00.parts P idx decCol ca ca2 hC hDC hB

/-! ### 3. P05 named-model forms -/

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookChain P idx)
      (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon ca ca2 :=
  Bizook.Capstone.H00.target_named P idx decCol ca ca2

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    Bizook.Capstone.Generic.Targets.capstoneFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2) ∧
      G06R2.S06.Target P idx decCol (Bizook.Capstone.P05.bizookProver P idx)
        (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedgerCA P ca ca2)
        (Bizook.Capstone.P05.bizookChain P idx) ca ca2 ∧
      privacyWithFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (Bizook.Capstone.P05.bizookSim P idx) :=
  Bizook.Capstone.H00.named P idx decCol ca ca2 hC hDC hB

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp ca ca2 P) :
    Bizook.Capstone.Generic.Targets.capstoneFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2) :=
  Bizook.Capstone.H00.capstone_bizookModelCA P idx decCol ca ca2 hC hDC hB

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Bizook.Capstone.Generic.Targets.capstoneFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  Bizook.Capstone.H00.capstone_bizookModel P idx decCol mode hC hDC hB

/-- consistency with P05's own slot tie `h00_capstone_mode` -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P) :
    Bizook.Capstone.Generic.Targets.capstoneFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  Bizook.Capstone.P05.h00_capstone_mode P idx decCol mode
    (Bizook.Capstone.H00.target_named P idx decCol _ _) hC hDC hB

end Slots

/-! ### 4. RS bundles: only `budgetHyp` left -/

section RS
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the frozen H00 target at an RS bundle with decoder slot `C07.decColRS P`, CA `(caOf mode, n2)`:
the two code/decoder premises are discharged by integrated producers, leaving `budgetHyp` -/
example (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams →
      Bizook.Capstone.Generic.Targets.capstoneFor
        (Bizook.Capstone.P05.bizookModel P.toParams idx mode) :=
  Bizook.Capstone.H00.capstone_rs mode P idx

example (mode : G4Mode) (P : RSParams F p q) :
    CodeHyps P.toParams.code P.toParams.shape (caOf mode) P.shape.aux.n2 ∧
      C07.DC P.toParams.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad
        (Bizook.Capstone.C07.decColRS P) :=
  ⟨Bizook.Capstone.S06.codeHyps_rs mode P, Bizook.Capstone.C07.c07_target P⟩

example (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    (G06R2.H00.Target P.toParams idx (Bizook.Capstone.C07.decColRS P)
      (Bizook.Capstone.P00.prover P.toParams.code idx.denote)
      (Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
      (Bizook.Capstone.R00.chain idx.denote P.toParams.code
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote))
      (Bizook.Capstone.M02.psi P.toParams.code idx.denote) Bizook.Capstone.M02.canon
      (caOf mode) P.shape.aux.n2) ∧
    Bizook.Capstone.Generic.Targets.capstoneFor
      (mkModel P.toParams idx (Bizook.Capstone.P00.prover P.toParams.code idx.denote)
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) :=
  ⟨Bizook.Capstone.H00.target P.toParams idx _ _ _, (Bizook.Capstone.H00.target_rs mode P idx hB).1⟩

end RS

/-! ### 5. GF(2^128) -/

section GF128
open Bizook.Capstone
noncomputable local instance : DecidableEq Field128 := Classical.decEq _

example {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) (mode : G4Mode)
    (hB : V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams) :
    Bizook.Capstone.Targets.capstoneFor (cs := idx.denote) (P05.bizookModel128 P idx mode) :=
  Bizook.Capstone.H00.capstone_bizookModel128' P idx mode hB

/-- non-vacuity: SM-R 2^20, both G-4 modes, every index, NO hypothesis -/
example (mode : G4Mode) (idx : SparseIndex Field128 64 (2 ^ 20 - 64)) :
    Bizook.Capstone.Generic.Targets.capstoneFor
      (P05.bizookModel128 (Bizook.Capstone.V04.rsParams mode 20 (by decide)) idx mode) :=
  Bizook.Capstone.H00.capstone_profile mode 20 (by decide) idx

/-- non-vacuity of the premises themselves at the profile: they are inhabited -/
example (mode : G4Mode) :
    let P := Bizook.Capstone.V04.rsParams mode 20 (by decide)
    CodeHyps P.toParams.code P.toParams.shape (caOf mode) P.shape.aux.n2 ∧
      C07.DC P.toParams.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad
        (Bizook.Capstone.C07.decColRS P) ∧
      V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  ⟨Bizook.Capstone.S06.codeHyps_rs mode _, Bizook.Capstone.C07.c07_target _,
    (Bizook.Capstone.V04.h04_premises mode 20 (by decide)).2.2⟩

end GF128
