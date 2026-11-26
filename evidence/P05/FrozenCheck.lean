import Bizook.Capstone.Work.P05

/-! P05 frozen check against `Bizook/Capstone/TargetsRev2.lean` (rev 6): the named model is
accepted by the frozen `mkModel` with the integrated slots, and the frozen `P05.Target` holds. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.mkModel
#check @G06R2.P05.Target
#check @Bizook.Capstone.P05.bizookModel

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the frozen P05 target at prover := P00, verifier := P01, κ := V02a declared ledger -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.P05.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote)
      (Bizook.Bsm2.V02a.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)
      (Bizook.Capstone.P05.bizookModel P idx mode) :=
  Bizook.Capstone.P05.target P idx mode

/-- the same, by `rfl` directly against the frozen `mkModel` and frozen `declaredLedger` -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Bizook.Capstone.P05.bizookModel P idx mode =
      G06R2.mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote)
        (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) := rfl

/-- generic CA parameter (the H00/V03 quantification) -/
example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    G06R2.P05.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape)
      (Bizook.Capstone.P05.bizookModelCA P idx ca ca2) := rfl

/-- model data: protocol = mkIOP, rounds, privacy error 0, queries, budgets -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    (Bizook.Capstone.P05.bizookModel P idx mode).protocol =
        mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote) ∧
      (Bizook.Capstone.P05.bizookModel P idx mode).protocol.rounds = roundsOf p q P.shape ∧
      (Bizook.Capstone.P05.bizookModel P idx mode).bounds.privacyError = (fun _ => 0) ∧
      (Bizook.Capstone.P05.bizookModel P idx mode).bounds.queries = queries p q P.shape ∧
      (Bizook.Capstone.P05.bizookModel P idx mode).bounds.knowledgeError =
        G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape ∧
      (Bizook.Capstone.P05.bizookModel P idx mode).budgets.knowledge = (fun _ => P.knowledgeBudget) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- coins: P00's instance, nonempty -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    (Bizook.Capstone.P05.bizookModel P idx mode).coinsFinite =
      Bizook.Capstone.P00.coinsFinite F p q P.shape := rfl
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Nonempty (Bizook.Capstone.P05.bizookModel P idx mode).Coins :=
  Bizook.Capstone.P05.coinsNonempty P idx _ _

/-- the H00 slot arguments at the named slots are statements about the named object -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.H00.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote)
        (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
        (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon ca ca2 ↔
      (CodeHyps P.code P.shape ca ca2 →
        C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
        V03.budgetHyp ca ca2 P →
          Bizook.Capstone.Generic.Targets.capstoneFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2) ∧
          G06R2.S06.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote)
            (Bizook.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape)
            (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
            ca ca2 ∧
          privacyWithFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2)
            (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
            (Bizook.Capstone.M03.sim P.code idx.denote (Bizook.Capstone.P01.verifier P.code idx.denote))) :=
  Bizook.Capstone.P05.h00_iff P idx decCol ca ca2

/-- V01 (proved query bound) at the named model -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.queriesFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  Bizook.Capstone.P05.queriesFor P idx _ _
end
