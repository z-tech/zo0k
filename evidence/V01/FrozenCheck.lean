import Bizook.Capstone.Work.V01

/-! V01 frozen check against `Bizook/Capstone/TargetsRev2.lean` rev 7: the frozen `G06R2.V01.perRound`
and `G06R2.V01.Target` (exact frozen statements) are inhabited by the delivered theorems. -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.V01.perRound
#check @G06R2.V01.Target

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- frozen child `V01.perRound` for the actual read list (P01's slot `M02.readList`) -/
example : G06R2.V01.perRound (F := F) (p := p) (q := q) (sh := sh) Bizook.Capstone.M02.readList :=
  Bizook.Capstone.V01.perRound

/-- frozen child, unfolded to its definition (no wrapper) -/
example : ∀ (ρ : Chals F p q sh) (j : Fin (roundsOf p q sh)),
    (Bizook.Capstone.M02.readList ρ j).card ≤ queriesOf sh (roundKind (ell p q) sh (j.val + 1)) :=
  Bizook.Capstone.V01.perRound

variable [CharP F 2]

/-- frozen `V01.Target` for the actual verifier, ANY prover slot, ANY ledger -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (κ : Ledger F p) :
    G06R2.V01.Target P idx prover (Bizook.Capstone.P01.verifier P.code idx.denote) κ :=
  Bizook.Capstone.V01.target P idx prover κ

/-- frozen `V01.Target` at the named model (P00 prover, P01 verifier, declared ledger) -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.V01.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) :=
  Bizook.Capstone.V01.target_named P idx mode

/-- frozen `V01.Target` unfolded to the generic `queriesFor` of the frozen `mkModel` -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.queriesFor
      (G06R2.mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote)
        (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)) :=
  Bizook.Capstone.V01.target_named P idx mode

/-- ... which IS the contract's `QueryComplexity` with exactly the frozen `queries p q P.shape` -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    (G06R2.mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote)
        (G06R2.declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)).protocol.QueryComplexity
      (queries p q P.shape) :=
  Bizook.Capstone.V01.target_named P idx mode
end

#print axioms Bizook.Capstone.V01.perRound
#print axioms Bizook.Capstone.V01.target
#print axioms Bizook.Capstone.V01.target_named
