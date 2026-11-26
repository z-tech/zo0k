import Bizook.Capstone.Work.M02

/-! M02 frozen-type check: every delivered slot definition and law against the EXACT frozen
slot types / targets of `G06R2.M02` (Bizook/Capstone/TargetsRev2.lean), and every frozen
downstream target that consumes the M02 slots, instantiated with them. -/

open IOPContract Bizook.Bsm2 G06R2 Bizook.Capstone.M02

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-! ### slots (exact frozen types) -/
example (prover : ProverFn F p q sh) : G06R2.M02.ObsFn F p q sh := obsOf prover
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M02.PsiFn F p q sh := psi b cs
example : G06R2.M02.CanonFn F p q sh := canon
example : Chals F p q sh → (s : Fin sh.levels.length) →
    QueryTuple (sh.levels.get s).t (sh.levels.get s).n := qOf
example : Chals F p q sh → QueryTuple sh.aux.t2 sh.aux.n2 := s2Of
example : ReadList F p q sh := readList

/-! ### frozen M02 laws -/
example : G06R2.M02.qSpec (F := F) (p := p) (q := q) sh qOf s2Of := qSpec_holds p q sh
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (prover : ProverFn F p q sh) (R : ReadList F p q sh) :
    G06R2.M02.canonSpec R (obsOf prover) (psi b cs) canon :=
  canonSpec_holds b cs prover R

/-! ### downstream frozen targets accept the M02 slots -/
example (verifier : QueryFn F p q sh) (b : CodeFam F)
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.M03.Target (G06R2.M03.simOf verifier (psi b cs) canon) verifier (psi b cs) canon := rfl
example (prover : ProverFn F p q sh) : Prop := G06R2.M04.Target (obsOf prover)
example (b : CodeFam F) (prover : ProverFn F p q sh) : Prop :=
  G06R2.M05.Target b (obsOf prover) canon qOf s2Of
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) : Prop :=
  G06R2.M07.Target cs b prover verifier (psi b cs) canon
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool) : Prop :=
  G06R2.P04.Target cs prover verifier decisionCore (obsOf prover) (psi b cs)
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) : Prop :=
  G06R2.M08.Target P idx prover verifier κ (psi P.code idx.denote) canon
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (C : ClaimFamily F p q P.shape) (ca : CACounts) (ca2 : ℕ) :
    Prop :=
  G06R2.H00.Target P idx decCol prover verifier C (psi P.code idx.denote) canon ca ca2
example (verifier : QueryFn F p q sh)
    (decisionCore : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool) : Prop :=
  G06R2.P01.Target verifier readList decisionCore
end

/-! ### concrete sanity instance (G06 `shapeS2`, GF(2^8), `p = q = 1`) -/
example : G06R2.M02.qSpec (F := GF8) (p := 1) (q := 1) shapeS2 qOf s2Of := qSpec_holds 1 1 shapeS2
example : (ledger 1 1 shapeS2).length = 10 := by rw [ledger_length, rounds_shapeS2]
example : readBound (ell 1 1) shapeS2 = simDim (ell 1 1) shapeS2 + derivedCells shapeS2 :=
  readBound_eq _ _
