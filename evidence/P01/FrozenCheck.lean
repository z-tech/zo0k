import Bizook.Capstone.Work.P01
import Bizook.Capstone.Work.P00

/-! P01 frozen check: each `example` restates a FROZEN `TargetsRev2` (rev 4) / `InterfacesRev2`
type, or a frozen consumer's slot shape, and closes it by the delivered P01 definition/theorem. -/

open IOPContract Bizook.Bsm2 G06R2
open Bizook.Capstone.P01

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ} {sh : Shape}

/-- SLOT `verifier`: exactly the frozen `QueryFn` (no witness in the type) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) : QueryFn F p q sh :=
  verifier b cs

/-- SLOT `readList`: exactly the frozen `ReadList` (a function of `ρ` only), = M02's -/
example : ReadList F p q sh := readList
example : (readList : ReadList F p q sh) = Bizook.Capstone.M02.readList := rfl

/-- SLOT `decisionCore`: exactly the type in `P01.hypRP` / `P04.Target` -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool :=
  decisionCore b cs

/-- the frozen definitions unfold as stated -/
example (v : QueryFn F p q sh) (r : ReadList F p q sh) :
    G06R2.P01.reads v r = ∀ x ρ, ReadsWithin (r ρ) (v x ρ) := rfl
example (v : QueryFn F p q sh) (d : (Fin p → F) → Proofs F p q sh → Chals F p q sh → Bool) :
    G06R2.P01.hypRP v d = ∀ x pf ρ, ((v x ρ).run pf).1 = d x pf ρ := rfl

/-- **frozen `G06R2.P01.reads`** -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.P01.reads (verifier (sh := sh) b cs) Bizook.Capstone.M02.readList := reads_holds b cs

/-- **frozen `G06R2.P01.hypRP`** -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.P01.hypRP (verifier (sh := sh) b cs) (decisionCore b cs) := hypRP_holds b cs

/-- **the frozen target `G06R2.P01.Target`** (no hypothesis; every field/shape/code/system) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    G06R2.P01.Target (verifier (sh := sh) b cs) Bizook.Capstone.M02.readList (decisionCore b cs) :=
  target b cs

/-- the read set on every path is exactly the read list (non-adaptive; rejection paths included) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (ρ : Chals F p q sh) (pf : Proofs F p q sh) (j : Fin (roundsOf p q sh)) :
    (Finset.univ.filter fun pos => (((verifier b cs x ρ).run pf).2 j pos).isSome) =
      Bizook.Capstone.M02.readList ρ j :=
  readSet_verifier b cs x ρ pf j

/-- **frozen `G06R2.V01.perRound`** for the delivered read list -/
example : G06R2.V01.perRound (F := F) (p := p) (q := q) (sh := sh) Bizook.Capstone.M02.readList :=
  perRound_holds

/-- **frozen `G06R2.V01.Target`** (contract `QueryComplexity` with `Interfaces.queries`) for the
delivered verifier, any prover, any ledger -/
example [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (κ : Ledger F p) : G06R2.V01.Target P idx prover (verifier P.code idx.denote) κ :=
  queriesFor_verifier P idx prover κ

/-- **frozen `G06R2.R00.Last`** with R00's chain and the delivered verifier, and the chain's last
claim IS the decision core -/
example [CharP F 2] (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (prover : ProverFn F p q sh) : G06R2.R00.Last prover (verifier b cs)
      (Bizook.Capstone.R00.chain cs b (verifier b cs)) :=
  Bizook.Capstone.R00.chain_last cs b prover (verifier b cs)
example [CharP F 2] (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (prover : ProverFn F p q sh) (x : Fin p → F) (pf : Proofs F p q sh) (ρ : Chals F p q sh) :
    Bizook.Capstone.R00.chain cs b (verifier b cs) (roundsOf p q sh) x pf ρ = decisionCore b cs x pf ρ :=
  chain_last_eq_decisionCore b cs prover x pf ρ

/-- the decision conjunct of the frozen `P04.Target` holds for every prover and EVERY proof
sequence (P04 still owes the view conjunct) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (prover : ProverFn F p q sh) (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh)
    (ρ : Chals F p q sh) :
    (mkIOP prover (verifier b cs)).decision x ((mkIOP prover (verifier b cs)).honest x w c ρ) ρ =
      decisionCore b cs x ((mkIOP prover (verifier b cs)).honest x w c ρ) ρ :=
  decision_eq_decisionCore b cs prover x _ ρ

/-- the M02 view-projection premise (`P01.reads` for M02's read list) is discharged -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (prover : ProverFn F p q sh)
    (x : Fin p → F) (w : Fin q → F) (c : Coins F p q sh) (ρ : Chals F p q sh) :
    (mkIOP prover (verifier b cs)).view x w c ρ =
      Bizook.Capstone.M02.projectView (verifier b cs) x ρ
        (Bizook.Capstone.M02.answersOfHistory
          (Bizook.Capstone.M02.history ρ ((mkIOP prover (verifier b cs)).honest x w c ρ))) :=
  Bizook.Capstone.M02.view_eq_projectView prover (verifier b cs) (reads_holds b cs) x w c ρ

/-- non-vacuity: some proof sequence accepted, some rejected, for every `x`, `ρ` -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (x : Fin p → F)
    (ρ : Chals F p q sh) : ∃ pf pf' : Proofs F p q sh,
      ((verifier b cs x ρ).run pf).1 = true ∧ ((verifier b cs x ρ).run pf').1 = false :=
  verifier_nonconst b cs x ρ

/-- the delivered slots plug into the frozen assembly and into every frozen consumer type at the
H00 instantiation `(P.code, idx.denote)` with P00's prover, R00's chain and M02's `Ψ`/`canon` -/
example [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    Bizook.Capstone.Generic.Candidate F idx.denote :=
  mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote) (verifier P.code idx.denote) κ
example [CharP F 2] (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) : Prop :=
  H00.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote) (verifier P.code idx.denote)
    (Bizook.Capstone.R00.chain idx.denote P.code (verifier P.code idx.denote))
    (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon ca ca2
example [CharP F 2] (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) : Prop :=
  P04.Target cs (Bizook.Capstone.P00.prover (sh := sh) b cs) (verifier b cs) (decisionCore b cs)
    (Bizook.Capstone.M02.obsOf (Bizook.Capstone.P00.prover b cs)) (Bizook.Capstone.M02.psi b cs)

end Generic

section Concrete
open G06R2.Sanity

/-- concrete instance: GF(2^8), the generic (non-RS, length-12) shape `shapeN12`, the G06 sanity
statement and code -/
example : G06R2.P01.Target (verifier (sh := shapeN12) paramsGeneric.code idx0.denote)
    Bizook.Capstone.M02.readList (decisionCore paramsGeneric.code idx0.denote) := target _ _

example : G06R2.V01.Target paramsGeneric idx0 (Bizook.Capstone.P00.prover paramsGeneric.code idx0.denote)
    (verifier paramsGeneric.code idx0.denote) κ0 :=
  queriesFor_verifier _ _ _ _

end Concrete
