import Bizook.Capstone.Work.S05

/-! S05 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 6 on disk). The frozen
`S05.Target` is closed at `C := R00.chain cs b verifier` (by name and unfolded by hand), in the
repaired form with an `R00.Last` premise, and refuted for an arbitrary `C` (`C ≡ false`). -/

open Bizook.Bsm2
open IOPContract
open Bizook.Capstone.S05

#check @G06R2.S05.Target
#check @G06R2.R00.Last
#check @G06R2.TerminalLaw
#check @G06R2.chainBad

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

-- S05.Target at C := R00.chain, by name: frozen binders only, every prover/verifier slot
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) :
    G06R2.S05.Target cs b decCol prover verifier (Bizook.Capstone.R00.chain cs b verifier) :=
  target cs b decCol prover verifier

-- the same, unfolded by hand (verbatim body of the frozen def)
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) :
    G06R2.TerminalLaw (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
      (G06R2.chainBad (Bizook.Capstone.R00.chain cs b verifier)) (roundsOf_pos p q sh) :=
  target cs b decCol prover verifier

-- the I05 overlap: `I05.terminalLaw_chain` has exactly this type
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) :
    G06R2.S05.Target cs b decCol prover verifier (Bizook.Capstone.R00.chain cs b verifier) :=
  Bizook.Capstone.I05.terminalLaw_chain cs b decCol prover verifier

-- at the P01 verifier slot
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh) :
    G06R2.S05.Target cs b decCol prover (Bizook.Capstone.P01.verifier b cs)
      (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs)) :=
  target_P01 cs b decCol prover

end Frozen

section Repaired
variable {F : Type} [Field F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

-- repaired frozen form: S05.Target with the R00.Last premise (no Fintype needed), every C
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) (C : G06R2.ClaimFamily F p q sh) :
    G06R2.R00.Last prover verifier C → G06R2.S05.Target cs b decCol prover verifier C :=
  target_of_last cs b decCol prover verifier C

end Repaired

-- counterexample control: the frozen target for an ARBITRARY C is false
example : ¬ ∀ (sh : Shape) (b : CodeFam (ZMod 2))
    (decCol : G06R2.ColDecoder (ZMod 2) sh.level0.n sh.level0.K)
    (prover : G06R2.ProverFn (ZMod 2) 1 1 sh) (verifier : G06R2.QueryFn (ZMod 2) 1 1 sh)
    (C : G06R2.ClaimFamily (ZMod 2) 1 1 sh), G06R2.S05.Target unsatCS b decCol prover verifier C :=
  fun h => not_target_const_false (sh := ⟨[], default⟩) (fun _ _ _ _ => 0) (fun _ => none)
    (fun _ _ _ _ _ _ => 0) (h _ _ _ _ _ _)
