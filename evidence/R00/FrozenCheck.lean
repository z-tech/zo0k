import Bizook.Capstone.Work.R00

/-! R00 frozen check: each `example` restates a FROZEN `TargetsRev2` type (or a frozen premise
shape of a consumer) and closes it by the delivered R00 theorem. -/

open IOPContract Bizook.Bsm2 G06R2
open Bizook.Capstone.R00

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-- the slot: `chain cs b verifier` has exactly the frozen slot type `ClaimFamily` -/
noncomputable example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) : ClaimFamily F p q sh := chain cs b verifier

/-- **the frozen target** `G06R2.R00.Last`, for EVERY prover and verifier slot -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    G06R2.R00.Last prover verifier (chain cs b verifier) :=
  chain_last cs b prover verifier

/-- the same fact in the exact premise shape of the frozen `I07.Target`
(`∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ`) for `π = mkIOP prover verifier` -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    ∀ x pf ρ, chain cs b verifier (mkIOP prover verifier).rounds x pf ρ =
      (mkIOP prover verifier).decision x pf ρ :=
  chain_last cs b prover verifier

end Generic

section Concrete
open G06R2.Sanity

/-- concrete instance (GF(2^8), shape `shapeN12`, the G06 sanity slots) -/
example : G06R2.R00.Last prover0 verifier0 (chain idx0.denote paramsGeneric.code verifier0) :=
  chain_last _ _ _ _

/-- the delivered `C` plugs into every frozen consumer type (S05, S06, I05, I06, P02, P03, H00) -/
example : Prop := S05.Target idx0.denote paramsGeneric.code dec0 prover0 verifier0
  (chain idx0.denote paramsGeneric.code verifier0)
example : Prop := S06.Target paramsGeneric idx0 dec0 prover0 verifier0 κ0
  (chain idx0.denote paramsGeneric.code verifier0) (caOf .factor1) 16
example : Prop := I05.Target idx0.denote paramsGeneric.code dec0 prover0 verifier0
  (chain idx0.denote paramsGeneric.code verifier0)
example : Prop := I06.Target idx0.denote paramsGeneric.code dec0
  (chain idx0.denote paramsGeneric.code verifier0) κ0 (caOf .factor1) 16
example : Prop := P02.Target idx0.denote paramsGeneric.code prover0 verifier0
  (chain idx0.denote paramsGeneric.code verifier0)
example : Prop := P03.Target idx0.denote paramsGeneric.code prover0 verifier0
  (chain idx0.denote paramsGeneric.code verifier0)
example : Prop := H00.Target paramsGeneric idx0 dec0 prover0 verifier0
  (chain idx0.denote paramsGeneric.code verifier0) (fun _ _ _ => fun _ _ => 0) (fun _ y => y)
  (caOf .factor1) 16

end Concrete

#check @chain_last
#check @chain
