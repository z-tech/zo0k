import Bizook.Capstone.Work.I05
import Bizook.Capstone.TargetsProfiles

/-! I05 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 6 on disk, sha256
2c5ab69d…b356; the I05 section, `nativeState`, `TerminalLaw`, `chainBad`, `firstValid`,
`badBefore`, `mkIOP`, `DB`, `EB` are byte-identical since rev 3). Each frozen target is closed by
the delivered theorem, by name and unfolded by hand. -/

open Bizook.Bsm2
open IOPContract
open Bizook.Capstone.I05

#check @G06R2.I05.Target
#check @G06R2.nativeState
#check @G06R2.TerminalLaw
#check @G06R2.chainBad

section Frozen
variable {F : Type} [Field F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

-- I05.Target by name: frozen binders only, EVERY claim family `C`, no further hypothesis
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) (C : G06R2.ClaimFamily F p q sh) :
    G06R2.I05.Target cs b decCol prover verifier C :=
  target cs b decCol prover verifier C

-- I05.Target unfolded by hand (verbatim body of the frozen def)
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) (C : G06R2.ClaimFamily F p q sh) :
    ∀ hterm : G06R2.TerminalLaw (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad C) (roundsOf_pos p q sh),
      ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (ρ : Seq (Rand F p q sh) 0),
        (G06R2.nativeState (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
          (G06R2.chainBad C) (roundsOf_pos p q sh) hterm).afterProver x 0 pf ρ = false :=
  target cs b decCol prover verifier C

-- the same law by the definitional route (`else false` branch)
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) (C : G06R2.ClaimFamily F p q sh) :
    G06R2.I05.Target cs b decCol prover verifier C :=
  fun hterm => afterProver_zero cs b decCol prover verifier C hterm

-- the Review structural fields `empty` / `proverMoves` of the ACTUAL state, for every malformed string
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) (C : G06R2.ClaimFamily F p q sh)
    (hterm : G06R2.TerminalLaw (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad C) (roundsOf_pos p q sh)) :
    (∀ x pf ρ, (G06R2.nativeState (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad C) (roundsOf_pos p q sh) hterm).afterVerifier x 0 pf ρ = false) ∧
    (∀ x i pf ρ, i < (G06R2.mkIOP prover verifier).rounds →
      (G06R2.nativeState (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad C) (roundsOf_pos p q sh) hterm).afterVerifier x i pf ρ = false →
      ∀ s, (G06R2.nativeState (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad C) (roundsOf_pos p q sh) hterm).afterProver x i (pf.snoc s) ρ = false) :=
  ⟨empty cs b decCol prover verifier C hterm, proverMoves cs b decCol prover verifier C hterm⟩

end Frozen

section ChainInstance
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

-- R00's claim family: the target, and its `hterm` premise is SATISFIABLE (non-vacuous)
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) :
    G06R2.I05.Target cs b decCol prover verifier (Bizook.Capstone.R00.chain cs b verifier) :=
  target_chain cs b decCol prover verifier

example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) :
    ∃ hterm : G06R2.TerminalLaw (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad (Bizook.Capstone.R00.chain cs b verifier)) (roundsOf_pos p q sh),
      G06R2.nativeState (G06R2.mkIOP prover verifier) cs.Sat (G06R2.DB b decCol)
        (G06R2.chainBad (Bizook.Capstone.R00.chain cs b verifier)) (roundsOf_pos p q sh) hterm =
      chainState cs b decCol prover verifier :=
  ⟨terminalLaw_chain cs b decCol prover verifier, rfl⟩

-- OBSERVATION (not an I05 deliverable): `terminalLaw_chain` has exactly the type of the frozen
-- `S05.Target` at the R00 slot `C := chain cs b verifier` (coordinator: S05 credit/reassignment)
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K) (prover : G06R2.ProverFn F p q sh)
    (verifier : G06R2.QueryFn F p q sh) :
    G06R2.S05.Target cs b decCol prover verifier (Bizook.Capstone.R00.chain cs b verifier) :=
  terminalLaw_chain cs b decCol prover verifier

-- the closed state plugs into the frozen S06 consumer shape (`knowledgeWithFor … Unit E_B S`)
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape)
    (κ : G06R2.Ledger F p) : Prop :=
  G06R2.knowledgeWithFor (G06R2.mkModel P idx prover verifier κ) Unit
    (G06R2.EB P.code decCol prover verifier) (chainState idx.denote P.code decCol prover verifier)

end ChainInstance

-- concrete GF(2^8) instance with the G06 sanity slots (TargetsRev2 §Sanity)
section Concrete
open G06R2.Sanity
example : G06R2.I05.Target idx0.denote paramsGeneric.code dec0 prover0 verifier0 C0 :=
  target _ _ _ _ _ _
example : G06R2.I05.Target idx0.denote paramsGeneric.code dec0 prover0 verifier0
    (Bizook.Capstone.R00.chain idx0.denote paramsGeneric.code verifier0) :=
  target_chain _ _ _ _ _
end Concrete

-- concrete GF(2^128) SM-R 2^20 bundle (TargetsProfiles), H04's classical DecidableEq
section Concrete128
open Bizook.Capstone
noncomputable local instance : DecidableEq Field128 := Classical.decEq _
example (cs : Bizook.Capstone.Generic.ConstraintSystem Field128 64 (2 ^ 20 - 64))
    (prover : G06R2.ProverFn Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape)
    (verifier : G06R2.QueryFn Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape) :
    G06R2.I05.Target cs G06R2.Profiles.rsParams20.toParams.code
      (Bizook.Capstone.C07.decColRS G06R2.Profiles.rsParams20) prover verifier
      (Bizook.Capstone.R00.chain cs G06R2.Profiles.rsParams20.toParams.code verifier) :=
  target_chain _ _ _ _ _
end Concrete128
