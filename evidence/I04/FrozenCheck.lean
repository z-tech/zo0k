import Bizook.Capstone.Work.I04
import Bizook.Capstone.TargetsProfiles

/-! I04 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 5 on disk; the I04
section and `EB`/`DB`/`extractCore`/`firstWordOf`/`decSpec`/`wpart`/`firstWord` are byte-identical
to rev 4). Each frozen target is closed by the delivered theorem, by name and unfolded by hand. -/

open Bizook.Bsm2
open IOPContract
open Bizook.Capstone.I04

#check @G06R2.I04.Target
#check @G06R2.I04.agree
#check @G06R2.I04.access
#check @G06R2.EB
#check @G06R2.DB

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

-- I04.Target by name (frozen binders only; no further hypothesis)
example (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.Target P decCol prover verifier := target P decCol prover verifier

example (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.agree P decCol prover verifier := agree P decCol prover verifier

example (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.access P decCol prover verifier := access P decCol prover verifier

-- I04.agree unfolded by hand (verbatim body of the frozen def)
example (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
    (levelCode P.code P.shape.level0).U →
    ∀ x (pf : G06R2.Proofs F p q P.shape) (c : Unit),
      G06R2.EB P.code decCol prover verifier x pf c =
        (decSpec P.code P.shape.level0.n P.shape.level0.K P.shape.level0.m P.shape.level0.rad
          (firstWord p q P.shape pf)).elim 0 (wpart P.shape.level0 q) :=
  agree P decCol prover verifier

-- I04.access unfolded by hand
example (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    ∀ x x' (pf pf' : G06R2.Proofs F p q P.shape) (c c' : Unit),
      pf ⟨0, roundsOf_pos p q P.shape⟩ = pf' ⟨0, roundsOf_pos p q P.shape⟩ →
        G06R2.EB P.code decCol prover verifier x pf c =
          G06R2.EB P.code decCol prover verifier x' pf' c' :=
  access P decCol prover verifier

-- E_B has EXACTLY the Review extractor type for the named model (coins Unit)
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape)
    (κ : G06R2.Ledger F p) :
    (Fin p → F) →
      Seq (ProofString (fun _ => F) (G06R2.mkModel P idx prover verifier κ).len)
        (G06R2.mkModel P idx prover verifier κ).protocol.rounds → Unit → (Fin q → F) :=
  G06R2.EB P.code decCol prover verifier
example : Fintype Unit × PLift (Nonempty Unit) := ⟨inferInstance, ⟨inferInstance⟩⟩

-- E_B is `D_B ∘ (Π ↦ Π₁)`, for any statement fed to D_B
example (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape)
    (x x' : Fin p → F) (pf : G06R2.Proofs F p q P.shape) (c : Unit) :
    G06R2.EB P.code decCol prover verifier x pf c =
      G06R2.DB P.code decCol x' (pf ⟨0, roundsOf_pos p q P.shape⟩) :=
  eb_eq_db P.code decCol prover verifier x x' pf c

-- REVIEW D2 regression: the counterexample decoder `fun _ => none` violates the DC premise
example (b : CodeFam F) (n : ℕ+) (K e : ℕ) : ¬ G06R2.C07.DC b n K e (fun _ => none) := by
  intro h
  have := h 0 (enc b n K 0) (by simp [G06R2.colDist])
  cases this

end Frozen

section RSInstance
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

-- RS instance: both premises discharged (C07 decoder slot `decColRS`, C02 level-0 U)
example (P : RSParams F p q) (prover : G06R2.ProverFn F p q P.shape)
    (verifier : G06R2.QueryFn F p q P.shape) :
    ∀ x (pf : G06R2.Proofs F p q P.shape) (c : Unit),
      G06R2.EB (rsFam P.field.β) (Bizook.Capstone.C07.decColRS P) prover verifier x pf c =
        (decSpec (rsFam P.field.β) P.shape.level0.n P.shape.level0.K P.shape.level0.m
          P.shape.level0.rad (firstWord p q P.shape pf)).elim 0 (wpart P.shape.level0 q) :=
  agree_rs P prover verifier

example (P : RSParams F p q) (prover : G06R2.ProverFn F p q P.shape)
    (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.Target P.toParams (Bizook.Capstone.C07.decColRS P) prover verifier :=
  target_rs P prover verifier

-- the premises of I04.agree are jointly satisfiable (non-vacuity) at every RS bundle
example (P : RSParams F p q) :
    G06R2.C07.DC P.toParams.code P.toParams.shape.level0.n P.toParams.shape.level0.K
        P.toParams.shape.level0.rad (Bizook.Capstone.C07.decColRS P) ∧
      (levelCode P.toParams.code P.toParams.shape.level0).U :=
  ⟨Bizook.Capstone.C07.c07_target P, level0_u_rs P⟩

end RSInstance

-- concrete GF(2^128) SM-R 2^20 bundle (TargetsProfiles), H04's classical DecidableEq
section Concrete
open Bizook.Capstone
noncomputable local instance : DecidableEq Field128 := Classical.decEq _
example (prover : G06R2.ProverFn Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape)
    (verifier : G06R2.QueryFn Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.shape) :
    G06R2.I04.Target G06R2.Profiles.rsParams20.toParams
      (Bizook.Capstone.C07.decColRS G06R2.Profiles.rsParams20) prover verifier :=
  target_rs _ prover verifier
end Concrete
