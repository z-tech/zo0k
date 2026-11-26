import Bizook.Capstone.Work.M03

/-! M03 frozen-type check: the delivered simulator against the EXACT frozen slot type of
`G06R2.M03.Target` / `G06R2.M03.simOf` (Bizook/Capstone/TargetsRev2.lean, rev 3), the frozen
target itself, and every frozen downstream consumer of `M03.simOf` instantiated with it. -/

open IOPContract Bizook.Bsm2 G06R2 Bizook.Capstone.M03

#check @G06R2.M03.Target
#check @G06R2.M03.simOf

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}

/-! ### the simulator has the frozen slot type (statement only; coins `Chals × SimCoins`) -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) :
    (Fin p → F) → Chals F p q sh × SimCoins F (ell p q) sh →
      View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) :=
  sim b cs verifier

/-! ### the frozen M03 target (rev 3, explicit `[CharP F 2]`) at the M02 slots -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) :
    G06R2.M03.Target (sim b cs verifier) verifier (Bizook.Capstone.M02.psi b cs)
      Bizook.Capstone.M02.canon :=
  target b cs verifier

/-! ### finite, nonempty coins (the instances `ZeroKnowledge`'s ∃ needs) -/
example : Fintype (Chals F p q sh × SimCoins F (ell p q) sh) := inferInstance
example : Nonempty (Chals F p q sh × SimCoins F (ell p q) sh) := inferInstance

/-! ### the SPEC §7.4 algorithm is the simulator -/
example (b : CodeFam F) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
    (verifier : QueryFn F p q sh) : sim b cs verifier = simSteps b cs verifier := rfl

/-! ### downstream frozen consumers accept `sim` (M07, M08, H00 use `simOf verifier psi canon`) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q sh) (verifier : QueryFn F p q sh) :
    G06R2.M07.Target cs b prover verifier (Bizook.Capstone.M02.psi b cs) Bizook.Capstone.M02.canon =
      (Adm p q sh → PADHyps b sh → ∀ x w, cs.Sat x w →
        ∀ test : View (Fin p → F) (fun _ => F) (len p q sh) (Rand F p q sh) (roundsOf p q sh) → Bool,
          prob (fun cρ : Coins F p q sh × Chals F p q sh =>
              test ((mkIOP prover verifier).view x w cρ.1 cρ.2)) =
            prob (fun ρy : Chals F p q sh × SimCoins F (ell p q) sh => test (sim b cs verifier x ρy))) :=
  rfl
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) : Prop :=
  privacyWithFor (mkModel P idx prover verifier κ) (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
    (sim P.code idx.denote verifier)
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : Ledger F p) :
    G06R2.M08.Target P idx prover verifier κ (Bizook.Capstone.M02.psi P.code idx.denote)
        Bizook.Capstone.M02.canon =
      (PADHyps P.code P.shape →
        privacyWithFor (mkModel P idx prover verifier κ)
          (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (sim P.code idx.denote verifier) ∧
        Bizook.Capstone.Generic.Targets.privacyFor (mkModel P idx prover verifier κ)) :=
  rfl
end

/-! ### concrete finite instance (G06 `shapeS2`, GF(2^8), `p = q = 1`) -/
noncomputable example : Fintype (SimRand GF8 1 1 shapeS2) := inferInstance
noncomputable example : Nonempty (SimRand GF8 1 1 shapeS2) := inferInstance
example (b : CodeFam GF8) (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1)
    (verifier : QueryFn GF8 1 1 shapeS2) :
    G06R2.M03.Target (sim b cs verifier) verifier (Bizook.Capstone.M02.psi b cs)
      Bizook.Capstone.M02.canon :=
  target b cs verifier
