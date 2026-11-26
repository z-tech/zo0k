import Bizook.Capstone.Work.M08
import Bizook.Capstone.TargetsProfiles

/-! M08 frozen-type check against `Bizook/Capstone/TargetsRev2.lean` (rev 7, sha256 `f892871d…`):
the delivered theorem against the EXACT frozen `G06R2.M08.Target` at the integrated slots
`prover := P00.prover P.code idx.denote`, `verifier := P01.verifier P.code idx.denote`,
`Psi := M02.psi P.code idx.denote`, `canon := M02.canon` (every ledger `κ`); its literal unfolding
(`rfl`) down to the contract's `IOP.ZeroKnowledge` existential with error `0`; the named model of
P05 via `m08_iff`; error `0` IS exact law equality of the whole `View`; finite nonempty simulator
coins; RS bundles premise-free; the concrete GF(2^128) SM-R 2^20 profile `rsParams20`, with a
non-vacuity instance (a satisfiable statement). -/

open IOPContract Bizook.Bsm2 G06R2

#check @G06R2.M08.Target
#check @Bizook.Capstone.M08.target
#check @Bizook.Capstone.M08.named
#check @Bizook.Capstone.M08.rs_named

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ### 1. THE frozen target at the integrated slots (every ledger `κ`; no extra premise) -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.M08.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) κ (Bizook.Capstone.M02.psi P.code idx.denote)
      Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M08.target P idx κ

/-! ### 2. The frozen target is literally (`rfl`): `PADHyps → privacyWithFor … simOf ∧ privacyFor` -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.M08.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote) κ (Bizook.Capstone.M02.psi P.code idx.denote)
        Bizook.Capstone.M02.canon =
      (PADHyps P.code P.shape →
        privacyWithFor (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
            (Bizook.Capstone.P01.verifier P.code idx.denote) κ)
          (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
          (M03.simOf (Bizook.Capstone.P01.verifier P.code idx.denote)
            (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon) ∧
        Bizook.Capstone.Generic.Targets.privacyFor
          (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
            (Bizook.Capstone.P01.verifier P.code idx.denote) κ)) :=
  rfl

/-! ### 3. Unfolding the frozen definitions. The first conjunct, `privacyWithFor` at the model's
error (`privacyBudget = 0`), IS: for every `(x, w) ∈ R` and every test of the WHOLE `View`,
`|Pr_real − Pr_sim| ≤ 0`, real over `Coins × Chals`, simulator `simOf` over `Chals × SimCoins`. -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p)
    (hPAD : PADHyps P.code P.shape) :
    ∀ x w, idx.denote.Sat x w →
      ∀ test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
          (roundsOf p q P.shape) → Bool,
        |prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
            test ((mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
              (Bizook.Capstone.P01.verifier P.code idx.denote)).view x w cρ.1 cρ.2)) -
          prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
            test (M03.simOf (Bizook.Capstone.P01.verifier P.code idx.denote)
              (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon x ρy))| ≤ 0 :=
  (Bizook.Capstone.M08.target P idx κ hPAD).1

/-- the second conjunct, the contract target `privacyFor` (= `Model.HonestVerifierZK` =
`IOP.ZeroKnowledge`), unfolds to: there EXIST a finite NONEMPTY coin type `C` and a simulator `S`
with `|Pr_real − Pr_S| ≤ 0` for every `(x, w) ∈ R` and every test of the whole `View` -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p)
    (hPAD : PADHyps P.code P.shape) :
    ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
      (S : (Fin p → F) → C →
        View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape) (roundsOf p q P.shape)),
      ∀ x w, idx.denote.Sat x w →
        ∀ test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
            (roundsOf p q P.shape) → Bool,
          |prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
              test ((mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
                (Bizook.Capstone.P01.verifier P.code idx.denote)).view x w cρ.1 cρ.2)) -
            prob (fun c : C => test (S x c))| ≤ 0 :=
  (Bizook.Capstone.M08.target P idx κ hPAD).2

/-- `privacyFor` is the contract's `IOP.ZeroKnowledge` at the model's own instances and error -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    Bizook.Capstone.Generic.Targets.privacyFor
        (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote) κ) ↔
      (mkIOP (sh := P.shape) (Bizook.Capstone.P00.prover P.code idx.denote)
        (Bizook.Capstone.P01.verifier P.code idx.denote)).ZeroKnowledge idx.denote.Sat
          (fun _ => privacyBudget) :=
  Iff.rfl

/-! ### 4. Error `0` is EXACT equality of the joint law of the whole `View` (no slack) -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p)
    (hPAD : PADHyps P.code P.shape) (x : Fin p → F) (w : Fin q → F) (hsat : idx.denote.Sat x w)
    (test : View (Fin p → F) (fun _ => F) (len p q P.shape) (Rand F p q P.shape)
      (roundsOf p q P.shape) → Bool) :
    prob (fun cρ : Coins F p q P.shape × Chals F p q P.shape =>
        test ((mkIOP (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote)).view x w cρ.1 cρ.2)) =
      prob (fun ρy : Chals F p q P.shape × SimCoins F (ell p q) P.shape =>
        test (M03.simOf (Bizook.Capstone.P01.verifier P.code idx.denote)
          (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon x ρy)) :=
  (Bizook.Capstone.M08.privacyWithFor_iff P idx _ _ κ _ _).1
    (Bizook.Capstone.M08.target P idx κ hPAD).1 x w hsat test

/-! ### 5. Model's privacy error is `0`; simulator coins finite, nonempty, `|Chals|·|F|^simDim` -/
example (P : Params F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) κ).bounds.privacyError = fun _ => 0 := rfl
example (P : Params F p q) :
    Nonempty (Chals F p q P.shape × SimCoins F (ell p q) P.shape) ∧
      0 < Fintype.card (Chals F p q P.shape × SimCoins F (ell p q) P.shape) ∧
      Fintype.card (Chals F p q P.shape × SimCoins F (ell p q) P.shape) =
        Fintype.card (Chals F p q P.shape) * Fintype.card F ^ Bizook.Capstone.M02.simDim (ell p q) P.shape :=
  ⟨inferInstance, Bizook.Capstone.M03.card_simRand_pos, Bizook.Capstone.M03.card_simRand⟩

/-! ### 6. THE named model of P05 with THE named simulator `M03.sim` -/
example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    G06R2.M08.Target P idx (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedger P mode)
      (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon :=
  Bizook.Capstone.M08.target_named P idx mode

example (P : Params F p q) (idx : SparseIndex F p q) (mode : G4Mode)
    (hPAD : PADHyps P.code P.shape) :
    privacyWithFor (Bizook.Capstone.P05.bizookModel P idx mode)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape)
        (Bizook.Capstone.M03.sim P.code idx.denote (Bizook.Capstone.P01.verifier P.code idx.denote)) ∧
      Bizook.Capstone.Generic.Targets.privacyFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  (Bizook.Capstone.P05.m08_iff P idx mode).1 (Bizook.Capstone.M08.target_named P idx mode) hPAD

/-- H00's CA form of the named model -/
example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ)
    (hPAD : PADHyps P.code P.shape) :
    privacyWithFor (Bizook.Capstone.P05.bizookModelCA P idx ca ca2)
        (Chals F p q P.shape × SimCoins F (ell p q) P.shape) (Bizook.Capstone.P05.bizookSim P idx) :=
  (Bizook.Capstone.M08.namedCA P idx ca ca2 hPAD).1

/-! ### 7. RS bundles: `PADHyps` discharged by C08 (`Adm` by `P.adm`), no premise left -/
example (P : RSParams F p q) (idx : SparseIndex F p q) (κ : Ledger F p) :
    G06R2.M08.Target P.toParams idx (Bizook.Capstone.P00.prover P.toParams.code idx.denote)
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote) κ
        (Bizook.Capstone.M02.psi P.toParams.code idx.denote) Bizook.Capstone.M02.canon ∧
      PADHyps P.toParams.code P.toParams.shape :=
  ⟨Bizook.Capstone.M08.target P.toParams idx κ, Bizook.Capstone.C08.rsParams_padHyps P⟩

example (P : RSParams F p q) (idx : SparseIndex F p q) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.privacyFor (Bizook.Capstone.P05.bizookModel P.toParams idx mode) :=
  (Bizook.Capstone.M08.rs_named P idx mode).2
end

/-! ### 8. Concrete GF(2^128) SM-R 2^20 RS profile `rsParams20`: premise-free HVZK of the named
model; and a NON-VACUOUS instance (the empty index is satisfied by every `(x, w)`, so the exact
law equality is asserted for actual members of the language). -/
noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

example (idx : SparseIndex Bizook.Capstone.Field128 64 (2 ^ 20 - 64)) (mode : G4Mode) :
    privacyWithFor (Bizook.Capstone.P05.bizookModel G06R2.Profiles.rsParams20.toParams idx mode)
        (Chals Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.toParams.shape ×
          SimCoins Bizook.Capstone.Field128 (ell 64 (2 ^ 20 - 64))
            G06R2.Profiles.rsParams20.toParams.shape)
        (Bizook.Capstone.P05.bizookSim G06R2.Profiles.rsParams20.toParams idx) ∧
      Bizook.Capstone.Generic.Targets.privacyFor
        (Bizook.Capstone.P05.bizookModel G06R2.Profiles.rsParams20.toParams idx mode) :=
  Bizook.Capstone.M08.rs_named G06R2.Profiles.rsParams20 idx mode

/-- the empty sparse index (no constraints) -/
def idxEmpty : SparseIndex Bizook.Capstone.Field128 64 (2 ^ 20 - 64) := ⟨[], [], []⟩

theorem idxEmpty_sat (x : Fin 64 → Bizook.Capstone.Field128)
    (w : Fin (2 ^ 20 - 64) → Bizook.Capstone.Field128) : idxEmpty.denote.Sat x w := by
  intro i
  simp [idxEmpty, SparseIndex.denote, denoteMat, Matrix.mulVec, dotProduct]

/-- non-vacuity: at every statement and witness of the empty index (all in the relation), the
real `View` law of THE named GF(2^128) model equals the named simulator's law, for every test -/
example (mode : G4Mode) (x : Fin 64 → Bizook.Capstone.Field128)
    (w : Fin (2 ^ 20 - 64) → Bizook.Capstone.Field128)
    (test : View (Fin 64 → Bizook.Capstone.Field128) (fun _ => Bizook.Capstone.Field128)
      (len 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.toParams.shape)
      (Rand Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.toParams.shape)
      (roundsOf 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.toParams.shape) → Bool) :
    |prob (fun cρ : Coins Bizook.Capstone.Field128 64 (2 ^ 20 - 64)
          G06R2.Profiles.rsParams20.toParams.shape ×
        Chals Bizook.Capstone.Field128 64 (2 ^ 20 - 64) G06R2.Profiles.rsParams20.toParams.shape =>
        test ((Bizook.Capstone.P05.bizookModel G06R2.Profiles.rsParams20.toParams idxEmpty
          mode).protocol.view x w cρ.1 cρ.2)) -
      prob (fun ρy : Chals Bizook.Capstone.Field128 64 (2 ^ 20 - 64)
          G06R2.Profiles.rsParams20.toParams.shape ×
        SimCoins Bizook.Capstone.Field128 (ell 64 (2 ^ 20 - 64))
          G06R2.Profiles.rsParams20.toParams.shape =>
        test (Bizook.Capstone.P05.bizookSim G06R2.Profiles.rsParams20.toParams idxEmpty x ρy))| ≤ 0 :=
  (Bizook.Capstone.M08.rs_named G06R2.Profiles.rsParams20 idxEmpty mode).1 x w (idxEmpty_sat x w) test
