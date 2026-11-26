import Bizook.Capstone.Work.V02a
import Bizook.Capstone.TargetsProfiles

/-! V02a FrozenCheck: the declaration has exactly the type/value that P05/V02/V03 in the frozen
`TargetsRev2.lean` expect, and evaluates at SM-R 2^20 to the SPEC v3.3 §13 numbers. -/

open Bizook.Bsm2 G06R2 G06R2.Profiles

section Types
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- same types as the frozen slot / CA-count abbreviations -/
example : V02a.Ledger F p = G06R2.Ledger F p := rfl
example : V02a.CACounts = G06R2.CACounts := rfl

/-- (P05) the declaration is accepted by the frozen `mkModel` as its ledger argument -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) :
    Bizook.Capstone.Generic.Candidate F idx.denote :=
  mkModel P idx prover verifier (V02a.declaredLedger ca ca2 q P.shape)

/-- (V02.decl) `V02.decl` holds for the V02a declaration, by `rfl` -/
example (P : Params F p q) (ca : CACounts) (ca2 : ℕ) :
    V02.decl P ca ca2 (V02a.declaredLedger ca ca2 q P.shape) := rfl

/-- literally the frozen `declaredLedger` / `kappaProfile` / `kappaCaseSplit` -/
example (ca : CACounts) (ca2 q : ℕ) (sh : Shape) :
    (V02a.declaredLedger (F := F) (p := p) ca ca2 q sh) = G06R2.declaredLedger ca ca2 q sh := rfl
example : @V02a.kappaProfile = @G06R2.kappaProfile := rfl
example : @V02a.kappaCaseSplit = @G06R2.kappaCaseSplit := rfl
example : @V02a.agreeA = @G06R2.agreeA := rfl

/-- G-4 parameter values equal the frozen `caOf` modes -/
example : V02a.caFactor1 = caOf .factor1 := rfl
example : V02a.caColumnUnion = caOf .columnUnion := rfl

/-- the built model's bounds ARE the declared bounds (knowledge = κ, privacy = 0, queries) -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) :
    (mkModel P idx prover verifier (V02a.declaredLedger ca ca2 q P.shape)).bounds =
      V02a.declaredBounds ca ca2 q P.shape := rfl
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (κ : V02a.Ledger F p) (x : Fin p → F) :
    (mkModel P idx prover verifier κ).bounds.privacyError x = 0 := rfl

/-- V03 targets elaborate on the declaration (V03.Target uses frozen `declaredLedger`) -/
example (P : Params F p q) (idx : SparseIndex F p q) (prover : ProverFn F p q P.shape)
    (verifier : QueryFn F p q P.shape) (ca : CACounts) (ca2 : ℕ) : Prop :=
  S06.Target P idx (fun _ => none) prover verifier (V02a.declaredLedger ca ca2 q P.shape)
    (fun _ _ _ _ => true) ca ca2
end Types

/-! ## Evaluation at SM-R 2^20 (GF(2^128), p = 64, ell = 20), exact rationals -/

abbrev cardF : ℕ := 2 ^ 128
/-- sum of the declared per-round rows over rounds 1..40 (the schedule length at 2^20) -/
def sumRows (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (schedule ℓ sh).length, V02a.kappaProfile ca ca2 sh ℓ cardF (roundKind ℓ sh (r + 1))

/-- per-round rows at SM-R 2^20, factor 1 (ca2 = n2 = 1024 for factor 1) -/
example : (schedule 20 smr20).length = 40 := smr20_rounds
example : V02a.kappaProfile (V02a.caFactor1) 1024 smr20 20 cardF (roundKind 20 smr20 1) = 20 / cardF := by
  decide +kernel
example : V02a.kappaProfile V02a.caFactor1 1024 smr20 20 cardF (roundKind 20 smr20 3) = 3 / cardF := by
  decide +kernel
-- fold (0,1): (n_0 + 2)/|F| = 262146/2^128
example : V02a.kappaProfile V02a.caFactor1 1024 smr20 20 cardF (.fold 0 1) = 262146 / cardF := by
  norm_num [V02a.kappaProfile, V02a.caFactor1, smr20, lv, Shape.levelAt]
-- blinders: (n_2 + n2 + 1)/|F| = (2048 + 1024 + 1)/2^128
example : V02a.kappaProfile V02a.caFactor1 1024 smr20 20 cardF (.blinders 0) = 3073 / cardF := by
  norm_num [V02a.kappaProfile, V02a.caFactor1, smr20, lv, Shape.last]

/-- the sum of the declared rows equals the frozen V03 closed form (exact ℚ, kernel `decide`) -/
example : sumRows V02a.caFactor1 1024 smr20 20 = V03.closedForm (caOf .factor1) 1024 smr20 20 cardF := by
  decide +kernel

/-- SPEC §13: Σκ at 2^20 factor 1 is 2^-100.645 <= 2^-100 (and > 2^-101) -/
example : sumRows V02a.caFactor1 1024 smr20 20 ≤ 1 / 2 ^ 100 := by
  have : sumRows V02a.caFactor1 1024 smr20 20 = V03.closedForm (caOf .factor1) 1024 smr20 20 cardF := by
    decide +kernel
  rw [this]; decide +kernel
example : 1 / 2 ^ 101 < sumRows V02a.caFactor1 1024 smr20 20 := by
  decide +kernel

#eval (log2Q (sumRows V02a.caFactor1 1024 smr20 20))   -- expect ≈ -100.645
#eval (log2Q (sumRows V02a.caColumnUnion 1024 smr20 20)) -- fallback ledger: -100.618
#eval decide (sumRows V02a.caFactor1 1024 smr20 20 = cf1 smr20 20)
