import Bizook.Capstone.Work.S02
import Bizook.Capstone.Work.V02a
import Bizook.Capstone.TargetsProfiles

/-! S02 frozen-target check (TargetsRev2 rev 6, sha256 2c5ab69d…). Each `example` restates a
FROZEN type (or its verbatim unfolding) and closes it by the delivered S02 theorem.
Empty output = success. -/

open IOPContract Bizook.Bsm2 G06R2

section Generic
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **THE FROZEN TARGET** with the slot `κ` filled by its producer (V02a / `V02.decl`):
`declaredLedger ca ca2 q P.shape`, for every admissible `P`, `cs`, `b` and CA counts. -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (ca : CACounts) (ca2 : ℕ) : G06R2.S02.Target P cs b (declaredLedger ca ca2 q P.shape) :=
  Bizook.Capstone.S02.target P cs b ca ca2

/-- the frozen body, unfolded verbatim -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (ca : CACounts) (ca2 : ℕ) : ∀ x r, 1 ≤ r → r ≤ ell p q + 2 →
      LeafCert P cs b x (roundKind (ell p q) P.shape r) (declaredLedger ca ca2 q P.shape r x) :=
  Bizook.Capstone.S02.target P cs b ca ca2

/-- the frozen target for EVERY ledger satisfying the frozen declaration `V02.decl` -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (ca : CACounts) (ca2 : ℕ) (κ : Ledger F p) (h : V02.decl P ca ca2 κ) :
    G06R2.S02.Target P cs b κ :=
  Bizook.Capstone.S02.target_of_decl P cs b ca ca2 κ h

/-- the frozen target at V02a's (integrated) declared ledger -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (ca : CACounts) (ca2 : ℕ) :
    G06R2.S02.Target P cs b (Bizook.Bsm2.V02a.declaredLedger ca ca2 q P.shape) :=
  Bizook.Capstone.S02.target P cs b ca ca2

/-- the frozen target at the PROVED case-split column (S02 rows of `V02.just`) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (ca : CACounts) (ca2 : ℕ) :
    G06R2.S02.Target P cs b
      (fun r _ => kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r)) :=
  Bizook.Capstone.S02.target_caseSplit P cs b ca ca2

/-- per-kind rows at the exact proved values (frozen `LeafCert` dispatch) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) (cells ℓ' : ℕ) :
    LeafCert P cs b x (.commitW1 cells ℓ') ((ell p q : ℚ) / Fintype.card F) :=
  Bizook.Capstone.S02.leafCert_commitW1 P cs b x cells ℓ' le_rfl

example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) : LeafCert P cs b x .maskSum (1 / (Fintype.card F : ℚ)) :=
  Bizook.Capstone.S02.leafCert_maskSum P cs b x le_rfl

example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) (j : ℕ) (hj : 1 ≤ j) : LeafCert P cs b x (.front j) (3 / (Fintype.card F : ℚ)) :=
  Bizook.Capstone.S02.leafCert_front P cs b x j hj le_rfl

/-- the ε row unfolded by hand (exact frozen `LeafCert .maskSum` body) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) : 1 ≤ ell p q → ∀ (τ α : Fin (ell p q) → F) (az bz cz : (Fin (ell p q) → Fin 2) → F)
      (M : Fin (3 * ell p q + 1) → F) (μt : F), mleEval (fun b => az b * bz b + cz b) τ ≠ 0 →
        prob (fun ε : F => decide (frontSumAfter (Qfront (ell p q) ε τ az bz cz M) α 0 = μt)) ≤
          1 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.S02.leafCert_maskSum P cs b x le_rfl

/-- the α_j row unfolded by hand (exact frozen `LeafCert (.front j)` body) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (x : Fin p → F) (j : ℕ) (hj : 1 ≤ j) : ∀ (h : j - 1 < ell p q) (ε : F) (τ : Fin (ell p q) → F)
      (az bz cz : (Fin (ell p q) → Fin 2) → F) (M : Fin (3 * ell p q + 1) → F) (α : Fin (ell p q) → F)
      (run : F) (msg : FrontMsg F), frontSumAfter (Qfront (ell p q) ε τ az bz cz M) α (j - 1) ≠ run →
        prob (fun Y : F => decide (frontSumAfter (Qfront (ell p q) ε τ az bz cz M)
          (Function.update α ⟨j - 1, h⟩ Y) j = frontStep run msg Y)) ≤ 3 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.S02.leafCert_front P cs b x j hj le_rfl

/-- the indexed family members (round `1`, `2`, `j + 2`) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (ca : CACounts) (ca2 : ℕ) (x : Fin p → F) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ ell p q) :
    LeafCert P cs b x (roundKind (ell p q) P.shape 1) (declaredLedger ca ca2 q P.shape 1 x) ∧
      LeafCert P cs b x (roundKind (ell p q) P.shape 2) (declaredLedger ca ca2 q P.shape 2 x) ∧
      LeafCert P cs b x (roundKind (ell p q) P.shape (j + 2)) (declaredLedger ca ca2 q P.shape (j + 2) x) :=
  ⟨Bizook.Capstone.S02.cert_tau P cs b ca ca2 x, Bizook.Capstone.S02.cert_eps P cs b ca ca2 x,
    Bizook.Capstone.S02.cert_alpha P cs b ca ca2 x j hj1 hj2⟩

/-- chain level (frozen I06 shapes) for R00's claim family, at the declared ledger -/
example {sh : Shape} (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K)
    (hDC : C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol) (hU : (levelCode b sh.level0).U)
    (verifier : QueryFn F p q sh) (ca : CACounts) (ca2 : ℕ) :
    I06.Round1 cs b decCol (Bizook.Capstone.R00.chain cs b verifier) (declaredLedger ca ca2 q sh) ∧
      ∀ n, n ≤ ell p q →
        I06.RoundStep (Bizook.Capstone.R00.chain cs b verifier) (declaredLedger ca ca2 q sh) n :=
  Bizook.Capstone.S02.chain_s02 cs b decCol hDC hU verifier ca ca2

/-- `I06.RoundStep` unfolded verbatim at the ε round (`n = 0`) -/
example {sh : Shape} (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (verifier : QueryFn F p q sh) (ca : CACounts) (ca2 : ℕ) :
    0 + 1 < roundsOf p q sh →
    ∀ x (pf : Seq (ProofString (fun _ => F) (len p q sh)) (0 + 2)) (ρ : Seq (Rand F p q sh) (0 + 1)),
      Bizook.Capstone.R00.chain cs b verifier (0 + 1) x (pf.take (0 + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand F p q sh (0 + 2) => Bizook.Capstone.R00.chain cs b verifier (0 + 2) x pf (ρ.snoc r))
          ≤ declaredLedger ca ca2 q sh (0 + 2) x :=
  Bizook.Capstone.S02.roundSteps_declared cs b verifier ca ca2 0 (Nat.zero_le _)

end Generic

/-! Concrete instances -/

/-- GF(2^8) generic parameters (zero code; `ell 1 1 = 1`): the frozen target holds at the declared
ledger, and FAILS at the zero ledger (the slot `κ` is load-bearing; R06's ε bound is attained). -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S02.Target paramsGeneric cs paramsGeneric.code (declaredLedger ca ca2 1 paramsGeneric.shape) :=
  Bizook.Capstone.S02.target paramsGeneric cs paramsGeneric.code ca ca2

example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    ¬ G06R2.S02.Target paramsGeneric cs paramsGeneric.code (fun _ _ => 0) :=
  Bizook.Capstone.S02.not_target_zero paramsGeneric cs paramsGeneric.code (by decide)

/-- the `DecidableEq` instance `TargetsProfiles` builds `rsParams20` with -/
noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

/-- GF(2^128), SM-R 2^20 parameters (`rsParams20`, factor-1 CA counts) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem Bizook.Capstone.Field128 64 (2 ^ 20 - 64)) :
    G06R2.S02.Target G06R2.Profiles.rsParams20.toParams cs G06R2.Profiles.rsParams20.toParams.code
      (declaredLedger (caOf .factor1) G06R2.Profiles.rsParams20.toParams.shape.aux.n2 (2 ^ 20 - 64)
        G06R2.Profiles.rsParams20.toParams.shape) :=
  Bizook.Capstone.S02.target _ cs _ _ _
