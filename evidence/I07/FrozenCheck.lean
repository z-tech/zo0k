import Bizook.Capstone.Work.I07
import Bizook.Capstone.Work.C01
import Bizook.Capstone.Work.C02
import Bizook.Capstone.Work.C03
import Bizook.Capstone.Work.C07
import Bizook.Capstone.Work.C08
import Bizook.Capstone.TargetsProfiles

/-! I07 frozen check (TargetsRev2 rev 7). Each `example` restates a FROZEN type and closes it with a
delivered I07 theorem:

1. `G06R2.I07.Target` itself, and its body unfolded BY HAND (generic: every IOP, relation, decoder,
   claim chain, ledger; arbitrary malicious `(T, Aux, P₁, P₂)` inside `KnowledgeSoundWith`).
2. The instance at the integrated slots: `mkModel` with the P00 prover / any prover slot, the P01
   verifier, the V02a ledger as `κ`, `E_B`, the native state on R00's chain; the frozen
   `S06.Target` at the P05 named slots; the contract `knowledgeFor` for the named model.
3. Non-vacuity: on every RS bundle (CodeHyps assembled from integrated C01/C02/C03/C08 + F04 as in
   evidence/I06 — EVIDENCE ONLY, named producer `RS.discharge` (H04/C10); DC from integrated C07)
   the instance holds UNCONDITIONALLY, in particular at GF(2^8) `F04.rsParamsS2` and at every
   GF(2^128) RS bundle (`P05.bizookModel128`). -/

open IOPContract Bizook.Bsm2 G06R2

/-! ### 1. The frozen generic target -/

example : G06R2.I07.Target := Bizook.Capstone.I07.target

/-- the frozen body unfolded BY HAND (same binders, same premises, same conclusion) -/
example : ∀ (Stmt Wit Coins : Type) (Sym : ℕ → Type) (len : ℕ → ℕ) (Rand : ℕ → Type)
    [∀ j, Fintype (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ),
    (∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ) →
    (∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x) →
    (∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0), ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) →
      prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x) →
    (∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) →
    ∃ hterm : TerminalLaw π R D (chainBad C) hk,
      ∀ (x : Stmt) (n : ℕ), n < π.rounds →
        ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
          (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
          (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
            ProofString Sym len (j.val + 1)),
          condProb (Ω := T × Rand (n + 1) × Unit)
            (fun ω =>
              !decide (R x (firstMessageExtractor π D hk x
                ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
                (nativeState π R D (chainBad C) hk hterm).afterVerifier x (n + 1) (P₁ ω.1).1
                  ((P₁ ω.1).2.1.snoc ω.2.1))
            (fun ω => !(nativeState π R D (chainBad C) hk hterm).afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
            ≤ κ (n + 1) x :=
  Bizook.Capstone.I07.target

/-- the named target implies the UNCHANGED contract predicate (extractor coins `Unit`) -/
example {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
    [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins)
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
    (hk : 0 < π.rounds) (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (κ : ℕ → Stmt → ℚ) (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    π.KnowledgeSound R κ :=
  Bizook.Capstone.I07.knowledgeSound_of_claimChain π R D hk C κ hlast hκ h1 hstep

/-! ### 2. The instance at the integrated slots -/

section Instance
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- every prover slot: the frozen `mkModel` with the P01 verifier and the V02a ledger -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ∃ hterm : TerminalLaw (mkIOP prover (Bizook.Capstone.P01.verifier P.code idx.denote)) idx.denote.Sat
        (DB P.code decCol)
        (chainBad (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote)))
        (roundsOf_pos p q P.shape),
      knowledgeWithFor
        (mkModel P idx prover (Bizook.Capstone.P01.verifier P.code idx.denote)
          (V02a.declaredLedger ca ca2 q P.shape))
        Unit (EB P.code decCol prover (Bizook.Capstone.P01.verifier P.code idx.denote))
        (nativeState (mkIOP prover (Bizook.Capstone.P01.verifier P.code idx.denote)) idx.denote.Sat
          (DB P.code decCol)
          (chainBad (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote)))
          (roundsOf_pos p q P.shape) hterm) :=
  ⟨_, Bizook.Capstone.I07.instance_mk P idx decCol prover ca ca2 hC hDC⟩

/-- `I07.instance`, written against the FROZEN `mkModel` / frozen `G06R2.declaredLedger` with the
P00 prover (P05's named model unfolded by hand) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ∃ hterm : TerminalLaw
        (mkIOP (Bizook.Capstone.P00.prover P.code idx.denote) (Bizook.Capstone.P01.verifier P.code idx.denote))
        idx.denote.Sat (DB P.code decCol)
        (chainBad (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote)))
        (roundsOf_pos p q P.shape),
      knowledgeWithFor
        (mkModel P idx (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote) (G06R2.declaredLedger ca ca2 q P.shape))
        Unit (EB P.code decCol (Bizook.Capstone.P00.prover P.code idx.denote)
          (Bizook.Capstone.P01.verifier P.code idx.denote))
        (nativeState
          (mkIOP (Bizook.Capstone.P00.prover P.code idx.denote) (Bizook.Capstone.P01.verifier P.code idx.denote))
          idx.denote.Sat (DB P.code decCol)
          (chainBad (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote)))
          (roundsOf_pos p q P.shape) hterm) :=
  Bizook.Capstone.I07.«instance» P idx decCol ca ca2 hC hDC

/-- the frozen `S06.Target` at the P05 named slots (what S06 consumes) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) (V02a.declaredLedger ca ca2 q P.shape)
      (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote)) ca ca2 :=
  Bizook.Capstone.I07.s06_named P idx decCol ca ca2

/-- the contract's `KnowledgeSound` for the P05 named model; `κ` = its `bounds.knowledgeError` -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    letI := (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).randomFinite
    letI := (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).randomNonempty
    letI := (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).relationDecidable
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).protocol.KnowledgeSound idx.denote.Sat
      (V02a.declaredLedger ca ca2 q P.shape) :=
  Bizook.Capstone.I07.knowledgeFor_model P idx decCol ca ca2 hC hDC

/-- the ledger IS the model's error function (P05, `rfl`) -/
example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).bounds.knowledgeError =
      V02a.declaredLedger ca ca2 q P.shape := rfl

end Instance

/-! ### 3. Non-vacuity: RS bundles (both premises discharged) -/

section RSInstance
open Bizook.Capstone

/-- EVIDENCE ONLY (verbatim from evidence/I06/FrozenCheck.lean; same assembly as evidence/S03,
S04): `CodeHyps` for every RS bundle from integrated C01/C02/C03/C08 + F04. Named producer of this
statement: `RS.discharge` (H04/C10). -/
private theorem codeHyps_rs {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (mode : G4Mode) (P : RSParams F p q) :
    CodeHyps (rsFam P.field.β) P.shape (caOf mode) P.shape.aux.n2 := by
  have hN := F04.rs_normalizers P
  obtain ⟨hca, hlast, haux⟩ := C03.caHyps_rsParams mode P
  have hU := C02.uHyps_rsParams P
  have hPad := C08.rsParams_padHyps P
  exact ⟨fun l hl => ⟨C01.level_inj _ hN (P.rsLevels l hl), hU.1 l hl, hPad.1 l hl, hca l hl⟩,
    hlast, C01.aux_inj _ hN P.rsAux, hU.2, hPad.2, haux⟩

/-- every RS bundle, every G-4 mode, the integrated C07 decoder: named-extractor KS of the named
model holds UNCONDITIONALLY -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} (mode : G4Mode)
    (P : RSParams F p q) (idx : SparseIndex F p q) :
    ∃ hterm : TerminalLaw (P05.bizookIOP P.toParams idx) idx.denote.Sat
        (DB P.toParams.code (C07.decColRS P)) (chainBad (P05.bizookChain P.toParams idx))
        (roundsOf_pos p q P.shape),
      knowledgeWithFor (P05.bizookModel P.toParams idx mode) Unit
        (EB P.toParams.code (C07.decColRS P) (P05.bizookProver P.toParams idx)
          (P05.bizookVerifier P.toParams idx))
        (nativeState (P05.bizookIOP P.toParams idx) idx.denote.Sat (DB P.toParams.code (C07.decColRS P))
          (chainBad (P05.bizookChain P.toParams idx)) (roundsOf_pos p q P.shape) hterm) :=
  I07.«instance» P.toParams idx (C07.decColRS P) (caOf mode) P.shape.aux.n2 (codeHyps_rs mode P)
    (C07.c07_target P)

section GF128
/-- the same `DecidableEq` instance P05 uses for `bizookModel128` -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- GF(2^128): the contract KS of `P05.bizookModel128` for every RS bundle, unconditionally -/
example {p q : ℕ} (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel128 P idx mode) :=
  I07.knowledgeFor_model_mode P.toParams idx (C07.decColRS P) mode (codeHyps_rs mode P)
    (C07.c07_target P)

/-- GF(2^128) SM-R profile bundle `rsParams20` (`p = 64`, `q = 2^20 - 64`) -/
example (idx : SparseIndex Field128 64 (2 ^ 20 - 64)) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel128 G06R2.Profiles.rsParams20 idx mode) :=
  I07.knowledgeFor_model_mode G06R2.Profiles.rsParams20.toParams idx
    (C07.decColRS G06R2.Profiles.rsParams20) mode (codeHyps_rs mode _) (C07.c07_target _)
end GF128

/-- GF(2^8), the two-level folding bundle `F04.rsParamsS2` -/
example (idx : SparseIndex GF8 1 1) :
    Bizook.Capstone.Generic.Targets.knowledgeFor (P05.bizookModel F04.rsParamsS2.toParams idx .factor1) :=
  I07.knowledgeFor_model_mode F04.rsParamsS2.toParams idx (C07.decColRS F04.rsParamsS2) .factor1
    (codeHyps_rs .factor1 F04.rsParamsS2) (C07.c07_target F04.rsParamsS2)

end RSInstance
