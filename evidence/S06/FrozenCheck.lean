import Bizook.Capstone.Work.S06

/-! S06 frozen check (TargetsRev2 rev 7). Each `example` restates a FROZEN type and closes it with
a delivered S06 theorem.

1. `G06R2.S06.Target` at the slot producers (P01 verifier, frozen `declaredLedger`, R00 chain),
   every prover slot; the same with the body unfolded BY HAND down to the contract's quantifiers
   (arbitrary malicious `(T, Aux, P₁, P₂)`, finite nonempty `T`, extractor coins `Unit`).
2. Exactly H00's S06 conjunct at H00's slots (`prover` P00, `verifier` P01, `C` R00, ledger as H00
   passes it), and at P05's named slots.
3. The unchanged contract `IOP.KnowledgeSound` with the explicit ledger as `κ`, for the frozen
   `mkModel`, `P05.bizookModelCA`, `P05.bizookModel` and `P05.bizookModel128`.
4. RS bundles: the frozen `RS.discharge`, and S06 with both premises discharged
   (GF(2^128) every RS bundle and `rsParams20`; GF(2^8) `F04.rsParamsS2`). -/

open IOPContract Bizook.Bsm2 G06R2

section Slots
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ### 1. The frozen target at the slot producers -/

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol prover (Bizook.Capstone.P01.verifier P.code idx.denote)
      (G06R2.declaredLedger ca ca2 q P.shape)
      (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
      ca ca2 :=
  Bizook.Capstone.S06.target P idx decCol prover ca ca2

/-- the frozen body unfolded BY HAND (`S06.Target`, `knowledgeWithFor`, `KnowledgeSoundWith`,
`mkModel` fields) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) :
    CodeHyps P.code P.shape ca ca2 →
    C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
    ∃ hterm : TerminalLaw (mkIOP prover (Bizook.Capstone.P01.verifier P.code idx.denote))
        idx.denote.Sat (DB P.code decCol)
        (chainBad (Bizook.Capstone.R00.chain idx.denote P.code
          (Bizook.Capstone.P01.verifier P.code idx.denote)))
        (roundsOf_pos p q P.shape),
      ∀ (x : Fin p → F) (n : ℕ), n < roundsOf p q P.shape →
        ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
          (P₁ : T → Seq (ProofString (fun _ => F) (len p q P.shape)) (n + 1) ×
            Seq (Rand F p q P.shape) n × Aux)
          (P₂ : Aux → Rand F p q P.shape (n + 1) → (j : Fin (roundsOf p q P.shape)) → n + 1 ≤ j.val →
            ProofString (fun _ => F) (len p q P.shape) (j.val + 1)),
          condProb (Ω := T × Rand F p q P.shape (n + 1) × Unit)
            (fun ω =>
              !decide (idx.denote.Sat x
                (EB P.code decCol prover (Bizook.Capstone.P01.verifier P.code idx.denote) x
                  ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
                (nativeState (mkIOP prover (Bizook.Capstone.P01.verifier P.code idx.denote))
                  idx.denote.Sat (DB P.code decCol)
                  (chainBad (Bizook.Capstone.R00.chain idx.denote P.code
                    (Bizook.Capstone.P01.verifier P.code idx.denote)))
                  (roundsOf_pos p q P.shape) hterm).afterVerifier x (n + 1) (P₁ ω.1).1
                  ((P₁ ω.1).2.1.snoc ω.2.1))
            (fun ω => !(nativeState (mkIOP prover (Bizook.Capstone.P01.verifier P.code idx.denote))
                  idx.denote.Sat (DB P.code decCol)
                  (chainBad (Bizook.Capstone.R00.chain idx.denote P.code
                    (Bizook.Capstone.P01.verifier P.code idx.denote)))
                  (roundsOf_pos p q P.shape) hterm).afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
            ≤ G06R2.declaredLedger ca ca2 q P.shape (n + 1) x :=
  Bizook.Capstone.S06.target P idx decCol prover ca ca2

/-! ### 2. H00's conjunct at H00's slots; P05 named slots -/

/-- literally the S06 conjunct of `H00.Target P idx decCol prover verifier C Psi canon ca ca2` at
`prover := P00.prover`, `verifier := P01.verifier`, `C := R00.chain` -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    S06.Target P idx decCol (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) (declaredLedger ca ca2 q P.shape)
      (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
      ca ca2 :=
  Bizook.Capstone.S06.target_named P idx decCol ca ca2

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedgerCA P ca ca2)
      (Bizook.Capstone.P05.bizookChain P idx) ca ca2 :=
  Bizook.Capstone.S06.s06_named_model P idx decCol ca ca2

/-- consistent with I07's delivery (same proposition) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.S06.Target P idx decCol (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedgerCA P ca ca2)
      (Bizook.Capstone.P05.bizookChain P idx) ca ca2 :=
  Bizook.Capstone.I07.s06_named P idx decCol ca ca2

/-! ### 3. The unchanged contract predicate, explicit ledger -/

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Bizook.Capstone.Generic.Targets.knowledgeFor
      (mkModel P idx prover (Bizook.Capstone.P01.verifier P.code idx.denote)
        (declaredLedger ca ca2 q P.shape)) :=
  Bizook.Capstone.S06.knowledgeFor P idx decCol prover ca ca2 hC hDC

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps P.code P.shape ca ca2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    letI := (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).randomFinite
    letI := (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).randomNonempty
    letI := (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).relationDecidable
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).protocol.KnowledgeSound idx.denote.Sat
      (declaredLedger ca ca2 q P.shape) :=
  Bizook.Capstone.S06.knowledgeSound_model P idx decCol ca ca2 hC hDC

/-- the explicit ledger IS the model's `bounds.knowledgeError` -/
example (P : Params F p q) (idx : SparseIndex F p q) (ca : CACounts) (ca2 : ℕ) :
    (Bizook.Capstone.P05.bizookModelCA P idx ca ca2).bounds.knowledgeError =
      declaredLedger ca ca2 q P.shape := rfl

example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (mode : G4Mode)
    (hC : CodeHyps P.code P.shape (caOf mode) P.shape.aux.n2)
    (hDC : C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    Bizook.Capstone.Generic.Targets.knowledgeFor (Bizook.Capstone.P05.bizookModel P idx mode) :=
  Bizook.Capstone.S06.knowledgeFor_model_mode P idx decCol mode hC hDC

/-! ### 4. RS bundles -/

example (mode : G4Mode) : RS.discharge (F := F) (p := p) (q := q) mode :=
  Bizook.Capstone.S06.rs_discharge mode

/-- S06 at the slot producers on every RS bundle: both frozen premises are provable -/
example (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q)
    (prover : ProverFn F p q P.shape) :
    CodeHyps P.toParams.code P.toParams.shape (caOf mode) P.shape.aux.n2 ∧
      C07.DC P.toParams.code P.toParams.shape.level0.n P.toParams.shape.level0.K
        P.toParams.shape.level0.rad (Bizook.Capstone.C07.decColRS P) ∧
      S06.Target P.toParams idx (Bizook.Capstone.C07.decColRS P) prover
        (Bizook.Capstone.P01.verifier P.toParams.code idx.denote)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape)
        (Bizook.Capstone.R00.chain idx.denote P.toParams.code
          (Bizook.Capstone.P01.verifier P.toParams.code idx.denote)) (caOf mode) P.shape.aux.n2 :=
  ⟨Bizook.Capstone.S06.codeHyps_rs mode P, Bizook.Capstone.C07.c07_target P,
    Bizook.Capstone.S06.target _ idx _ prover _ _⟩

example (mode : G4Mode) (P : RSParams F p q) (idx : SparseIndex F p q) :
    Bizook.Capstone.Generic.Targets.knowledgeFor (Bizook.Capstone.P05.bizookModel P.toParams idx mode) :=
  Bizook.Capstone.S06.knowledgeFor_rs mode P idx

end Slots

section GF128
open Bizook.Capstone in
noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

example {p q : ℕ} (P : RSParams Bizook.Capstone.Field128 p q) (idx : SparseIndex Bizook.Capstone.Field128 p q) (mode : G4Mode) :
    letI := (Bizook.Capstone.P05.bizookModel128 P idx mode).randomFinite
    letI := (Bizook.Capstone.P05.bizookModel128 P idx mode).randomNonempty
    letI := (Bizook.Capstone.P05.bizookModel128 P idx mode).relationDecidable
    (Bizook.Capstone.P05.bizookModel128 P idx mode).protocol.KnowledgeSound idx.denote.Sat
      (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) :=
  Bizook.Capstone.S06.knowledgeSound_128 P idx mode

example (idx : SparseIndex Bizook.Capstone.Field128 64 (2 ^ 20 - 64)) (mode : G4Mode) :
    Bizook.Capstone.Generic.Targets.knowledgeFor
      (Bizook.Capstone.P05.bizookModel128 G06R2.Profiles.rsParams20 idx mode) :=
  Bizook.Capstone.S06.knowledgeFor_128_rsParams20 idx mode
end GF128

/-- GF(2^8), the two-level folding bundle `F04.rsParamsS2` -/
example (idx : SparseIndex GF8 1 1) :
    Bizook.Capstone.Generic.Targets.knowledgeFor
      (Bizook.Capstone.P05.bizookModel Bizook.Capstone.F04.rsParamsS2.toParams idx .factor1) :=
  Bizook.Capstone.S06.knowledgeFor_rs .factor1 Bizook.Capstone.F04.rsParamsS2 idx
