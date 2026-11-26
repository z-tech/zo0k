import Bizook.Capstone.Work.I06
import Bizook.Capstone.Work.C01
import Bizook.Capstone.Work.C02
import Bizook.Capstone.Work.C03
import Bizook.Capstone.Work.C07
import Bizook.Capstone.Work.C08

/-! I06 frozen check (TargetsRev2 rev 6). Each `example` restates a FROZEN type (`G06R2.I06.Target`,
`Round1`, `RoundStep`, with the claim-chain slot `C` and the ledger slot `κ`) and closes it with a
delivered I06 theorem:

1. `I06.Target` at the slot producers (`C := R00.chain cs b (P01.verifier b cs)`,
   `κ := declaredLedger …`), at every admissible shape (`P : Params`, or the frozen binder shape
   with the premise `Adm p q sh`); its body unfolded BY HAND; `V02a`, `V02.decl`, every dominating
   ledger, the proved column, every HYP-RP verifier, the H00/S06 model instance; the I01 lift.
2. Non-vacuity on the RS instance (CodeHyps assembled from integrated C01/C02/C03/C08 + F04, as in
   evidence/S03, S04 — evidence only; producer `RS.discharge`, H04/C10; DC from integrated C07):
   I06 holds UNCONDITIONALLY for every RS bundle.
3. STATEMENT DEFECTS of the literal frozen statement (free `C`, free `κ`, free `sh`):
   * zero ledger: `¬ I06.Target … (fun _ _ => 0) …` whenever CodeHyps ∧ DC hold (every admissible
     shape, every verifier), concretely on the GF(2^8) RS bundle; hence `¬ ∀ κ, …`;
   * free claim family: `C ≡ true` fails Round1 on that bundle;
   * free shape at the DECLARED ledger: `¬ ∀ sh, …` (the non-admissible `shBad` over `ZMod 2`,
     with CodeHyps and DC TRUE there). -/

open IOPContract Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-! ### 1. The frozen target at the slot producers -/

/-- **frozen `I06.Target` at the slot producers**, every admissible `P` -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs))
      (declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.I06.target P cs b decCol ca ca2

/-- the same in the frozen binder shape (free `sh`) with the premise `Adm p q sh` -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) {sh : Shape} (hA : Adm p q sh)
    (b : CodeFam F) (decCol : ColDecoder F sh.level0.n sh.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs))
      (declaredLedger ca ca2 q sh) ca ca2 :=
  Bizook.Capstone.I06.target_adm cs hA b decCol ca ca2

/-- the frozen `I06.Target` body (with `Round1` and `RoundStep`) unfolded BY HAND -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    CodeHyps b P.shape ca ca2 → C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
      (∀ x (pf : Seq (ProofString (fun _ => F) (len p q P.shape)) 1) (ρ : Seq (Rand F p q P.shape) 0),
        ¬ cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos 0⟩)) →
          prob (fun r : Rand F p q P.shape 1 =>
            Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) 1 x pf (ρ.snoc r)) ≤
            declaredLedger ca ca2 q P.shape 1 x) ∧
      ∀ n, n + 1 < roundsOf p q P.shape →
        ∀ x (pf : Seq (ProofString (fun _ => F) (len p q P.shape)) (n + 2))
          (ρ : Seq (Rand F p q P.shape) (n + 1)),
          Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) (n + 1) x
              (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
            prob (fun r : Rand F p q P.shape (n + 2) =>
              Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) (n + 2) x pf (ρ.snoc r)) ≤
              declaredLedger ca ca2 q P.shape (n + 2) x :=
  Bizook.Capstone.I06.target P cs b decCol ca ca2

/-- the declared row unfolded (SPEC §8.3 profile column at the round's kind) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs))
      (fun r _ => kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
      ca ca2 :=
  Bizook.Capstone.I06.target P cs b decCol ca ca2

/-- the integrated producer V02a -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs))
      (V02a.declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.I06.target_v02a P cs b decCol ca ca2

/-- every ledger with the frozen declaration `V02.decl` -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (κ : Ledger F p) (h : V02.decl P ca ca2 κ) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs))
      κ ca ca2 :=
  Bizook.Capstone.I06.target_of_decl P cs b decCol ca ca2 κ h

/-- every ledger dominating the PROVED column, every verifier satisfying the frozen HYP-RP with the
P01 decision core -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (verifier : QueryFn F p q P.shape)
    (hRP : P01.hypRP verifier (Bizook.Capstone.P01.decisionCore b cs)) (κ : Ledger F p)
    (ca : CACounts) (ca2 : ℕ)
    (hdom : ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b verifier) κ ca ca2 :=
  Bizook.Capstone.I06.target_of_dom P cs b decCol verifier hRP κ ca ca2 hdom

/-- the proved column itself -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs))
      (fun r _ => kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))
      ca ca2 :=
  Bizook.Capstone.I06.target_caseSplit P cs b decCol ca ca2

/-- the S06/H00 instance (`cs = idx.denote`, `b = P.code`, the P01 verifier slot) -/
example (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ) :
    G06R2.I06.Target idx.denote P.code decCol
      (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
      (declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.I06.target_model P idx decCol ca ca2

/-- the R00 slot `C` is the one whose last value is the P01 decision (frozen `R00.Last`) -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (prover : ProverFn F p q P.shape) :
    R00.Last prover (Bizook.Capstone.P01.verifier b cs)
      (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs)) :=
  Bizook.Capstone.R00.chain_last cs b prover _

/-- I01 lift (consumed by I07/S06): the conditional `chainBad` bound on the contract coin space -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (ca : CACounts) (ca2 : ℕ)
    (hC : CodeHyps b P.shape ca ca2)
    (hDC : C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol)
    {T E : Type} [Fintype T] [Fintype E] (n : ℕ) (hn : n + 1 < roundsOf p q P.shape) (x : Fin p → F)
    (P₁ : T → Seq (ProofString (fun _ => F) (len p q P.shape)) (n + 2) × Seq (Rand F p q P.shape) (n + 1)) :
    condProb (Ω := T × Rand F p q P.shape (n + 2) × E)
      (fun ω => chainBad (Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs)) (n + 1) x
        (P₁ ω.1).1 ((P₁ ω.1).2.snoc ω.2.1))
      (fun ω => !Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) (n + 1) x
        ((P₁ ω.1).1.take (n + 1) (Nat.le_succ _)) (P₁ ω.1).2) ≤ declaredLedger ca ca2 q P.shape (n + 2) x :=
  Bizook.Capstone.I06.condProb_step P cs b decCol ca ca2 hC hDC n hn x P₁

/-- the I06 output in the EXACT premise form of the frozen generic transfer `I07.Target`
(`π := mkIOP prover (P01.verifier b cs)`, `R := cs.Sat`, `D := DB b decCol`, `C := R00.chain …`,
`κ := declaredLedger …`): what S06 feeds to I07 -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps b P.shape ca ca2)
    (hDC : C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    (∀ x pf ρ, Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs)
        (mkIOP prover (Bizook.Capstone.P01.verifier b cs)).rounds x pf ρ =
        (mkIOP prover (Bizook.Capstone.P01.verifier b cs)).decision x pf ρ) ∧
    (∀ (x : Fin p → F) n, n < (mkIOP prover (Bizook.Capstone.P01.verifier b cs)).rounds →
      0 ≤ declaredLedger ca ca2 q P.shape (n + 1) x) ∧
    (∀ x (pf : Seq (ProofString (fun _ => F) (len p q P.shape)) 1) (ρ : Seq (Rand F p q P.shape) 0),
      ¬ cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos 0⟩)) →
        prob (fun r : Rand F p q P.shape 1 =>
          Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) 1 x pf (ρ.snoc r)) ≤
          declaredLedger ca ca2 q P.shape 1 x) ∧
    (∀ (x : Fin p → F) n, n + 1 < (mkIOP prover (Bizook.Capstone.P01.verifier b cs)).rounds →
      ∀ (pf : Seq (ProofString (fun _ => F) (len p q P.shape)) (n + 2)) (ρ : Seq (Rand F p q P.shape) (n + 1)),
        Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) (n + 1) x
            (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
          prob (fun r : Rand F p q P.shape (n + 2) =>
            Bizook.Capstone.R00.chain cs b (Bizook.Capstone.P01.verifier b cs) (n + 2) x pf (ρ.snoc r)) ≤
            declaredLedger ca ca2 q P.shape (n + 2) x) :=
  Bizook.Capstone.I06.i07_premises P cs b decCol prover ca ca2 hC hDC

/-- zero ledger (generic): under `CodeHyps` and `C07.DC` the zero ledger fails, for EVERY verifier -/
example (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (verifier : QueryFn F p q P.shape)
    (ca : CACounts) (ca2 : ℕ) (hC : CodeHyps b P.shape ca ca2)
    (hDC : C07.DC b P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol) :
    ¬ G06R2.I06.Target cs b decCol (Bizook.Capstone.R00.chain cs b verifier) (fun _ _ => 0) ca ca2 :=
  Bizook.Capstone.I06.not_target_zero P cs b decCol verifier ca ca2 hC hDC

end Frozen

/-! ### 2. Non-vacuity on the RS instance; 3. the slot defects -/

section RSInstance
open Bizook.Capstone

/-- EVIDENCE ONLY (not a producer; same assembly as evidence/S03 and evidence/S04 FrozenCheck):
`CodeHyps` holds for every RS bundle, from the integrated C01 (INJ), C02 (U), C03 (CA, both G-4
modes), C08 (PAD) and F04 (O1). Named producer of this statement: `RS.discharge` (H04/C10). -/
private theorem codeHyps_rs {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (mode : G4Mode) (P : RSParams F p q) :
    CodeHyps (rsFam P.field.β) P.shape (caOf mode) P.shape.aux.n2 := by
  have hN := F04.rs_normalizers P
  obtain ⟨hca, hlast, haux⟩ := C03.caHyps_rsParams mode P
  have hU := C02.uHyps_rsParams P
  have hPad := C08.rsParams_padHyps P
  exact ⟨fun l hl => ⟨C01.level_inj _ hN (P.rsLevels l hl), hU.1 l hl, hPad.1 l hl, hca l hl⟩,
    hlast, C01.aux_inj _ hN P.rsAux, hU.2, hPad.2, haux⟩

/-- every RS bundle, every G-4 mode, the integrated C07 decoder: Round1 and EVERY round step hold
UNCONDITIONALLY at the declared ledger (both frozen premises discharged) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} (mode : G4Mode)
    (P : RSParams F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    I06.Round1 cs (rsFam P.field.β) (C07.decColRS P)
        (R00.chain cs (rsFam P.field.β) (P01.verifier (rsFam P.field.β) cs))
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) ∧
      ∀ n, I06.RoundStep (sh := P.shape)
        (R00.chain cs (rsFam P.field.β) (P01.verifier (rsFam P.field.β) cs))
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) n :=
  I06.target P.toParams cs (rsFam P.field.β) (C07.decColRS P) (caOf mode) P.shape.aux.n2
    (codeHyps_rs mode P) (C07.c07_target P)

/-- GF(2^8), the two-level folding bundle `F04.rsParamsS2` (rounds 1 … 10: τ, ε, α_1, λ, η, fold,
switch, fold, γ, terminal) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    I06.Round1 cs (rsFam F04.rsParamsS2.field.β) (C07.decColRS F04.rsParamsS2)
        (R00.chain cs (rsFam F04.rsParamsS2.field.β) (P01.verifier (rsFam F04.rsParamsS2.field.β) cs))
        (declaredLedger (caOf .factor1) shapeS2.aux.n2 1 shapeS2) ∧
      ∀ n, I06.RoundStep (sh := F04.rsParamsS2.shape)
        (R00.chain cs (rsFam F04.rsParamsS2.field.β) (P01.verifier (rsFam F04.rsParamsS2.field.β) cs))
        (declaredLedger (caOf .factor1) shapeS2.aux.n2 1 shapeS2) n :=
  I06.target F04.rsParamsS2.toParams cs _ (C07.decColRS F04.rsParamsS2) _ _
    (codeHyps_rs .factor1 F04.rsParamsS2) (C07.c07_target F04.rsParamsS2)

/-- **κ is a slot**: at `κ ≡ 0` the frozen `I06.Target` is FALSE on the GF(2^8) RS bundle (both
premises hold there), for every verifier -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1)
    (verifier : QueryFn GF8 1 1 F04.rsParamsS2.shape) :
    ¬ G06R2.I06.Target cs (rsFam F04.rsParamsS2.field.β) (C07.decColRS F04.rsParamsS2)
      (R00.chain cs (rsFam F04.rsParamsS2.field.β) verifier) (fun _ _ => 0) (caOf .factor1)
      shapeS2.aux.n2 :=
  I06.not_target_zero F04.rsParamsS2.toParams cs _ _ verifier _ _ (codeHyps_rs .factor1 F04.rsParamsS2)
    (C07.c07_target F04.rsParamsS2)

/-- hence the universally-quantified-κ READING of the frozen statement is FALSE -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    ¬ ∀ κ : Ledger GF8 1, G06R2.I06.Target cs (rsFam F04.rsParamsS2.field.β) (C07.decColRS F04.rsParamsS2)
      (R00.chain cs (rsFam F04.rsParamsS2.field.β) (P01.verifier (rsFam F04.rsParamsS2.field.β) cs)) κ
      (caOf .factor1) shapeS2.aux.n2 :=
  fun h => I06.not_target_zero F04.rsParamsS2.toParams cs _ _ _ _ _ (codeHyps_rs .factor1 F04.rsParamsS2)
    (C07.c07_target F04.rsParamsS2) (h _)

/-- **C is a slot**: with the constant-true claim family (any κ ≤ 0 at round 1, e.g. the zero
ledger) Round1 fails as soon as some first string's `D_B` output violates the relation; the frozen
statement read with a free `C` is therefore not the intended one either (the R00 producer is used) -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} {sh : Shape}
    (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
    (decCol : ColDecoder F sh.level0.n sh.level0.K) (x : Fin p → F)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) 1) (hns : ¬ cs.Sat x (DB b decCol x (pf ⟨0, Nat.succ_pos 0⟩))) :
    ¬ I06.Round1 cs b decCol (fun _ _ _ _ => true) (fun _ _ => 0) := by
  intro h
  have hle := h x pf (fun j => j.elim0) hns
  have hpos := I06.prob_pos_of (E := fun _ : Rand F p q sh 1 => true) (Classical.arbitrary _) rfl
  exact absurd hle (not_le.mpr hpos)

end RSInstance

section NonAdmissible
open Bizook.Capstone

/-- **free shape at the DECLARED ledger is FALSE** (`ZMod 2`, `p = q = 0`, the non-admissible
`shBad` with CodeHyps and C07.DC TRUE): so the frozen binder shape needs an admissibility premise
(`target_adm` proves it with `Adm p q sh`) -/
example :
    ¬ ∀ (cs : Bizook.Capstone.Generic.ConstraintSystem (ZMod 2) 0 0) (sh : Shape) (b : CodeFam (ZMod 2))
      (decCol : ColDecoder (ZMod 2) sh.level0.n sh.level0.K) (ca : CACounts) (ca2 : ℕ),
      G06R2.I06.Target cs b decCol (R00.chain cs b (P01.verifier b cs)) (declaredLedger ca ca2 0 sh) ca ca2 :=
  fun h => I06.not_target_declared_nonadm (SparseIndex.denote ⟨[], [], []⟩) _
    (h _ I06.shBad (I06.bId (ZMod 2)) (I06.decColBad (ZMod 2)) _ _)

/-- the counterexample's premises hold … -/
example : CodeHyps (I06.bId (ZMod 2)) I06.shBad (I06.caAll (ZMod 2)) (Fintype.card (ZMod 2)) :=
  I06.codeHyps_shBad
example : C07.DC (I06.bId (ZMod 2)) I06.shBad.level0.n I06.shBad.level0.K I06.shBad.level0.rad
    (I06.decColBad (ZMod 2)) := I06.dc_shBad

/-- … and the shape violates `rad < n` (LevelAdm) at the switch source level, hence `Adm` -/
example : ¬ LevelAdm I06.shBad.level0 := I06.not_levelAdm_shBad
example (p q : ℕ) : ¬ Adm p q I06.shBad := I06.not_adm_shBad p q

end NonAdmissible
