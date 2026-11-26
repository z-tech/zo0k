import Bizook.Capstone.Work.S04
import Bizook.Capstone.Work.C01
import Bizook.Capstone.Work.C02
import Bizook.Capstone.Work.C03
import Bizook.Capstone.Work.C08

/-! S04 frozen check (TargetsRev2 rev 6, sha 2c5ab69d…). Each `example` restates a FROZEN type and
closes it with a delivered S04 theorem:

1. `G06R2.S04.Target` at the ledger SLOT's producer (`V02.decl` / `V02a.declaredLedger`, the ledger
   `H00`/`H04` hard-code); the S04.Target body unfolded BY HAND; every `κ` with `V02.decl`; every
   dominating `κ`; the proved column; the frozen `V02.just`.
2. The glue along I02's partition (`S04 ↔ (CodeHyps → S02) ∧ S03`, any `κ`) and the partition with
   kinds; the per-round certificate at the declared row.
3. Non-vacuity on the RS instance (CodeHyps assembled from integrated C01/C02/C03/C08 + F04, as in
   evidence/S03 — evidence only; producer `RS.discharge`, H04/C10): S04 holds UNCONDITIONALLY for
   every RS bundle (GF(2^8) and GF(2^128) instances), and the ledger slot is load-bearing:
   `S04.Target` at `κ ≡ 0` is FALSE on the GF(2^8) RS bundle, hence the universally-quantified-κ
   reading `∀ κ, S04.Target … κ …` is FALSE. -/

open IOPContract Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ)

/-! ### 1. The frozen target at the slot producer -/

/-- **frozen `S04.Target` at the declared ledger** (V02.decl slot) -/
example : G06R2.S04.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.S04.target P cs b ca ca2

/-- the frozen `S04.Target` body, by hand -/
example :
    CodeHyps b P.shape ca ca2 →
      ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
        LeafCert P cs b x (roundKind (ell p q) P.shape r) (declaredLedger ca ca2 q P.shape r x) :=
  Bizook.Capstone.S04.target P cs b ca ca2

/-- the declared row unfolded (the profile column at the round's kind) -/
example :
    CodeHyps b P.shape ca ca2 →
      ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
        LeafCert P cs b x (roundKind (ell p q) P.shape r)
          (kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r)) :=
  Bizook.Capstone.S04.target P cs b ca ca2

/-- every ledger satisfying the frozen declaration `V02.decl` -/
example (κ : Ledger F p) (h : V02.decl P ca ca2 κ) : G06R2.S04.Target P cs b κ ca ca2 :=
  Bizook.Capstone.S04.target_of_decl P cs b κ ca ca2 h

/-- the integrated producer V02a -/
example : G06R2.S04.Target P cs b (V02a.declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.S04.target_v02a P cs b ca ca2

/-- every ledger dominating the proved column on rounds `1 … k` -/
example (κ : Ledger F p)
    (hdom : ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    G06R2.S04.Target P cs b κ ca ca2 :=
  Bizook.Capstone.S04.target_of_dom P cs b κ ca ca2 hdom

/-- the proved (case-split) column, every round -/
example :
    CodeHyps b P.shape ca ca2 → ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      LeafCert P cs b x (roundKind (ell p q) P.shape r)
        (kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r)) :=
  Bizook.Capstone.S04.target_caseSplit P cs b ca ca2

/-- the frozen `V02.just` (and its body by hand) -/
example : V02.just P cs ca ca2 := Bizook.Capstone.S04.just P cs ca ca2
example :
    CodeHyps P.code P.shape ca ca2 → ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      LeafCert P cs P.code x (roundKind (ell p q) P.shape r)
        (kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r)) :=
  Bizook.Capstone.S04.just P cs ca ca2

/-- the frozen target is the conjunction of the two integrated halves at the same slot -/
example : (CodeHyps b P.shape ca ca2 → G06R2.S02.Target P cs b (declaredLedger ca ca2 q P.shape)) ∧
    G06R2.S03.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  ⟨fun _ => Bizook.Capstone.S02.target P cs b ca ca2, Bizook.Capstone.S03.target P cs b ca ca2⟩

/-! ### 2. Glue along I02's partition; per-round certificates -/

example (κ : Ledger F p) :
    G06R2.S04.Target P cs b κ ca ca2 ↔
      ((CodeHyps b P.shape ca ca2 → G06R2.S02.Target P cs b κ) ∧ G06R2.S03.Target P cs b κ ca ca2) :=
  Bizook.Capstone.S04.target_iff_halves P cs b κ ca ca2

/-- the frozen I02 partition is what the glue uses -/
example : I02.partition (ell p q) P.shape := Bizook.Capstone.I02.partition_all _ _

example (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ roundsOf p q P.shape) :
    (r = 1 ∧ roundKind (ell p q) P.shape r =
        .commitW1 (P.shape.level0.n * P.shape.level0.m) (ell p q)) ∨
    (r = 2 ∧ roundKind (ell p q) P.shape r = .maskSum) ∨
    (∃ j, 1 ≤ j ∧ j ≤ ell p q ∧ r = j + 2 ∧ roundKind (ell p q) P.shape r = .front j) ∨
    (r = ell p q + 3 ∧ roundKind (ell p q) P.shape r = .commitW2 P.shape.n2) ∨
    (r = ell p q + 4 ∧ roundKind (ell p q) P.shape r = .gadget) ∨
    (∃ s j, s < P.shape.S ∧ 1 ≤ j ∧ j ≤ (P.shape.levelAt s).μ ∧ r = foldIdx (ell p q) P.shape s j ∧
        roundKind (ell p q) P.shape r = .fold s j) ∨
    (∃ s, s + 1 < P.shape.S ∧ r = switchIdx (ell p q) P.shape s ∧
        roundKind (ell p q) P.shape r =
          .switch s ((P.shape.levelAt (s + 1)).n * (P.shape.levelAt (s + 1)).m)
            (P.shape.levelAt s).t (P.shape.levelAt s).n) ∨
    (r = blindIdx (ell p q) P.shape ∧
        roundKind (ell p q) P.shape r = .blinders (P.shape.last.n + P.shape.n2 + 1)) ∨
    (r = termIdx (ell p q) P.shape ∧
        roundKind (ell p q) P.shape r =
          .terminal (P.shape.NS + P.shape.K2) P.shape.last.t P.shape.last.n P.shape.aux.t2
            P.shape.aux.n2) :=
  Bizook.Capstone.S04.round_cases P h1 h2

example (hC : CodeHyps b P.shape ca ca2) (x : Fin p → F) (r : ℕ) (h1 : 1 ≤ r)
    (h2 : r ≤ roundsOf p q P.shape) :
    LeafCert P cs b x (roundKind (ell p q) P.shape r) (declaredLedger ca ca2 q P.shape r x) :=
  Bizook.Capstone.S04.leafCert_declared P cs b ca ca2 hC x h1 h2

/-- slot control (generic): under `CodeHyps` the zero ledger fails -/
example (hC : CodeHyps b P.shape ca ca2) :
    ¬ G06R2.S04.Target P cs b (fun _ _ => 0) ca ca2 :=
  Bizook.Capstone.S04.not_target_zero P cs b ca ca2 hC

end Frozen

/-! ### 3. Non-vacuity on the RS instance; the ledger slot is load-bearing -/

section RSInstance
open Bizook.Capstone

/-- EVIDENCE ONLY (not a producer; same assembly as evidence/S03/FrozenCheck.lean): `CodeHyps`
holds for every RS bundle, from the integrated C01 (INJ), C02 (U), C03 (CA, both G-4 modes),
C08 (PAD) and F04 (O1). The named producer of this statement is `RS.discharge` (H04/C10). -/
private theorem codeHyps_rs {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (mode : G4Mode) (P : RSParams F p q) :
    CodeHyps (rsFam P.field.β) P.shape (caOf mode) P.shape.aux.n2 := by
  have hN := F04.rs_normalizers P
  obtain ⟨hca, hlast, haux⟩ := C03.caHyps_rsParams mode P
  have hU := C02.uHyps_rsParams P
  have hPad := C08.rsParams_padHyps P
  exact ⟨fun l hl => ⟨C01.level_inj _ hN (P.rsLevels l hl), hU.1 l hl, hPad.1 l hl, hca l hl⟩,
    hlast, C01.aux_inj _ hN P.rsAux, hU.2, hPad.2, haux⟩

/-- every RS bundle, every G-4 mode: every round `1 … k` certified UNCONDITIONALLY at the declared
ledger -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} (mode : G4Mode)
    (P : RSParams F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      LeafCert P.toParams cs (rsFam P.field.β) x (roundKind (ell p q) P.shape r)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape r x) :=
  S04.target P.toParams cs (rsFam P.field.β) (caOf mode) P.shape.aux.n2 (codeHyps_rs mode P)

/-- GF(2^8), the two-level folding bundle `F04.rsParamsS2` (rounds 1 … 10: τ, ε, α_1, λ, η, fold,
switch, fold, γ, terminal) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    ∀ x r, 1 ≤ r → r ≤ roundsOf 1 1 shapeS2 →
      LeafCert F04.rsParamsS2.toParams cs (rsFam F04.rsParamsS2.field.β) x (roundKind (ell 1 1) shapeS2 r)
        (declaredLedger (caOf .factor1) shapeS2.aux.n2 1 shapeS2 r x) :=
  S04.target F04.rsParamsS2.toParams cs _ _ _ (codeHyps_rs .factor1 F04.rsParamsS2)

/-- GF(2^128), the same shape, column-union G-4 mode -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _
example (cs : Bizook.Capstone.Generic.ConstraintSystem Field128 1 1) :
    ∀ x r, 1 ≤ r → r ≤ roundsOf 1 1 shapeS2 →
      LeafCert F04.rsParamsS2_128.toParams cs (rsFam F04.rsParamsS2_128.field.β) x
        (roundKind (ell 1 1) shapeS2 r) (declaredLedger (caOf .columnUnion) shapeS2.aux.n2 1 shapeS2 r x) :=
  S04.target F04.rsParamsS2_128.toParams cs _ _ _ (codeHyps_rs .columnUnion F04.rsParamsS2_128)

/-- **the slot is load-bearing**: with `κ ≡ 0` the frozen `S04.Target` is FALSE on the GF(2^8) RS
bundle (its `CodeHyps` premise holds; the λ row at round `ℓ+3 = 4` fails at value 0) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    ¬ G06R2.S04.Target F04.rsParamsS2.toParams cs (rsFam F04.rsParamsS2.field.β) (fun _ _ => 0)
      (caOf .factor1) shapeS2.aux.n2 :=
  S04.not_target_zero _ cs _ _ _ (codeHyps_rs .factor1 F04.rsParamsS2)

/-- hence the universally-quantified-κ READING of the frozen statement is FALSE (κ is the V02.decl
slot, not a free universal) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    ¬ ∀ κ : Ledger GF8 1, G06R2.S04.Target F04.rsParamsS2.toParams cs (rsFam F04.rsParamsS2.field.β) κ
      (caOf .factor1) shapeS2.aux.n2 :=
  fun h => S04.not_target_zero _ cs _ _ _ (codeHyps_rs .factor1 F04.rsParamsS2) (h _)

end RSInstance
