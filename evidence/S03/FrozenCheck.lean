import Bizook.Capstone.Work.S03
import Bizook.Capstone.Work.C01
import Bizook.Capstone.Work.C02
import Bizook.Capstone.Work.C03
import Bizook.Capstone.Work.C08

/-! S03 frozen check (TargetsRev2 rev 6, sha 2c5ab69d…). Each `example` restates a FROZEN type and
closes it with a delivered S03 theorem:

1. `G06R2.S03.Target` at the ledger SLOT's producer (`V02.decl` / `V02a.declaredLedger`, the
   ledger `H00`/`H04` hard-code), for every `κ` satisfying `V02.decl`, for every dominating `κ`,
   and at the proved (case-split) column; the S03.Target body unfolded BY HAND.
2. The six S03 `LeafCert` rows (λ, η, fold, switch, γ, terminal) unfolded BY HAND from the frozen
   `LeafCert` arms (same `open Classical in` scoping), at the proved values.
3. The per-stage families at their frozen round indices (`ℓ+3`, `ℓ+4`, `foldIdx`, `switchIdx`,
   `blindIdx`, `termIdx`).
4. Non-vacuity: for EVERY RS bundle the premise `CodeHyps` is inhabited (assembled here from the
   integrated C01/C02/C03/C08 + F04; the named producer is `RS.discharge`, owner H04/C10), so the
   S03 rows hold unconditionally there (GF(2^8) and GF(2^128) instances); and the slot is
   load-bearing: `S03.Target` at `κ ≡ 0` is FALSE on the GF(2^8) RS bundle. -/

open IOPContract Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) (b : CodeFam F)
  (ca : CACounts) (ca2 : ℕ)

/-! ### 1. The frozen target at the slot producers -/

/-- **frozen `S03.Target` at the declared ledger** (V02.decl slot) -/
example : G06R2.S03.Target P cs b (declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.S03.target P cs b ca ca2

/-- the frozen `S03.Target` body, by hand -/
example :
    CodeHyps b P.shape ca ca2 →
      ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape →
        LeafCert P cs b x (roundKind (ell p q) P.shape r) (declaredLedger ca ca2 q P.shape r x) :=
  Bizook.Capstone.S03.target P cs b ca ca2

/-- every ledger satisfying the frozen declaration `V02.decl` -/
example (κ : Ledger F p) (h : V02.decl P ca ca2 κ) : G06R2.S03.Target P cs b κ ca ca2 :=
  Bizook.Capstone.S03.target_of_decl P cs b κ ca ca2 h

/-- the integrated producer V02a -/
example : G06R2.S03.Target P cs b (V02a.declaredLedger ca ca2 q P.shape) ca ca2 :=
  Bizook.Capstone.S03.target_v02a P cs b ca ca2

/-- every ledger dominating the proved column on rounds `ℓ+3 … k` -/
example (κ : Ledger F p)
    (hdom : ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape →
      kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r) ≤ κ r x) :
    G06R2.S03.Target P cs b κ ca ca2 :=
  Bizook.Capstone.S03.target_of_dom P cs b κ ca ca2 hdom

/-- the proved (case-split) column: the S03 half of the frozen `V02.just` body -/
example :
    CodeHyps b P.shape ca ca2 → ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape →
      LeafCert P cs b x (roundKind (ell p q) P.shape r)
        (kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r)) :=
  Bizook.Capstone.S03.target_caseSplit P cs b ca ca2

/-- V02.dom holds at every admissible shape (declared ≥ proved, every kind) -/
example : V02.dom ca ca2 P.shape (ell p q) (Fintype.card F) :=
  Bizook.Capstone.S03.caseSplit_le_profile P ca ca2

/-! ### 2. The six S03 rows, frozen `LeafCert` arms unfolded by hand -/

variable (x : Fin p → F)

open Classical in
/-- λ (`commitW2`) -/
example (c : ℕ) :
    ∀ (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
      (aux : F × F × F × F), pub.x = x →
      Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B) (rowTable cs pub.x w .C)
        M pub.α ≠ pub.R →
        prob (fun L : F => decide (PhiLam cs { pub with lam := L } w M aux = 0)) ≤
          2 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.S03.leaf_lam P cs b x c le_rfl

open Classical in
/-- η (`gadget`) -/
example :
    ∀ (pub : FrontPub F p (ell p q)) (f1 : Fin P.shape.level0.m → Fin P.shape.level0.K → F)
      (f2 : Fin P.shape.K2 → F), pub.x = x →
      PhiLam cs pub (wpart P.shape.level0 q f1) (frontMaskOf P.shape.level0 q (ell p q) f1)
          (auxOf P.shape f2) ≠ 0 →
        prob (fun E : F => decide (
          (∑ c, ∑ i, f1 c i * sigma1 cs { pub with η := E } P.shape.level0 c i) +
            (∑ i, f2 i * sigma2Init { pub with η := E } P.shape i) = muBatch cs { pub with η := E })) ≤
          2 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.S03.leaf_eta P cs b x le_rfl

open Classical in
/-- fold `(s, j)` -/
example (hC : CodeHyps b P.shape ca ca2) (s j : ℕ) :
    ∀ (hs : s < P.shape.levels.length),
      let l := P.shape.levels.get ⟨s, hs⟩
      1 ≤ j → j ≤ l.μ →
      ∀ (O : Fin l.n → Fin (2 ^ (l.μ - j + 1)) → F) (k : Fin (2 ^ (l.μ - j + 1)) → Fin l.K → F)
        (M : Fin (2 * l.μ) → F) (θs : List F) (c' run : F) (msg : FoldMsg F), θs.length = j - 1 →
        ¬ DClaim b l (j - 1) (l.μ - j + 1) O k M θs c' run →
          prob (fun θ : F => decide (DClaim b l j (l.μ - j) (fun y => foldCols θ (O y)) (foldCols θ k) M
            (θs ++ [θ]) c' (foldStep run msg θ))) ≤
            ((max (ca (P.shape.levelAt s) (2 ^ ((P.shape.levelAt s).μ - j))) 2 : ℕ) : ℚ) /
              (Fintype.card F : ℚ) :=
  Bizook.Capstone.S03.leaf_fold P cs b ca ca2 x hC s j le_rfl

open Classical in
/-- switch `s → s+1` -/
example (hC : CodeHyps b P.shape ca ca2) (s c t : ℕ) (n : ℕ+) :
    ∀ (h : s + 1 < P.shape.levels.length),
      let l := P.shape.levels.get ⟨s, Nat.lt_of_succ_lt h⟩
      let l' := P.shape.levels.get ⟨s + 1, h⟩
      ∀ (Onext : Fin l'.n → Fin l'.m → F) (Fs : Fin l.n → F) (k' : Fin l.K → F) (c run : F),
        ¬ StageEnd b l Fs k' c run →
          prob (fun ω : QueryTuple l.t l.n × (Fin l.t → F) =>
            decide (SwitchAfter b l l' Onext k' c run Fs ω.1 ω.2)) ≤
            ((agreeA (P.shape.levelAt s).n (P.shape.levelAt s).rad : ℚ) / ((P.shape.levelAt s).n : ℕ)) ^
              (P.shape.levelAt s).t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) :=
  Bizook.Capstone.S03.leaf_switch P cs b ca ca2 x hC s c t n le_rfl

open Classical in
/-- γ (`blinders`) -/
example (hC : CodeHyps b P.shape ca ca2) (c : ℕ) :
    ∀ (Ga Fw : Fin P.shape.last.n → F) (G2 W2 : Fin P.shape.aux.n2 → F)
      (k' : Fin P.shape.last.K → F) (σ2 : Fin P.shape.K2 → F) (μ' run : F),
      ¬ GammaPre b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2 Fw W2 k' σ2 run →
        prob (fun γ : F => decide (CGamma b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2
          Ga Fw G2 W2 k' σ2 μ' γ run)) ≤
          ((max (max (ca P.shape.last 1) ca2) 1 : ℕ) : ℚ) / (Fintype.card F : ℚ) :=
  Bizook.Capstone.S03.leaf_gamma P cs b ca ca2 x hC c le_rfl

open Classical in
/-- terminal -/
example (c t : ℕ) (n : ℕ+) (t2 : ℕ) (n2 : ℕ+) :
    ∀ (Ga Fw : Fin P.shape.last.n → F) (G2 W2 : Fin P.shape.aux.n2 → F)
      (k' : Fin P.shape.last.K → F) (σ2 : Fin P.shape.K2 → F) (μ' γ run : F) (ua : Fin P.shape.last.K → F)
      (u2 : Fin P.shape.K2 → F),
      ¬ CGamma b P.shape.last P.shape.aux.n2 P.shape.K2 P.shape.aux.rad2 Ga Fw G2 W2 k' σ2 μ' γ run →
        prob (fun ω : QueryTuple P.shape.last.t P.shape.last.n × QueryTuple P.shape.aux.t2 P.shape.aux.n2 =>
          decide (TermChecks b P.shape.last P.shape.aux.n2 P.shape.K2 Ga Fw G2 W2 k' σ2 μ' γ run ua u2
            ω.1 ω.2)) ≤
          max (((agreeA P.shape.last.n P.shape.last.rad : ℚ) / (P.shape.last.n : ℕ)) ^ P.shape.last.t)
            (((agreeA P.shape.aux.n2 P.shape.aux.rad2 : ℚ) / (P.shape.aux.n2 : ℕ)) ^ P.shape.aux.t2) :=
  Bizook.Capstone.S03.leaf_term P cs b x c t n t2 n2 le_rfl

/-! ### 3. Per-stage families at the frozen round indices (G06.md §9) -/

example : LeafCert P cs b x (roundKind (ell p q) P.shape (ell p q + 3)) (2 / (Fintype.card F : ℚ)) :=
  Bizook.Capstone.S03.cert_lam P cs b x
example : LeafCert P cs b x (roundKind (ell p q) P.shape (ell p q + 4)) (2 / (Fintype.card F : ℚ)) :=
  Bizook.Capstone.S03.cert_eta P cs b x
example (hC : CodeHyps b P.shape ca ca2) (s j : ℕ) (hs : s < P.shape.S) (h1 : 1 ≤ j)
    (h2 : j ≤ (P.shape.levelAt s).μ) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (foldIdx (ell p q) P.shape s j))
      (declaredLedger ca ca2 q P.shape (foldIdx (ell p q) P.shape s j) x) :=
  Bizook.Capstone.S03.cert_fold_declared P cs b ca ca2 x hC s j hs h1 h2
example (hC : CodeHyps b P.shape ca ca2) (s : ℕ) (hs : s + 1 < P.shape.S) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (switchIdx (ell p q) P.shape s))
      (declaredLedger ca ca2 q P.shape (switchIdx (ell p q) P.shape s) x) :=
  Bizook.Capstone.S03.cert_switch_declared P cs b ca ca2 x hC s hs
example (hC : CodeHyps b P.shape ca ca2) :
    LeafCert P cs b x (roundKind (ell p q) P.shape (blindIdx (ell p q) P.shape))
      (declaredLedger ca ca2 q P.shape (blindIdx (ell p q) P.shape) x) :=
  Bizook.Capstone.S03.cert_gamma_declared P cs b ca ca2 x hC
example :
    LeafCert P cs b x (roundKind (ell p q) P.shape (termIdx (ell p q) P.shape))
      (declaredLedger ca ca2 q P.shape (termIdx (ell p q) P.shape) x) :=
  Bizook.Capstone.S03.cert_term_declared P cs b ca ca2 x

/-- round coverage: no S02 kind in `ℓ+3 … k` -/
example (r : ℕ) (h1 : ell p q + 3 ≤ r) (h2 : r ≤ roundsOf p q P.shape) :
    ¬ Bizook.Capstone.S03.IsFrontKind (roundKind (ell p q) P.shape r) :=
  Bizook.Capstone.S03.roundKind_not_front P h1 h2

end Frozen

/-! ### 4. Non-vacuity on the RS instance; the ledger slot is load-bearing -/

section RSInstance
open Bizook.Capstone

/-- EVIDENCE ONLY (not a producer): `CodeHyps` holds for every RS bundle, assembled from the
integrated C01 (INJ), C02 (U), C03 (CA, both G-4 modes), C08 (PAD) and F04 (O1). The named producer
of this statement is `RS.discharge` (H04/C10). -/
private theorem codeHyps_rs {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (mode : G4Mode) (P : RSParams F p q) :
    CodeHyps (rsFam P.field.β) P.shape (caOf mode) P.shape.aux.n2 := by
  have hN := F04.rs_normalizers P
  obtain ⟨hca, hlast, haux⟩ := C03.caHyps_rsParams mode P
  have hU := C02.uHyps_rsParams P
  have hPad := C08.rsParams_padHyps P
  exact ⟨fun l hl => ⟨C01.level_inj _ hN (P.rsLevels l hl), hU.1 l hl, hPad.1 l hl, hca l hl⟩,
    hlast, C01.aux_inj _ hN P.rsAux, hU.2, hPad.2, haux⟩

/-- every RS bundle, every G-4 mode: the S03 rows hold UNCONDITIONALLY at the declared ledger -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ} (mode : G4Mode)
    (P : RSParams F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q) :
    ∀ x r, ell p q + 3 ≤ r → r ≤ roundsOf p q P.shape →
      LeafCert P.toParams cs (rsFam P.field.β) x (roundKind (ell p q) P.shape r)
        (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape r x) :=
  S03.target P.toParams cs (rsFam P.field.β) (caOf mode) P.shape.aux.n2 (codeHyps_rs mode P)

/-- GF(2^8), the two-level folding bundle `F04.rsParamsS2` (rounds 4 … 10: λ, η, fold, switch, fold,
γ, terminal) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) :
    ∀ x r, ell 1 1 + 3 ≤ r → r ≤ roundsOf 1 1 shapeS2 →
      LeafCert F04.rsParamsS2.toParams cs (rsFam F04.rsParamsS2.field.β) x (roundKind (ell 1 1) shapeS2 r)
        (declaredLedger (caOf .factor1) shapeS2.aux.n2 1 shapeS2 r x) :=
  S03.target F04.rsParamsS2.toParams cs _ _ _ (codeHyps_rs .factor1 F04.rsParamsS2)

/-- GF(2^128), the same shape, column-union G-4 mode -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _
example (cs : Bizook.Capstone.Generic.ConstraintSystem Field128 1 1) :
    ∀ x r, ell 1 1 + 3 ≤ r → r ≤ roundsOf 1 1 shapeS2 →
      LeafCert F04.rsParamsS2_128.toParams cs (rsFam F04.rsParamsS2_128.field.β) x
        (roundKind (ell 1 1) shapeS2 r) (declaredLedger (caOf .columnUnion) shapeS2.aux.n2 1 shapeS2 r x) :=
  S03.target F04.rsParamsS2_128.toParams cs _ _ _ (codeHyps_rs .columnUnion F04.rsParamsS2_128)

/-- **the slot is load-bearing**: with `κ ≡ 0` the frozen `S03.Target` is FALSE on the GF(2^8) RS
bundle (its `CodeHyps` premise holds and the λ row at round `ℓ+3 = 4` fails at value 0) -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) (x : Fin 1 → GF8) :
    ¬ G06R2.S03.Target F04.rsParamsS2.toParams cs (rsFam F04.rsParamsS2.field.β) (fun _ _ => 0)
      (caOf .factor1) shapeS2.aux.n2 := by
  intro h
  have h4 := h (codeHyps_rs .factor1 F04.rsParamsS2) x (ell 1 1 + 3) le_rfl
    (by show ell 1 1 + 3 ≤ roundsOf 1 1 shapeS2; rw [rounds_shapeS2, ell_one_one]; omega)
  rw [I02.roundKind_commitW2] at h4
  exact S03.lam_row_zero_false _ cs _ x _ h4

end RSInstance
