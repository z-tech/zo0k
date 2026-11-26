import Zook.Char2.Capstone.Work.C02
import Zook.Char2.Capstone.Work.I00
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving

/-!
# C03 — the frozen correlated-agreement (CA) bound for the RS instance

Frozen target (read-only, `Zook.Char2/Capstone/TargetsRev2.lean` rev 3, namespace `G06R2.RS`):

```
def C03 [CharP F 2] (β : ℕ → F) (e : ℕ) (mode : G4Mode) : Prop :=
  Normalizers β e →
    (∀ l, RSLevel e l → ∀ w, 1 ≤ w → (levelCode (rsFam β) l).CA w (caCount mode l.n w)) ∧
    (∀ sh : Shape, RSAux e sh → (auxCode (rsFam β) sh).CA 1 sh.aux.n2)
```
(`@G06R2.RS.C03 : {F} → [Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] →
(ℕ → F) → ℕ → G4Mode → Prop`.)

The frozen `CA w e` (InterfacesRev2 §4) is ROW-counted with ONE common agreement set: if the pair
`(u0, u1)` of `n × w` words is not `JointlyClose` (no single row set of size `≥ n − rad` on which
both words, in every column, agree with interleaved codewords), then at most `e` seeds `θ ∈ F`
(zero included) make `u0 + θ·u1` within `rad` rows of the `w`-interleaved code.

Route (factor 1, ArkLib `51a35e41`; no new assumption):
* far pair + close line word ⇒ ArkLib `IsMCA` event for the affine line on the `w`-interleaved
  RS code (`isMCA_of_far_of_close`);
* `Pr ≤ mcaError` (`prEvent_mono` + `le_iSup`) `= mcaError` of the base code
  (`ProximityGap.mcaError_interleaved_eq`, `0 < w`) `≤ n/|F|`
  (`ProximityGap.rs_mcaError_le_of_le_relUDR`, `0 < δ ≤ relUDR`);
* `ℝ≥0∞ → ℚ` through I00 (`prEvent_le_coe_iff_seedProb_le`), then `ℚ → ℕ` (count `≤ n`).

The four T2 bridges of `evidence/G03_proximity/PROXIMITY.md`:
* (i)  event ↔ supremum: `isMCA_of_far_of_close`, `prEvent_lineClose_le` (`le_iSup`);
* (ii) code identification: C01 `range_levelCode` / `range_auxCode`, consumed by
  `encI_mem_interleaved` / `exists_encI_of_mem_interleaved` (row-wise interleaving =
  ArkLib `moduleInterleavedCode`, membership column-by-column);
* (iii) `ℝ≥0∞ → ℚ` via I00 (`seedProb_lineClose_le`), contract `prob` (`prob_lineClose_le`);
* (iv) relUDR: `relRad_le_relUDR` (ArkLib `ReedSolomon.dist_eq_of_le`, `2·rad + K ≤ n`), the
  radius cast `relRad = rad/n` and its agreement with the shape's rational `δ` (`relRad_coe`,
  `card_ge_iff`).

`SampleableType F` is only used inside proofs (`SampleableType.ofFintype F`, i.e. `ofEquiv` of
`Fintype.equivFin`); no exported statement except `prEvent_lineClose_le` mentions it, and that one
holds for every instance. `columnUnion` (`w·n`) is implied by factor 1 (`le_caCount`).
-/

open Zook.Char2.Bsm2
open CoreDefinitions ProximityGap LinearCode Code
open scoped BigOperators NNReal ENNReal

namespace Zook.Char2.Capstone.C03

/-! ## 1. Radius and agreement-set bookkeeping (bridge iv) -/

section Radius
variable {F : Type}

/-- ArkLib's relative radius for a row radius: `δ = rad / n` in `ℝ≥0`. -/
noncomputable def relRad (L : LevelCode F) : ℝ≥0 := (L.rad : ℝ≥0) / ((L.n : ℕ) : ℝ≥0)

/-- `relRad` is the real cast of the rational `rad / n` (the shape's `δ`, `LevelShape.δ`). -/
theorem relRad_coe (L : LevelCode F) :
    ((relRad L : ℝ≥0) : ℝ) = (((L.rad : ℚ) / ((L.n : ℕ) : ℚ) : ℚ) : ℝ) := by
  unfold relRad
  push_cast
  rfl

/-- for a level code, `relRad` is the cast of `LevelShape.δ` -/
theorem relRad_levelCode (C : CodeFam F) (l : LevelShape) :
    ((relRad (levelCode C l) : ℝ≥0) : ℝ) = ((l.δ : ℚ) : ℝ) := by
  rw [relRad_coe]
  rfl

/-- for the aux code `W2`, `relRad` is the cast of `Shape.δ2` -/
theorem relRad_auxCode (C : CodeFam F) (sh : Shape) :
    ((relRad (auxCode C sh) : ℝ≥0) : ℝ) = ((sh.δ2 : ℚ) : ℝ) := by
  rw [relRad_coe]
  rfl

theorem relRad_pos (L : LevelCode F) (h : 0 < L.rad) : 0 < relRad L := by
  unfold relRad
  have hn : (0 : ℝ≥0) < ((L.n : ℕ) : ℝ≥0) := by exact_mod_cast L.n.pos
  exact div_pos (by exact_mod_cast h) hn

/-- ArkLib's size condition `|T| ≥ n(1 − δ)` at `δ = rad/n` is the row count `n ≤ |T| + rad`. -/
theorem card_ge_iff (L : LevelCode F) (T : Finset (Fin L.n)) :
    ((T.card : ℝ) ≥ (Fintype.card (Fin L.n) : ℝ) * (1 - ((relRad L : ℝ≥0) : ℝ))) ↔
      (L.n : ℕ) ≤ T.card + L.rad := by
  have hn : (0 : ℝ) < ((L.n : ℕ) : ℝ) := by exact_mod_cast L.n.pos
  rw [Fintype.card_fin, relRad, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, mul_sub,
    mul_one, mul_div_cancel₀ _ hn.ne', ge_iff_le, sub_le_iff_le_add]
  exact_mod_cast Iff.rfl

end Radius

section Agree
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- rows on which the interleaved codeword `encI v` agrees with `y` in every column -/
def agreeSet (L : LevelCode F) (w : ℕ) (v : Fin w → Fin L.K → F) (y : Fin L.n → Fin w → F) :
    Finset (Fin L.n) :=
  Finset.univ.filter fun x => ∀ c, L.encI w v x c = y x c

omit [Fintype F] in
/-- agreement rows + disagreement rows = `n` -/
theorem card_agreeSet_add (L : LevelCode F) (w : ℕ) (v : Fin w → Fin L.K → F)
    (y : Fin L.n → Fin w → F) :
    (agreeSet L w v y).card + disagreeRows (L.encI w v) y = L.n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin L.n))) (fun x => ∀ c, L.encI w v x c = y x c)
  have hneg : (Finset.univ.filter fun x : Fin L.n => ¬ ∀ c, L.encI w v x c = y x c) =
      Finset.univ.filter fun x => ∃ c, L.encI w v x c ≠ y x c := by
    ext x
    simp [not_forall]
  rw [hneg, Finset.card_univ, Fintype.card_fin] at h
  exact h

omit [Fintype F] in
/-- `Close` (row radius) gives an agreement set of size `≥ n − rad` -/
theorem le_card_agreeSet_add (L : LevelCode F) (w : ℕ) (v : Fin w → Fin L.K → F)
    (y : Fin L.n → Fin w → F) (h : L.Close w v y) :
    (L.n : ℕ) ≤ (agreeSet L w v y).card + L.rad := by
  have := card_agreeSet_add L w v y
  unfold LevelCode.Close at h
  omega

end Agree

/-! ## 2. Code identification on the interleaved code (bridge ii) -/

section Interleaved
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- the `w`-interleaved ArkLib RS code on the level domain (row-wise: each column a codeword) -/
noncomputable abbrev rsInter (L : LevelCode F) (α : Fin L.n ↪ F) (w : ℕ) :
    ModuleCode (Fin L.n) F (InterleavedSymbol F (Fin w)) :=
  (ReedSolomon.code α L.K : ModuleCode (Fin L.n) F F) ^⋈ (Fin w)

omit [Fintype F] [DecidableEq F] in
/-- membership of a projected word in a projected module code, as agreement on `T` -/
theorem mem_projected_iff {ι A : Type} [AddCommMonoid A] [Module F A] (MC : ModuleCode ι F A)
    (T : Finset ι) (y : ι → A) :
    projectedWord y T ∈ projectedCodeSubmod MC T ↔ ∃ c ∈ MC, ∀ t ∈ T, c t = y t := by
  unfold projectedCodeSubmod
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, heq⟩
    exact ⟨c, hc, fun t ht => congrFun heq ⟨t, ht⟩⟩
  · rintro ⟨c, hc, heq⟩
    exact ⟨c, hc, funext fun t => heq t.1 t.2⟩

omit [Fintype F] [DecidableEq F] in
/-- (ii, ⊆) with the range identified, every interleaved encoding is an interleaved codeword -/
theorem encI_mem_interleaved (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (w : ℕ) (v : Fin w → Fin L.K → F) :
    (L.encI w v : Fin L.n → InterleavedSymbol F (Fin w)) ∈ rsInter L α w := by
  intro k
  have hk : L.enc (v k) ∈ Set.range L.enc := ⟨v k, rfl⟩
  rw [hrange] at hk
  exact hk

omit [Fintype F] [DecidableEq F] in
/-- (ii, ⊇) every interleaved codeword is an interleaved encoding -/
theorem exists_encI_of_mem_interleaved (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (w : ℕ) (V : Fin L.n → InterleavedSymbol F (Fin w)) (hV : V ∈ rsInter L α w) :
    ∃ v : Fin w → Fin L.K → F, L.encI w v = V := by
  have hcol : ∀ k : Fin w, ∃ c : Fin L.K → F, L.enc c = fun x => V x k := by
    intro k
    have hk : (fun x => V x k) ∈
        ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)) := hV k
    rw [← hrange] at hk
    exact hk
  choose v hv using hcol
  refine ⟨v, funext fun x => funext fun k => ?_⟩
  exact congrFun (hv k) x

end Interleaved

/-! ## 3. Far pair + close line word ⇒ ArkLib MCA event (bridge i, pointwise) -/

section Event
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Pointwise inclusion.** If `(u0, u1)` is not `JointlyClose` (frozen, one common row set for
both words and all columns) and the line word `u0 + θ·u1` is within `rad` rows of the interleaved
code, then `θ` is in ArkLib's MCA event for the affine line on the `w`-interleaved RS code at
`δ = rad/n`. -/
theorem isMCA_of_far_of_close (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (w : ℕ) (u0 u1 : Fin L.n → Fin w → F) (hfar : ¬ L.JointlyClose w u0 u1) (θ : F)
    (hθ : ∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c)) :
    IsMCA (AffineLineGenerator F) (rsInter L α w) θ
      (![u0, u1] : Fin 2 → Fin L.n → InterleavedSymbol F (Fin w)) ((relRad L : ℝ≥0) : ℝ) := by
  obtain ⟨v, hv⟩ := hθ
  set T := agreeSet L w v (fun x c => u0 x c + θ * u1 x c) with hTdef
  have hT : (L.n : ℕ) ≤ T.card + L.rad := le_card_agreeSet_add L w v _ hv
  refine ⟨T, (card_ge_iff L T).2 hT, ?_, ?_⟩
  · show projectedWord (fun k => ∑ j, AffineLineGenerator F θ j •
        (![u0, u1] : Fin 2 → Fin L.n → InterleavedSymbol F (Fin w)) j k) T ∈
      projectedCodeSubmod (rsInter L α w) T
    rw [mem_projected_iff]
    refine ⟨L.encI w v, encI_mem_interleaved L α hrange w v, fun t ht => ?_⟩
    have ht' := (Finset.mem_filter.1 ht).2
    funext c
    rw [ht' c]
    simp [Fin.sum_univ_two]
  · by_contra hall
    have hall' : ∀ j, projectedWord
        ((![u0, u1] : Fin 2 → Fin L.n → InterleavedSymbol F (Fin w)) j) T ∈
          projectedCodeSubmod (rsInter L α w) T :=
      fun j => not_not.1 (not_exists.1 hall j)
    apply hfar
    obtain ⟨V0, hV0, hT0⟩ := (mem_projected_iff _ T _).1 (hall' 0)
    obtain ⟨V1, hV1, hT1⟩ := (mem_projected_iff _ T _).1 (hall' 1)
    obtain ⟨v0, rfl⟩ := exists_encI_of_mem_interleaved L α hrange w V0 hV0
    obtain ⟨v1, rfl⟩ := exists_encI_of_mem_interleaved L α hrange w V1 hV1
    refine ⟨v0, v1, ?_⟩
    have hsub : (Finset.univ.filter fun x => ∃ c, L.encI w v0 x c ≠ u0 x c ∨
        L.encI w v1 x c ≠ u1 x c) ⊆ Finset.univ \ T := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hxT
      obtain ⟨c, hc⟩ := hx
      have h0 := congrFun (hT0 x hxT) c
      have h1 := congrFun (hT1 x hxT) c
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rcases hc with hc | hc
      · exact hc h0
      · exact hc h1
    calc _ ≤ (Finset.univ \ T).card := Finset.card_le_card hsub
      _ = (L.n : ℕ) - T.card := by rw [Finset.card_univ_sdiff, Fintype.card_fin]
      _ ≤ L.rad := by omega

end Event

/-! ## 4. relUDR (bridge iv) and the probability bound (bridges i, iii) -/

section Bound
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] in
/-- **Bridge (iv).** `2·rad + K ≤ n` puts `δ = rad/n` below ArkLib's relative unique-decoding
radius of `RS[α, K]` (distance `n − K + 1`, `ReedSolomon.dist_eq_of_le`; `0 < K`). -/
theorem relRad_le_relUDR (L : LevelCode F) (α : Fin L.n ↪ F) (hK : 0 < L.K)
    (hrad : 2 * L.rad + L.K ≤ L.n) :
    relRad L ≤ relativeUniqueDecodingRadius
      (((ReedSolomon.code α L.K : Submodule F (Fin L.n → F))) : Set (Fin L.n → F)) := by
  have : NeZero L.K := ⟨hK.ne'⟩
  have hd := ReedSolomon.dist_eq_of_le (α := α) (n := L.K)
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hd
  have hn : (0 : ℝ≥0) < ((L.n : ℕ) : ℝ≥0) := by exact_mod_cast L.n.pos
  unfold relativeUniqueDecodingRadius
  rw [hd, Fintype.card_fin]
  have hsub : ((((L.n : ℕ) - L.K + 1 : ℕ) : ℝ≥0) - 1) = (((L.n : ℕ) - L.K : ℕ) : ℝ≥0) := by
    push_cast
    simp
  rw [hsub, relRad, div_le_div_iff_of_pos_right hn, le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
  exact_mod_cast (by omega : L.rad * 2 ≤ (L.n : ℕ) - L.K)

/-- **Probability bound (bridge i).** For a non-jointly-close pair, the uniform seed `θ ∈ F`
(any `SampleableType` instance; zero included) makes the line word `rad`-close to the
`w`-interleaved code with probability `≤ n/|F|` — factor 1 for every width `w ≥ 1`. -/
theorem prEvent_lineClose_le [SampleableType F] (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (hrad0 : 0 < L.rad) (hrad : 2 * L.rad + L.K ≤ L.n) (hK : 0 < L.K) {w : ℕ} (hw : 1 ≤ w)
    (u0 u1 : Fin L.n → Fin w → F) (hfar : ¬ L.JointlyClose w u0 u1) :
    Pr{let θ ← $ᵗ F}[∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c)] ≤
      ((((L.n : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hδ0 := relRad_pos L hrad0
  have hδ := relRad_le_relUDR L α hK hrad
  calc Pr{let θ ← $ᵗ F}[∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c)]
      ≤ Pr{let θ ← $ᵗ F}[IsMCA (AffineLineGenerator F) (rsInter L α w) θ
          (![u0, u1] : Fin 2 → Fin L.n → InterleavedSymbol F (Fin w)) ((relRad L : ℝ≥0) : ℝ)] :=
        prEvent_mono ($ᵗ F) _ _ fun θ h => isMCA_of_far_of_close L α hrange w u0 u1 hfar θ h
    _ ≤ mcaError (AffineLineGenerator F) (rsInter L α w) ((relRad L : ℝ≥0) : ℝ) :=
        le_iSup (fun V => Pr{let θ ← $ᵗ F}[IsMCA (AffineLineGenerator F) (rsInter L α w) θ V
          ((relRad L : ℝ≥0) : ℝ)]) (![u0, u1] : Fin 2 → Fin L.n → InterleavedSymbol F (Fin w))
    _ = mcaError (AffineLineGenerator F) (ReedSolomon.code α L.K : ModuleCode (Fin L.n) F F)
          ((relRad L : ℝ≥0) : ℝ) :=
        mcaError_interleaved_eq _ w (relRad L) hw
    _ ≤ _ := by
        have h := rs_mcaError_le_of_le_relUDR (domain := α) (deg := L.K) hδ0 hδ
        rwa [Fintype.card_fin] at h

/-- **Bridge (iii), rational form** (no `SampleableType` in the statement): z-lean `seedProb` of
the close-line event is `≤ n/|F|`. -/
theorem seedProb_lineClose_le (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (hrad0 : 0 < L.rad) (hrad : 2 * L.rad + L.K ≤ L.n) (hK : 0 < L.K) {w : ℕ} (hw : 1 ≤ w)
    (u0 u1 : Fin L.n → Fin w → F) (hfar : ¬ L.JointlyClose w u0 u1) :
    LinearCodes.seedProb (fun θ : F => ∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c)) ≤
      ((L.n : ℕ) : ℚ) / Fintype.card F := by
  let _ : SampleableType F := SampleableType.ofFintype F
  have h := prEvent_lineClose_le L α hrange hrad0 hrad hK hw u0 u1 hfar
  rw [Zook.Char2.Capstone.I00.prEvent_le_coe_iff_seedProb_le] at h
  have h' : ((LinearCodes.seedProb (fun θ : F => ∃ v, L.Close w v
      (fun x c => u0 x c + θ * u1 x c)) : ℚ) : ℝ) ≤ ((((L.n : ℕ) : ℚ) / Fintype.card F : ℚ) : ℝ) := by
    simpa using h
  exact_mod_cast h'

/-- **Bridge (iii), contract form**: the contract `prob` over the seed space `F` (any
decidability instance) is `≤ n/|F|`. -/
theorem prob_lineClose_le (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (hrad0 : 0 < L.rad) (hrad : 2 * L.rad + L.K ≤ L.n) (hK : 0 < L.K) {w : ℕ} (hw : 1 ≤ w)
    (u0 u1 : Fin L.n → Fin w → F) (hfar : ¬ L.JointlyClose w u0 u1)
    [DecidablePred fun θ : F => ∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c)] :
    IOPContract.prob (fun θ : F => decide (∃ v, L.Close w v (fun x c => u0 x c + θ * u1 x c))) ≤
      ((L.n : ℕ) : ℚ) / Fintype.card F := by
  rw [← Zook.Char2.Capstone.I00.seedProb_eq_prob]
  exact seedProb_lineClose_le L α hrange hrad0 hrad hK hw u0 u1 hfar

/-- **Generic CA instance (factor 1).** Any record whose encoder image is ArkLib's
`ReedSolomon.code α K` on its `n` points, with `0 < rad`, `2·rad + K ≤ n`, `0 < K`, satisfies the
frozen `CA w n` at EVERY width `w ≥ 1`. -/
theorem ca_of_rs (L : LevelCode F) (α : Fin L.n ↪ F)
    (hrange : Set.range L.enc =
      ((ReedSolomon.code α L.K : Submodule F (Fin L.n → F)) : Set (Fin L.n → F)))
    (hrad0 : 0 < L.rad) (hrad : 2 * L.rad + L.K ≤ L.n) (hK : 0 < L.K) {w : ℕ} (hw : 1 ≤ w) :
    L.CA w L.n := by
  intro u0 u1 hfar
  have hq := seedProb_lineClose_le L α hrange hrad0 hrad hK hw u0 u1 hfar
  unfold LinearCodes.seedProb at hq
  have hF : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff_of_pos_right hF] at hq
  have hc := (Nat.cast_le (α := ℚ)).1 hq
  convert hc using 3

/-- `CA` is monotone in the count -/
theorem ca_mono (L : LevelCode F) {w e e' : ℕ} (h : L.CA w e) (hle : e ≤ e') : L.CA w e' :=
  fun u0 u1 hfar => (h u0 u1 hfar).trans hle

end Bound

/-! ## 5. The RS instance and the frozen target -/

/-- both G-4 modes dominate the factor-1 count at every width `w ≥ 1` -/
theorem le_caCount (mode : G06R2.G4Mode) (n : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    n ≤ G06R2.caCount mode n w := by
  cases mode with
  | factor1 => exact le_refl n
  | columnUnion => exact Nat.le_mul_of_pos_left n hw

section RS
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- **CA at every RS level, factor 1**: count `n` at every width `w ≥ 1` -/
theorem level_ca (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {l : LevelShape}
    (hl : RSLevel e l) {w : ℕ} (hw : 1 ≤ w) : (levelCode (rsFam β) l).CA w l.n := by
  have hK : 0 < l.K := by have := hl.2.2.2.2.2.2.1; unfold LevelShape.K; omega
  exact ca_of_rs (levelCode (rsFam β) l) (Zook.Char2.Capstone.C00.levelDomEmb β hN hl)
    (Zook.Char2.Capstone.C01.range_levelCode β hN hl) hl.2.2.2.1 hl.2.2.2.2.1 hK hw

/-- **CA at the aux code `W2`, factor 1**, at every width (the frozen target uses width 1) -/
theorem aux_ca (β : ℕ → F) {e : ℕ} (hN : G06R2.Normalizers β e) {sh : Shape}
    (ha : RSAux e sh) {w : ℕ} (hw : 1 ≤ w) : (auxCode (rsFam β) sh).CA w sh.aux.n2 := by
  have hK : 0 < sh.K2 := by unfold Shape.K2; omega
  exact ca_of_rs (auxCode (rsFam β) sh) (Zook.Char2.Capstone.C00.auxDomEmb β hN ha)
    (Zook.Char2.Capstone.C01.range_auxCode β hN ha) ha.2.2.2.1 ha.2.2.2.2 hK hw

/-- **RS.C03 (frozen target)**, both G-4 modes, over every finite field of characteristic two -/
theorem rs_c03 (β : ℕ → F) (e : ℕ) (mode : G06R2.G4Mode) : G06R2.RS.C03 β e mode := by
  intro hN
  refine ⟨fun l hl w hw => ?_, fun sh ha => aux_ca β hN ha le_rfl⟩
  exact ca_mono _ (level_ca β hN hl hw) (le_caCount mode _ hw)

end RS

/-! ## 6. For every RS bundle (O1 discharged by F04): the frozen body and the CA clauses of
`CodeHyps (rsFam β) shape (caOf mode) n2` -/

section Params
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- the body of `RS.C03` for an `RSParams` bundle, O1 discharged (`F04.rs_normalizers`) -/
theorem target_rsParams (mode : G06R2.G4Mode) (P : RSParams F p q) :
    (∀ l, RSLevel P.field.e l → ∀ w, 1 ≤ w →
      (levelCode (rsFam P.field.β) l).CA w (G06R2.caCount mode l.n w)) ∧
    (∀ sh : Shape, RSAux P.field.e sh → (auxCode (rsFam P.field.β) sh).CA 1 sh.aux.n2) :=
  rs_c03 P.field.β P.field.e mode (Zook.Char2.Capstone.F04.rs_normalizers P)

/-- the last level of an admissible shape is one of its levels -/
theorem last_mem (P : RSParams F p q) : P.shape.last ∈ P.shape.levels := by
  have hne : P.shape.levels ≠ [] := P.adm.2.1
  unfold Shape.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
  exact List.getLast_mem hne

/-- **the CA clauses of `CodeHyps`** for every RS bundle with `ca = caOf mode`, `ca2 = n2`:
every fold width `2^{μ−(j+1)}` at every level, width 1 at the last level, width 1 at `W2` -/
theorem caHyps_rsParams (mode : G06R2.G4Mode) (P : RSParams F p q) :
    (∀ l ∈ P.shape.levels, ∀ j, j < l.μ →
      (levelCode (rsFam P.field.β) l).CA (2 ^ (l.μ - (j + 1)))
        (G06R2.caOf mode l (2 ^ (l.μ - (j + 1))))) ∧
    (levelCode (rsFam P.field.β) P.shape.last).CA 1 (G06R2.caOf mode P.shape.last 1) ∧
    (auxCode (rsFam P.field.β) P.shape).CA 1 P.shape.aux.n2 := by
  obtain ⟨hlev, haux⟩ := target_rsParams mode P
  refine ⟨fun l hl j _ => hlev l (P.rsLevels l hl) _ (Nat.one_le_two_pow), ?_, haux _ P.rsAux⟩
  exact hlev _ (P.rsLevels _ (last_mem P)) 1 le_rfl

end Params

end Zook.Char2.Capstone.C03
