/-
G03_proximity scratch (NOT a repo module; evidence only).
Fit check: the audited ArkLib theorems compose, with no extra hypothesis, into the "far case" of
the SPEC v2 fold round and gamma round: for a word pair `U` that is NOT jointly delta-close to the
row-wise t-interleaved Reed–Solomon code, the probability over a uniform line seed `θ ∈ F`
(zero included) that the line word `U 0 + θ • U 1` is delta-close is at most `n/|F|`.
Run from the repo root:  lake env lean evidence/G03_proximity/lean/FoldFarCase.lean
-/
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import Bizook.Capstone.Work.I00
import Bizook.Capstone.Field

open CoreDefinitions ProximityGap LinearCode Code Probability
open scoped NNReal ENNReal ProbabilityTheory

namespace G03Proximity

variable {ι : Type} [Fintype ι] {F : Type} [Field F] [Fintype F] [SampleableType F]

/-- "Not jointly close": every large agreement set fails for some input word. -/
def NotJointlyClose {A : Type} [AddCommMonoid A] [Module F A] (C : ModuleCode ι F A)
    (U : Fin 2 → ι → A) (δ : ℝ) : Prop :=
  ∀ T : Finset ι, (T.card : ℝ) ≥ Fintype.card ι * (1 - δ) →
    ∃ j, projectedWord (U j) T ∉ projectedCodeSubmod C T

/-- The line word is delta-close (row-wise for an interleaved alphabet). -/
def LineClose {A : Type} [AddCommMonoid A] [Module F A] (C : ModuleCode ι F A)
    (U : Fin 2 → ι → A) (δ : ℝ) (θ : F) : Prop :=
  ∃ T : Finset ι, (T.card : ℝ) ≥ Fintype.card ι * (1 - δ) ∧
    projectedWord (fun i => U 0 i + θ • U 1 i) T ∈ projectedCodeSubmod C T

omit [SampleableType F] in
/-- Pointwise: far pair and close line word give the ArkLib MCA event for the affine line. -/
theorem isMCA_of_notJointlyClose_of_lineClose {A : Type} [AddCommMonoid A] [Module F A]
    (C : ModuleCode ι F A) (U : Fin 2 → ι → A) (δ : ℝ) (θ : F)
    (hfar : NotJointlyClose C U δ) (hclose : LineClose C U δ θ) :
    IsMCA (AffineLineGenerator F) C θ U δ := by
  obtain ⟨T, hT, hmem⟩ := hclose
  obtain ⟨j, hj⟩ := hfar T hT
  have hcomb : (fun k => ∑ j, AffineLineGenerator F θ j • U j k) = fun i => U 0 i + θ • U 1 i := by
    funext k
    simp [Fin.sum_univ_two]
  refine ⟨T, hT, ?_, j, hj⟩
  show projectedWord (fun k => ∑ j, AffineLineGenerator F θ j • U j k) T ∈ projectedCodeSubmod C T
  rw [hcomb]
  exact hmem

/-- Probability form against the worst-case `mcaError`. -/
theorem prob_lineClose_le_mcaError {A : Type} [AddCommMonoid A] [Module F A]
    (C : ModuleCode ι F A) (U : Fin 2 → ι → A) (δ : ℝ) (hfar : NotJointlyClose C U δ) :
    Pr{let θ ← $ᵗ F}[LineClose C U δ θ] ≤ mcaError (AffineLineGenerator F) C δ :=
  le_trans (prEvent_mono ($ᵗ F) (fun θ => LineClose C U δ θ)
      (fun θ => IsMCA (AffineLineGenerator F) C θ U δ)
      fun θ h => isMCA_of_notJointlyClose_of_lineClose C U δ θ hfar h)
    (le_iSup (fun V => Pr{let θ ← $ᵗ F}[IsMCA (AffineLineGenerator F) C θ V δ]) U)

/-- SPEC v2 fold / gamma far case, route U: t-interleaved RS code, `0 < δ ≤ relUDR`.
No column factor: the bound is `n/|F|` for every `t ≥ 1`. -/
theorem prob_lineClose_interleavedRS_le [DecidableEq F] {deg : ℕ} (domain : ι ↪ F) (t : ℕ)
    (ht : 0 < t) {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hδ : δ ≤ relativeUniqueDecodingRadius (ι := ι) (F := F) (C := ReedSolomon.code domain deg))
    (U : Fin 2 → ι → InterleavedSymbol F (Fin t))
    (hfar : NotJointlyClose ((ReedSolomon.code domain deg : ModuleCode ι F F) ^⋈ (Fin t)) U δ) :
    Pr{let θ ← $ᵗ F}[LineClose ((ReedSolomon.code domain deg : ModuleCode ι F F) ^⋈ (Fin t)) U δ θ]
      ≤ ((Fintype.card ι / Fintype.card F : ℝ≥0) : ENNReal) :=
  calc _ ≤ mcaError (AffineLineGenerator F)
            ((ReedSolomon.code domain deg : ModuleCode ι F F) ^⋈ (Fin t)) (δ : ℝ) :=
        prob_lineClose_le_mcaError _ U δ hfar
    _ ≤ mcaError (AffineLineGenerator F) (ReedSolomon.code domain deg : ModuleCode ι F F) (δ : ℝ) :=
        mcaError_interleaved_le _ t δ ht
    _ ≤ _ := rs_mcaError_le_of_le_relUDR hδ0 hδ

/-! ### Bridge (iv): the SPEC radius `2·δ·n ≤ n − K` lies below ArkLib's `relUDR` of the RS code. -/
omit [Fintype F] [SampleableType F] in
theorem le_relUDR_of_two_mul_le [DecidableEq F] [Inhabited ι] (domain : ι ↪ F) (K : ℕ) [NeZero K]
    (hK : K ≤ Fintype.card ι) (δ : ℝ≥0)
    (h : 2 * δ * (Fintype.card ι : ℝ≥0) ≤ ((Fintype.card ι - K : ℕ) : ℝ≥0)) :
    δ ≤ relativeUniqueDecodingRadius (ι := ι) (F := F) (C := ReedSolomon.code domain K) := by
  have hn : (0 : ℝ≥0) < (Fintype.card ι : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  unfold relativeUniqueDecodingRadius
  rw [ReedSolomon.dist_eq, min_eq_left hK]
  have hsub : (((Fintype.card ι - K + 1 : ℕ) : ℝ≥0) - 1) = ((Fintype.card ι - K : ℕ) : ℝ≥0) := by
    push_cast
    simp
  rw [hsub, le_div_iff₀ hn, le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
  calc δ * (Fintype.card ι : ℝ≥0) * 2 = 2 * δ * (Fintype.card ι : ℝ≥0) := by ring
    _ ≤ _ := h

/-! ### Bridge (iii): rational, contract-ready form via I00 (`seedProb` over the seed `θ ∈ F`). -/
theorem seedProb_lineClose_interleavedRS_le [DecidableEq F] [Inhabited ι] (domain : ι ↪ F)
    (K t : ℕ) [NeZero K] (hK : K ≤ Fintype.card ι) (ht : 0 < t) {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hδ : 2 * δ * (Fintype.card ι : ℝ≥0) ≤ ((Fintype.card ι - K : ℕ) : ℝ≥0))
    (U : Fin 2 → ι → InterleavedSymbol F (Fin t))
    (hfar : NotJointlyClose ((ReedSolomon.code domain K : ModuleCode ι F F) ^⋈ (Fin t)) U δ) :
    LinearCodes.seedProb
        (fun θ : F => LineClose ((ReedSolomon.code domain K : ModuleCode ι F F) ^⋈ (Fin t)) U δ θ)
      ≤ (Fintype.card ι : ℚ) / Fintype.card F := by
  have h := prob_lineClose_interleavedRS_le domain t ht hδ0
    (le_relUDR_of_two_mul_le domain K hK δ hδ) U hfar
  rw [Bizook.Capstone.I00.prEvent_le_coe_iff_seedProb_le] at h
  have h' : ((LinearCodes.seedProb (fun θ : F => LineClose
      ((ReedSolomon.code domain K : ModuleCode ι F F) ^⋈ (Fin t)) U δ θ) : ℚ) : ℝ)
      ≤ (((Fintype.card ι : ℚ) / Fintype.card F : ℚ) : ℝ) := by
    simpa using h
  exact_mod_cast h'

/-! ### GF(2^128) instantiation: every typeclass hypothesis is dischargeable for `Field128`
(Fintype from `Bizook/Capstone/Field.lean`, SampleableType via VCVio `ofFintype` as in I00, classical
DecidableEq), with the domain an arbitrary embedding `Fin (2^d) ↪ Field128` (C01 supplies the novel one). -/
theorem gf128_seedProb_lineClose_le (d : ℕ) [Inhabited (Fin (2 ^ d))]
    (domain : Fin (2 ^ d) ↪ Bizook.Capstone.Field128)
    (K t : ℕ) [NeZero K] (hK : K ≤ 2 ^ d) (ht : 0 < t) {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hδ : 2 * δ * ((2 ^ d : ℕ) : ℝ≥0) ≤ ((2 ^ d - K : ℕ) : ℝ≥0))
    (U : Fin 2 → Fin (2 ^ d) → InterleavedSymbol Bizook.Capstone.Field128 (Fin t))
    [DecidableEq Bizook.Capstone.Field128]
    (hfar : NotJointlyClose
      ((ReedSolomon.code domain K : ModuleCode (Fin (2 ^ d)) Bizook.Capstone.Field128
        Bizook.Capstone.Field128) ^⋈ (Fin t)) U δ) :
    LinearCodes.seedProb (fun θ : Bizook.Capstone.Field128 => LineClose
        ((ReedSolomon.code domain K : ModuleCode (Fin (2 ^ d)) Bizook.Capstone.Field128
          Bizook.Capstone.Field128) ^⋈ (Fin t)) U δ θ)
      ≤ ((2 ^ d : ℕ) : ℚ) / ((2 ^ 128 : ℕ) : ℚ) := by
  let _ : SampleableType Bizook.Capstone.Field128 := SampleableType.ofFintype _
  have h := seedProb_lineClose_interleavedRS_le domain K t (by simpa using hK) ht hδ0
    (by simpa using hδ) U hfar
  rw [Bizook.Capstone.field128_fintype_card, Fintype.card_fin] at h
  exact h

end G03Proximity

#check @G03Proximity.gf128_seedProb_lineClose_le
#print axioms G03Proximity.gf128_seedProb_lineClose_le
#check @G03Proximity.le_relUDR_of_two_mul_le
#check @G03Proximity.seedProb_lineClose_interleavedRS_le
#print axioms G03Proximity.seedProb_lineClose_interleavedRS_le
#check @G03Proximity.isMCA_of_notJointlyClose_of_lineClose
#check @G03Proximity.prob_lineClose_le_mcaError
#check @G03Proximity.prob_lineClose_interleavedRS_le
#print axioms G03Proximity.prob_lineClose_interleavedRS_le
