import Zook.Char2.Capstone.Work.F02
import ArkLib.ProofSystem.Spartan.Algebra.Layout
import ArkLib.Data.MvPolynomial.Multilinear

/-!
# F03: index, padding and constant-coordinate laws

Builds on F02 (`Zook.Char2.Capstone.R1CSBridge`). Every law below holds for an ARBITRARY witness of
the enlarged instance; no padded coordinate is assumed honestly generated.

Layout (inherited from F02 / ArkLib 51a35e41, recorded here once):
* **Concatenation.** Square variables/rows `Fin p ⊕ Fin q` go to `Fin (p + q)` by
  `finSumFinEquiv` (`inl j ↦ j`, `inr k ↦ p + k`: public block first).
* **Padding.** ArkLib's `R1CS.embed*`: rows `Fin (p+q)` sit at the start of `Fin sz.m` (extra rows
  zero); columns are padded per block: public `j ↦ j` inside the public block `[0, n_x)`, private
  `k ↦ n_x + k` inside the witness block `[n_x, n_x + n_w)`. Padded public coordinates of the
  statement are `0`; padded witness coordinates are arbitrary and multiply zero columns.
  `rowIndex`, `colIndex` are these composite maps.
* **Power of two.** `pow2Size p q := (Spartan.PublicParams.forSize (squareSize p q)).toSizeR1CS`:
  `m = 2 ^ clog₂ (p+q)`, `n_x = n_w = 2 ^ clog₂ (max p q)`, `n = 2 ^ (clog₂ (max p q) + 1)`.
  Zero/one dimensions (`p = 0`, `q = 0`, `p + q ≤ 1`) need no admissibility hypothesis: every
  padded dimension is a power of two, hence `≥ 1` (`pow2Size_pos`; `pow2Size 0 0` example).
* **Hypercube.** `cubeIndex := finFunctionFinEquiv : (Fin ℓ → Fin 2) ≃ Fin (2 ^ ℓ)`, which is
  **LSB-first**: coordinate `i` is bit `i`, of weight `2 ^ i` (`cubeIndex_val`,
  `cubeIndex_symm_val`). This is the convention of ArkLib's `MLE'`, `Matrix.toMLE` and Spartan.
  `cubeIndexMSB` is the MSB-first variant (coordinate `0` most significant), which is z-lean's
  `SumcheckProtocol.reverseFin` convention; `cubeIndexMSB b = cubeIndex (b ∘ Fin.rev)`.
* **Constant coordinate.** Neither relation has an implicit constant. An affine system over
  `p` public inputs is encoded with `p + 1` public inputs whose coordinate `0` is pinned PUBLICLY
  to `1` (`withOne v = Fin.cons 1 v`). It lands at padded column `0`, hypercube point `0`.
  `pin_required` shows the pin cannot be dropped.
-/

namespace Zook.Char2.Capstone.R1CSIndex

open Matrix Zook.Char2.Capstone.R1CSBridge

/-! ## 1. Residual vectors -/

section Residual

/-- Residual vector of the square relation: `(A z)ᵢ (B z)ᵢ - (C z)ᵢ` with `z = Sum.elim v w`. -/
def sqResidual {F : Type} [CommRing F] {n0 ℓ : Type} [Fintype n0] [Fintype ℓ]
    (cs : Zook.R1CS F n0 ℓ) (v : n0 → F) (w : ℓ → F) : n0 ⊕ ℓ → F :=
  fun i => (cs.A *ᵥ Sum.elim v w) i * (cs.B *ᵥ Sum.elim v w) i - (cs.C *ᵥ Sum.elim v w) i

theorem sat_iff_sqResidual_eq_zero {F : Type} [Field F] {n0 ℓ : Type} [Fintype n0] [Fintype ℓ]
    (cs : Zook.R1CS F n0 ℓ) (v : n0 → F) (w : ℓ → F) :
    cs.Sat v w ↔ sqResidual cs v w = 0 := by
  simp only [Zook.R1CS.Sat, funext_iff, sqResidual, Pi.zero_apply, sub_eq_zero]

/-- Residual vector of ArkLib's rectangular relation. -/
def arkResidual {R : Type} [CommRing R] (sz : R1CS.Size) (stmt : R1CS.Statement R sz)
    (M : ∀ idx, R1CS.OracleStatement R sz idx) (wit : R1CS.Witness R sz) : Fin sz.m → R :=
  fun i => (M .A *ᵥ R1CS.𝕫 stmt wit) i * (M .B *ᵥ R1CS.𝕫 stmt wit) i -
    (M .C *ᵥ R1CS.𝕫 stmt wit) i

theorem relation_iff_arkResidual_eq_zero {R : Type} [CommRing R] (sz : R1CS.Size)
    (stmt : R1CS.Statement R sz) (M : ∀ idx, R1CS.OracleStatement R sz idx)
    (wit : R1CS.Witness R sz) :
    R1CS.relation R sz stmt M wit ↔ arkResidual sz stmt M wit = 0 := by
  simp only [R1CS.relation, funext_iff, arkResidual, Pi.mul_apply, Pi.zero_apply, sub_eq_zero]

end Residual

/-! ## 2. Public/private concatenation (unpadded) -/

section Concat

variable {R : Type} {p q : ℕ}

theorem toArkMatrices_apply (cs : Zook.R1CS R (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
    (s t : Fin p ⊕ Fin q) :
    toArkMatrices cs idx (finSumFinEquiv s) (finSumFinEquiv t) = selectMatrix cs idx s t := by
  simp [toArkMatrices]

theorem toArkMatrices_mulVec_apply [CommSemiring R] (cs : Zook.R1CS R (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (x : R1CS.Statement R (squareSize p q))
    (wit : R1CS.Witness R (squareSize p q)) (s : Fin p ⊕ Fin q) :
    (toArkMatrices cs idx *ᵥ R1CS.𝕫 x wit) (finSumFinEquiv s) =
      (selectMatrix cs idx *ᵥ Sum.elim (ofArkStatement x) (ofArkWitness wit)) s := by
  rw [toArkMatrices_mulVec']; simp

theorem arkResidual_toArk [CommRing R] (cs : Zook.R1CS R (Fin p) (Fin q))
    (x : R1CS.Statement R (squareSize p q)) (wit : R1CS.Witness R (squareSize p q)) :
    arkResidual (squareSize p q) x (toArkMatrices cs) wit =
      sqResidual cs (ofArkStatement x) (ofArkWitness wit) ∘ finSumFinEquiv.symm := by
  funext j
  simp only [arkResidual]
  rw [toArkMatrices_mulVec', toArkMatrices_mulVec', toArkMatrices_mulVec']
  rfl

end Concat

/-! ## 3. Generic ArkLib padding: residuals (any coefficient ring, arbitrary enlarged witness) -/

section EmbedResidual

variable {R : Type} [CommRing R]

/-- The enlarged residual is the original residual (of the pulled-back witness) on the original
rows and `0` on padded rows, for EVERY witness of the enlarged instance. -/
theorem embed_arkResidual (sz₁ sz₂ : R1CS.Size) (hx : sz₁.n_x ≤ sz₂.n_x)
    (hw : sz₁.n_w ≤ sz₂.n_w) (stmt : R1CS.Statement R sz₁)
    (M : ∀ idx, R1CS.OracleStatement R sz₁ idx) (wit : R1CS.Witness R sz₂) :
    arkResidual sz₂ (R1CS.embedStatement R sz₁ sz₂ stmt) (R1CS.embedMatrices R sz₁ sz₂ M) wit =
      Fin.rightpad sz₂.m 0 (arkResidual sz₁ stmt M (R1CS.pullbackWitness R sz₁ sz₂ hw wit)) := by
  funext i
  simp only [arkResidual, R1CS.embedMatrices, R1CS.embedMatrix_mulVec R sz₁ sz₂ hx hw]
  by_cases hi : i.val < sz₁.m
  · simp [Fin.rightpad_apply_lt _ _ _ _ hi, arkResidual]
  · simp [Fin.rightpad_apply_ge _ _ _ _ (not_lt.1 hi)]

/-- Padded witness coordinates are irrelevant to every enlarged matrix-vector product. -/
theorem embed_mulVec_congr (sz₁ sz₂ : R1CS.Size) (hx : sz₁.n_x ≤ sz₂.n_x)
    (hw : sz₁.n_w ≤ sz₂.n_w) (stmt : R1CS.Statement R sz₁)
    (M : ∀ idx, R1CS.OracleStatement R sz₁ idx) (idx : R1CS.MatrixIdx)
    (wit wit' : R1CS.Witness R sz₂)
    (h : R1CS.pullbackWitness R sz₁ sz₂ hw wit = R1CS.pullbackWitness R sz₁ sz₂ hw wit') :
    R1CS.embedMatrices R sz₁ sz₂ M idx *ᵥ R1CS.𝕫 (R1CS.embedStatement R sz₁ sz₂ stmt) wit =
      R1CS.embedMatrices R sz₁ sz₂ M idx *ᵥ R1CS.𝕫 (R1CS.embedStatement R sz₁ sz₂ stmt) wit' := by
  simp only [R1CS.embedMatrices, R1CS.embedMatrix_mulVec R sz₁ sz₂ hx hw, h]

end EmbedResidual

/-! ## 4. Square instance padded into an arbitrary ArkLib size: index maps and laws -/

section SquarePad

variable {p q : ℕ} (sz : R1CS.Size)

/-- Row of the padded instance holding original constraint `s`. -/
def rowIndex (hm : p + q ≤ sz.m) (s : Fin p ⊕ Fin q) : Fin sz.m :=
  Fin.castLE hm (finSumFinEquiv s)

/-- Column of the padded instance holding original variable `t`: public `j ↦ j`,
private `k ↦ n_x + k`. -/
def colIndex (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) : Fin p ⊕ Fin q → Fin sz.n :=
  Sum.elim
    (fun j => Fin.cast sz.n_eq_n_x_add_n_w.symm (Fin.castAdd sz.n_w (Fin.castLE hx j)))
    (fun k => Fin.cast sz.n_eq_n_x_add_n_w.symm (Fin.natAdd sz.n_x (Fin.castLE hw k)))

variable {sz}

@[simp] theorem rowIndex_inl_val (hm : p + q ≤ sz.m) (j : Fin p) :
    (rowIndex sz hm (Sum.inl j)).val = j.val := by
  simp [rowIndex]

@[simp] theorem rowIndex_inr_val (hm : p + q ≤ sz.m) (k : Fin q) :
    (rowIndex sz hm (Sum.inr k)).val = p + k.val := by
  simp [rowIndex]

theorem rowIndex_injective (hm : p + q ≤ sz.m) : Function.Injective (rowIndex sz hm) :=
  fun _ _ h => finSumFinEquiv.injective (Fin.castLE_injective hm h)

theorem exists_rowIndex_iff (hm : p + q ≤ sz.m) (i : Fin sz.m) :
    (∃ s, rowIndex sz hm s = i) ↔ i.val < p + q := by
  constructor
  · rintro ⟨s, rfl⟩
    exact (finSumFinEquiv s).isLt
  · intro hi
    exact ⟨finSumFinEquiv.symm ⟨i.val, hi⟩, Fin.ext (by simp [rowIndex])⟩

@[simp] theorem colIndex_inl_val (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (j : Fin p) :
    (colIndex sz hx hw (Sum.inl j)).val = j.val := by
  simp [colIndex]

@[simp] theorem colIndex_inr_val (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (k : Fin q) :
    (colIndex sz hx hw (Sum.inr k)).val = sz.n_x + k.val := by
  simp [colIndex]

theorem colIndex_injective (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) :
    Function.Injective (colIndex sz hx hw) := by
  rintro (j | k) (j' | k') h <;> have h' := congrArg Fin.val h <;>
    simp only [colIndex_inl_val, colIndex_inr_val] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem exists_colIndex_iff (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (c : Fin sz.n) :
    (∃ t, colIndex sz hx hw t = c) ↔ c.val < p ∨ (sz.n_x ≤ c.val ∧ c.val < sz.n_x + q) := by
  constructor
  · rintro ⟨j | k, rfl⟩
    · left; simp
    · right; simp
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨Sum.inl ⟨c.val, h⟩, Fin.ext (by simp)⟩
    · exact ⟨Sum.inr ⟨c.val - sz.n_x, by omega⟩, Fin.ext (by simp; omega)⟩

variable {F : Type} [Field F]

/-- The padded assignment, read at an original variable's column, is the original assignment
`Sum.elim v w` with `w` the unpadded witness. Holds for every enlarged witness. -/
theorem z_pad_colIndex (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (v : Fin p → F)
    (wit : R1CS.Witness F sz) (t : Fin p ⊕ Fin q) :
    R1CS.𝕫 (padStatement p q sz v) wit (colIndex sz hx hw t) =
      Sum.elim v (unpadWitness p q sz hw wit) t := by
  rcases t with j | k
  · simp only [colIndex, Sum.elim_inl]
    rw [z_castAdd]
    have hj : (Fin.castLE hx j).val < (squareSize p q).n_x := by
      rw [squareSize_n_x]; exact j.isLt
    simp only [padStatement, R1CS.embedStatement, Fin.rightpad_apply_lt _ _ _ _ hj]
    simp [toArkStatement]
  · simp only [colIndex, Sum.elim_inr]
    rw [z_natAdd]
    rfl

/-- Padded public coordinates of the statement are `0`. -/
theorem z_pad_public_pad (v : Fin p → F) (wit : R1CS.Witness F sz) (c : Fin sz.n)
    (h1 : p ≤ c.val) (h2 : c.val < sz.n_x) :
    R1CS.𝕫 (padStatement p q sz v) wit c = 0 := by
  have hc : c = Fin.cast sz.n_eq_n_x_add_n_w.symm (Fin.castAdd sz.n_w ⟨c.val, h2⟩) :=
    Fin.ext rfl
  rw [hc, z_castAdd]
  have : ¬ (⟨c.val, h2⟩ : Fin sz.n_x).val < (squareSize p q).n_x := by
    rw [squareSize_n_x]; simpa using h1
  simp only [padStatement, R1CS.embedStatement, Fin.rightpad_apply_ge _ _ _ _ (not_lt.1 this)]

/-- Entry law: the padded matrix at (`rowIndex s`, `colIndex t`) is the original entry. -/
theorem padMatrices_rowIndex_colIndex (hm : p + q ≤ sz.m) (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (s t : Fin p ⊕ Fin q) :
    padMatrices sz cs idx (rowIndex sz hm s) (colIndex sz hx hw t) = selectMatrix cs idx s t := by
  have hs : (rowIndex sz hm s).val < (squareSize p q).m := (finSumFinEquiv s).isLt
  have hrow : (⟨(rowIndex sz hm s).val, hs⟩ : Fin (squareSize p q).m) = finSumFinEquiv s :=
    Fin.ext rfl
  simp only [padMatrices, R1CS.embedMatrices, R1CS.embedMatrix, hs, ↓reduceDIte, hrow]
  rcases t with j | k
  · have hj : (Fin.castLE hx j).val < (squareSize p q).n_x := by
      rw [squareSize_n_x]; exact j.isLt
    simp only [colIndex, Sum.elim_inl, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self,
      Fin.append_left, Fin.rightpad_apply_lt _ _ _ _ hj]
    convert toArkMatrices_apply cs idx s (Sum.inl j) using 2
    exact Fin.ext (by simp)
  · have hk : (Fin.castLE hw k).val < (squareSize p q).n_w := k.isLt
    simp only [colIndex, Sum.elim_inr, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self,
      Fin.append_right, Fin.rightpad_apply_lt _ _ _ _ hk]
    convert toArkMatrices_apply cs idx s (Sum.inr k) using 2
    exact Fin.ext (by simp)

/-- Padded rows are zero. -/
theorem padMatrices_row_eq_zero (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
    (i : Fin sz.m) (hi : p + q ≤ i.val) : padMatrices sz cs idx i = 0 := by
  have : ¬ i.val < (squareSize p q).m := by simpa using hi
  simp only [padMatrices, R1CS.embedMatrices, R1CS.embedMatrix, this, ↓reduceDIte]

/-- Columns that hold no original variable (padded public or padded witness columns) are zero, so
the values a prover puts in padded witness coordinates never enter a product. -/
theorem padMatrices_col_eq_zero (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (i : Fin sz.m) (c : Fin sz.n)
    (hc : ∀ t, colIndex sz hx hw t ≠ c) : padMatrices sz cs idx i c = 0 := by
  have hc' : ¬ (c.val < p ∨ (sz.n_x ≤ c.val ∧ c.val < sz.n_x + q)) :=
    fun h => (let ⟨t, ht⟩ := (exists_colIndex_iff hx hw c).2 h; hc t ht)
  by_cases hi : i.val < (squareSize p q).m
  · simp only [padMatrices, R1CS.embedMatrices, R1CS.embedMatrix, hi, ↓reduceDIte,
      Function.comp_apply]
    obtain ⟨c', rfl⟩ : ∃ c', Fin.cast sz.n_eq_n_x_add_n_w.symm c' = c :=
      ⟨Fin.cast sz.n_eq_n_x_add_n_w c, by simp⟩
    rw [Fin.cast_cast, Fin.cast_eq_self]
    induction c' using Fin.addCases with
    | left a =>
      have ha : ¬ a.val < (squareSize p q).n_x := by
        rw [squareSize_n_x]; intro h; exact hc' (Or.inl (by simpa using h))
      rw [Fin.append_left, Fin.rightpad_apply_ge _ _ _ _ (not_lt.1 ha)]
    | right b =>
      have hb : ¬ b.val < (squareSize p q).n_w := by
        intro h; exact hc' (Or.inr ⟨by simp, by simpa using h⟩)
      rw [Fin.append_right, Fin.rightpad_apply_ge _ _ _ _ (not_lt.1 hb)]
  · simp only [padMatrices, R1CS.embedMatrices, R1CS.embedMatrix, hi, ↓reduceDIte]
    rfl

/-- Vector law: for EVERY enlarged witness, the padded product is the original product
(at the unpadded witness), reindexed and zero-padded. -/
theorem padMatrices_mulVec (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (v : Fin p → F)
    (wit : R1CS.Witness F sz) :
    padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit =
      Fin.rightpad sz.m 0
        ((selectMatrix cs idx *ᵥ Sum.elim v (unpadWitness p q sz hw wit)) ∘
          finSumFinEquiv.symm) := by
  simp only [padMatrices, padStatement, R1CS.embedMatrices,
    R1CS.embedMatrix_mulVec F (squareSize p q) sz (squareSize_n_x_le hx) hw]
  rw [← toArkMatrices_mulVec]
  rfl

theorem padMatrices_mulVec_rowIndex (hm : p + q ≤ sz.m) (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (v : Fin p → F)
    (wit : R1CS.Witness F sz) (s : Fin p ⊕ Fin q) :
    (padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit) (rowIndex sz hm s) =
      (selectMatrix cs idx *ᵥ Sum.elim v (unpadWitness p q sz hw wit)) s := by
  rw [padMatrices_mulVec hx hw,
    Fin.rightpad_apply_lt _ _ _ (rowIndex sz hm s) (finSumFinEquiv s).isLt]
  simp only [Function.comp_apply]
  congr 1
  exact finSumFinEquiv.symm_apply_eq.2 (Fin.ext rfl)

theorem padMatrices_mulVec_of_le (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (v : Fin p → F)
    (wit : R1CS.Witness F sz) (i : Fin sz.m) (hi : p + q ≤ i.val) :
    (padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit) i = 0 := by
  rw [padMatrices_mulVec hx hw, Fin.rightpad_apply_ge _ _ _ _ hi]

/-- Padded products depend on the enlarged witness only through its unpadded part. -/
theorem padMatrices_mulVec_congr (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (v : Fin p → F)
    (wit wit' : R1CS.Witness F sz)
    (h : unpadWitness p q sz hw wit = unpadWitness p q sz hw wit') :
    padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit =
      padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit' := by
  rw [padMatrices_mulVec hx hw, padMatrices_mulVec hx hw, h]

/-- Residual law for the padded square instance, for EVERY enlarged witness. -/
theorem padResidual_eq (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F) (wit : R1CS.Witness F sz) :
    arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit =
      Fin.rightpad sz.m 0 (sqResidual cs v (unpadWitness p q sz hw wit) ∘ finSumFinEquiv.symm) := by
  funext i
  simp only [arkResidual, padMatrices_mulVec hx hw]
  by_cases hi : i.val < p + q
  · simp [Fin.rightpad_apply_lt _ _ _ _ hi, sqResidual, selectMatrix]
  · simp [Fin.rightpad_apply_ge _ _ _ _ (not_lt.1 hi)]

theorem padResidual_rowIndex (hm : p + q ≤ sz.m) (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F) (wit : R1CS.Witness F sz)
    (s : Fin p ⊕ Fin q) :
    arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit (rowIndex sz hm s) =
      sqResidual cs v (unpadWitness p q sz hw wit) s := by
  simp only [arkResidual, padMatrices_mulVec_rowIndex hm hx hw, sqResidual, selectMatrix]

theorem padResidual_of_le (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F) (wit : R1CS.Witness F sz)
    (i : Fin sz.m) (hi : p + q ≤ i.val) :
    arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit i = 0 := by
  rw [padResidual_eq hx hw, Fin.rightpad_apply_ge _ _ _ _ hi]

/-- Satisfaction of the original instance by the unpadded witness is exactly vanishing of the whole
padded residual vector, for every enlarged witness (no honest-padding assumption). -/
theorem sat_iff_padResidual_eq_zero (hm : p + q ≤ sz.m) (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F) (wit : R1CS.Witness F sz) :
    cs.Sat v (unpadWitness p q sz hw wit) ↔
      arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit = 0 := by
  rw [← padded_relation_iff sz hm hx hw, relation_iff_arkResidual_eq_zero]

end SquarePad

/-! ## 5. Power-of-two sizes (ArkLib Spartan `PublicParams.forSize`) -/

section Pow2

/-- Spartan log-dimensions chosen for the square instance with `p` public, `q` private
variables: `ℓ_m = clog₂ (p+q)`, `ℓ_w = clog₂ (max p q)`, `ℓ_n = ℓ_w + 1`. -/
abbrev pow2Params (p q : ℕ) : Spartan.PublicParams :=
  Spartan.PublicParams.forSize (squareSize p q)

/-- Power-of-two ArkLib size: `m = 2^ℓ_m`, `n = 2^ℓ_n`, `n_w = 2^ℓ_w`. -/
abbrev pow2Size (p q : ℕ) : R1CS.Size := (pow2Params p q).toSizeR1CS

theorem pow2Params_ℓ_m (p q : ℕ) : (pow2Params p q).ℓ_m = Nat.clog 2 (p + q) := rfl

theorem pow2Params_ℓ_w (p q : ℕ) : (pow2Params p q).ℓ_w = Nat.clog 2 (max p q) := by
  simp [pow2Params, Spartan.PublicParams.forSize, squareSize_n_x]

theorem pow2Params_ℓ_n (p q : ℕ) : (pow2Params p q).ℓ_n = Nat.clog 2 (max p q) + 1 := by
  simp [pow2Params, Spartan.PublicParams.forSize, squareSize_n_x]

theorem pow2Size_m (p q : ℕ) : (pow2Size p q).m = 2 ^ (pow2Params p q).ℓ_m := rfl
theorem pow2Size_n (p q : ℕ) : (pow2Size p q).n = 2 ^ (pow2Params p q).ℓ_n := rfl
theorem pow2Size_n_w (p q : ℕ) : (pow2Size p q).n_w = 2 ^ (pow2Params p q).ℓ_w := rfl

theorem pow2Size_n_x (p q : ℕ) : (pow2Size p q).n_x = 2 ^ (pow2Params p q).ℓ_w := by
  simp only [R1CS.Size.n_x, pow2Size_n, pow2Size_n_w, pow2Params_ℓ_n, pow2Params_ℓ_w, pow_succ]
  omega

/-- Constraints fit (`p + q ≤ 2^ℓ_m`). -/
theorem pow2_hm (p q : ℕ) : p + q ≤ (pow2Size p q).m :=
  (Spartan.PublicParams.forSize_bounds (squareSize p q)).1

/-- Public inputs fit. -/
theorem pow2_hx (p q : ℕ) : p ≤ (pow2Size p q).n_x := by
  have := (Spartan.PublicParams.forSize_bounds (squareSize p q)).2.1
  rwa [squareSize_n_x] at this

/-- Private inputs fit. -/
theorem pow2_hw (p q : ℕ) : q ≤ (pow2Size p q).n_w :=
  (Spartan.PublicParams.forSize_bounds (squareSize p q)).2.2

/-- No dimension is empty, for any `p q` (including `0`): no admissibility hypothesis needed. -/
theorem pow2Size_pos (p q : ℕ) :
    0 < (pow2Size p q).m ∧ 0 < (pow2Size p q).n_x ∧ 0 < (pow2Size p q).n_w := by
  refine ⟨Nat.two_pow_pos _, ?_, Nat.two_pow_pos _⟩
  rw [pow2Size_n_x]; exact Nat.two_pow_pos _

/-- Degenerate example: the empty system still gets one row, one public and one witness slot. -/
example : pow2Size 0 0 = { m := 1, n := 2, n_w := 1 } := by
  simp [pow2Size, pow2Params, Spartan.PublicParams.forSize, Spartan.PublicParams.toSizeR1CS]

variable {F : Type} [Field F] {p q : ℕ}

/-- Verifier-computed padded statement (public input zero-padded to `2^ℓ_w`). -/
def pow2Statement (v : Fin p → F) : R1CS.Statement F (pow2Size p q) :=
  padStatement p q (pow2Size p q) v

/-- Padded matrices (`2^ℓ_m × 2^ℓ_n`). -/
def pow2Matrices (cs : Zook.R1CS F (Fin p) (Fin q)) :
    ∀ idx, R1CS.OracleStatement F (pow2Size p q) idx :=
  padMatrices (pow2Size p q) cs

/-- Honest padded witness. -/
def pow2Witness (w : Fin q → F) : R1CS.Witness F (pow2Size p q) :=
  padWitness p q (pow2Size p q) w

/-- Original witness read from ANY padded witness. -/
def pow2Unpad (wit : R1CS.Witness F (pow2Size p q)) : Fin q → F :=
  unpadWitness p q (pow2Size p q) (pow2_hw p q) wit

/-- These are exactly ArkLib Spartan's embeddings of the F02 square-to-rectangular encoding. -/
theorem pow2Statement_eq_spartan (v : Fin p → F) :
    pow2Statement (q := q) v = Spartan.embedStatement (squareSize p q) (toArkStatement v) := rfl

theorem pow2Matrices_eq_spartan (cs : Zook.R1CS F (Fin p) (Fin q)) :
    pow2Matrices cs = Spartan.embedMatrices (squareSize p q) (toArkMatrices cs) := rfl

theorem pow2Witness_eq_spartan (w : Fin q → F) :
    pow2Witness (p := p) w = Spartan.embedWitness (squareSize p q) (toArkWitness w) := rfl

omit [Field F] in
theorem pow2Unpad_eq_spartan (wit : R1CS.Witness F (pow2Size p q)) :
    pow2Unpad wit = ofArkWitness (Spartan.pullbackWitness (squareSize p q) wit) := rfl

@[simp] theorem pow2Unpad_pow2Witness (w : Fin q → F) : pow2Unpad (pow2Witness (p := p) w) = w :=
  unpadWitness_padWitness _ _ w

/-- **Power-of-two bridge**, for every padded witness. -/
theorem pow2_relation_iff (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) :=
  padded_relation_iff _ (pow2_hm p q) (pow2_hx p q) (pow2_hw p q) cs v wit

theorem pow2_relation_of_sat (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (w : Fin q → F) (h : cs.Sat v w) :
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) (pow2Witness w) := by
  rw [pow2_relation_iff, pow2Unpad_pow2Witness]; exact h

end Pow2

/-! ## 6. Hypercube indexing (LSB-first) and multilinear residual -/

section Cube

/-- LSB-first hypercube index (Mathlib `finFunctionFinEquiv`; ArkLib `MLE'` convention). -/
abbrev cubeIndex {ℓ : ℕ} : (Fin ℓ → Fin 2) ≃ Fin (2 ^ ℓ) := finFunctionFinEquiv

theorem cubeIndex_val {ℓ : ℕ} (b : Fin ℓ → Fin 2) :
    (cubeIndex b : ℕ) = ∑ i : Fin ℓ, (b i : ℕ) * 2 ^ (i : ℕ) :=
  finFunctionFinEquiv_apply b

theorem cubeIndex_symm_val {ℓ : ℕ} (j : Fin (2 ^ ℓ)) (i : Fin ℓ) :
    (cubeIndex.symm j i : ℕ) = (j : ℕ) / 2 ^ (i : ℕ) % 2 :=
  finFunctionFinEquiv_symm_apply_val j i

theorem cubeIndex_symm_apply_apply {ℓ : ℕ} (b : Fin ℓ → Fin 2) : cubeIndex.symm (cubeIndex b) = b :=
  Equiv.symm_apply_apply _ b

theorem cubeIndex_apply_symm_apply {ℓ : ℕ} (j : Fin (2 ^ ℓ)) : cubeIndex (cubeIndex.symm j) = j :=
  Equiv.apply_symm_apply _ j

/-- Index `0` is the all-zero point. -/
theorem cubeIndex_symm_zero {ℓ : ℕ} (h : 0 < 2 ^ ℓ) :
    cubeIndex.symm (⟨0, h⟩ : Fin (2 ^ ℓ)) = fun _ => 0 := by
  funext i; apply Fin.ext; rw [cubeIndex_symm_val]; simp

/-- MSB-first hypercube index: coordinate `0` is the most significant bit (z-lean `reverseFin`). -/
def cubeIndexMSB {ℓ : ℕ} : (Fin ℓ → Fin 2) ≃ Fin (2 ^ ℓ) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

theorem cubeIndexMSB_apply {ℓ : ℕ} (b : Fin ℓ → Fin 2) : cubeIndexMSB b = cubeIndex (b ∘ Fin.rev) := by
  simp [cubeIndexMSB]
  rfl

theorem cubeIndexMSB_val {ℓ : ℕ} (b : Fin ℓ → Fin 2) :
    (cubeIndexMSB b : ℕ) = ∑ i : Fin ℓ, (b i : ℕ) * 2 ^ (ℓ - 1 - (i : ℕ)) := by
  rw [cubeIndexMSB_apply, cubeIndex_val]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.val_rev]; omega)

/-- Matrix-vector product read on the hypercube: a finite-sum reindexing over column points. -/
theorem mulVec_cubeIndex {R : Type} [NonUnitalNonAssocSemiring R] {a b : ℕ}
    (M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) R) (z : Fin (2 ^ b) → R) (r : Fin a → Fin 2) :
    (M *ᵥ z) (cubeIndex r) = ∑ c : Fin b → Fin 2, M (cubeIndex r) (cubeIndex c) * z (cubeIndex c) := by
  simp only [mulVec, dotProduct]
  exact (Equiv.sum_comp cubeIndex (fun j => M (cubeIndex r) j * z j)).symm

variable {F : Type} [Field F] {p q : ℕ}

/-- Residual of the power-of-two instance, indexed by hypercube points `Fin ℓ_m → Fin 2`. -/
def cubeResidual (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) : (Fin (pow2Params p q).ℓ_m → Fin 2) → F :=
  fun b => arkResidual (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit (cubeIndex b)

theorem cubeResidual_eq (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (b : Fin (pow2Params p q).ℓ_m → Fin 2) :
    cubeResidual cs v wit b =
      (pow2Matrices cs .A *ᵥ R1CS.𝕫 (pow2Statement v) wit) (cubeIndex b) *
        (pow2Matrices cs .B *ᵥ R1CS.𝕫 (pow2Statement v) wit) (cubeIndex b) -
      (pow2Matrices cs .C *ᵥ R1CS.𝕫 (pow2Statement v) wit) (cubeIndex b) := rfl

/-- Original constraint `s` lives at hypercube point `cubeIndex.symm (rowIndex s)`. -/
theorem cubeResidual_rowIndex (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (s : Fin p ⊕ Fin q) :
    cubeResidual cs v wit (cubeIndex.symm (rowIndex (pow2Size p q) (pow2_hm p q) s)) =
      sqResidual cs v (pow2Unpad wit) s := by
  exact (congrArg (arkResidual (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit)
    (Equiv.apply_symm_apply cubeIndex _)).trans
    (padResidual_rowIndex (pow2_hm p q) (pow2_hx p q) (pow2_hw p q) cs v wit s)

/-- Padded hypercube points (index `≥ p + q`) have zero residual for every witness. -/
theorem cubeResidual_of_le (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (b : Fin (pow2Params p q).ℓ_m → Fin 2)
    (hb : p + q ≤ (cubeIndex b : ℕ)) : cubeResidual cs v wit b = 0 :=
  padResidual_of_le (pow2_hx p q) (pow2_hw p q) cs v wit _ hb

theorem cubeResidual_congr (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit wit' : R1CS.Witness F (pow2Size p q)) (h : pow2Unpad wit = pow2Unpad wit') :
    cubeResidual cs v wit = cubeResidual cs v wit' := by
  funext b
  simp only [cubeResidual, arkResidual, pow2Matrices, pow2Statement,
    padMatrices_mulVec_congr (pow2_hx p q) (pow2_hw p q) cs _ v wit wit' h]

/-- Padded product at a hypercube row point, as a sum over hypercube column points. -/
theorem pow2_mulVec_cube (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
    (v : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) (r : Fin (pow2Params p q).ℓ_m → Fin 2) :
    (pow2Matrices cs idx *ᵥ R1CS.𝕫 (pow2Statement v) wit) (cubeIndex r) =
      ∑ c : Fin (pow2Params p q).ℓ_n → Fin 2,
        pow2Matrices cs idx (cubeIndex r) (cubeIndex c) *
          R1CS.𝕫 (pow2Statement v) wit (cubeIndex c) :=
  mulVec_cubeIndex (a := (pow2Params p q).ℓ_m) (b := (pow2Params p q).ℓ_n) _ _ r

/-- Original variable `t` sits at hypercube column point `cubeIndex.symm (colIndex t)`, where the
padded assignment equals the original one, for every padded witness. -/
theorem pow2_z_cube (v : Fin p → F) (wit : R1CS.Witness F (pow2Size p q)) (t : Fin p ⊕ Fin q) :
    R1CS.𝕫 (pow2Statement v) wit
        (cubeIndex ((cubeIndex (ℓ := (pow2Params p q).ℓ_n)).symm
          (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) t))) =
      Sum.elim v (pow2Unpad wit) t :=
  (congrArg (R1CS.𝕫 (pow2Statement v) wit) (Equiv.apply_symm_apply cubeIndex _)).trans
    (z_pad_colIndex (pow2_hx p q) (pow2_hw p q) v wit t)

/-- Entry law on hypercube points: original entry at (row of `s`, column of `t`). -/
theorem pow2Matrices_cube (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
    (s t : Fin p ⊕ Fin q) :
    pow2Matrices cs idx
        (cubeIndex ((cubeIndex (ℓ := (pow2Params p q).ℓ_m)).symm
          (rowIndex (pow2Size p q) (pow2_hm p q) s)))
        (cubeIndex ((cubeIndex (ℓ := (pow2Params p q).ℓ_n)).symm
          (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) t))) =
      selectMatrix cs idx s t :=
  (congrArg₂ (pow2Matrices cs idx) (Equiv.apply_symm_apply cubeIndex _)
    (Equiv.apply_symm_apply cubeIndex _)).trans
    (padMatrices_rowIndex_colIndex (pow2_hm p q) (pow2_hx p q) (pow2_hw p q) cs idx s t)

/-- **Hypercube residual characterisation**, for every padded witness. -/
theorem sat_iff_cubeResidual (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ ∀ b, cubeResidual cs v wit b = 0 := by
  rw [pow2Unpad, sat_iff_padResidual_eq_zero (pow2_hm p q) (pow2_hx p q) (pow2_hw p q)]
  constructor
  · intro h b; exact congr_fun h (cubeIndex b)
  · intro h; funext i
    exact (congrArg (arkResidual (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit)
      (Equiv.apply_symm_apply cubeIndex i)).symm.trans (h (cubeIndex.symm i))

theorem pow2_relation_iff_cube (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      ∀ b, cubeResidual cs v wit b = 0 :=
  (pow2_relation_iff cs v wit).trans (sat_iff_cubeResidual cs v wit)

open MvPolynomial in
/-- Multilinear extension of the hypercube residual (ArkLib `MLE`). -/
noncomputable def residualMLE (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) : MvPolynomial (Fin (pow2Params p q).ℓ_m) F :=
  MLE (cubeResidual cs v wit)

open MvPolynomial in
theorem residualMLE_eq_MLE' (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    residualMLE cs v wit =
      MLE' (n := (pow2Params p q).ℓ_m)
        (arkResidual (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit) := rfl

open MvPolynomial in
theorem residualMLE_eval_cube (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (b : Fin (pow2Params p q).ℓ_m → Fin 2) :
    eval (fun i => ((b i : ℕ) : F)) (residualMLE cs v wit) = cubeResidual cs v wit b :=
  MLE_eval_zeroOne b _

open MvPolynomial in
theorem residualMLE_degreeOf_le (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (i : Fin (pow2Params p q).ℓ_m) :
    degreeOf i (residualMLE cs v wit) ≤ 1 :=
  MLE_degreeOf _ i

/-- Nonzero residual vector iff nonzero multilinear residual polynomial (hook for R02). -/
theorem sat_iff_residualMLE_eq_zero (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ residualMLE cs v wit = 0 :=
  (sat_iff_cubeResidual cs v wit).trans (MvPolynomial.MLE_eq_zero_iff _).symm

end Cube

/-! ## 7. Constant-one coordinate (public, pinned) -/

section Const

variable {F : Type} {ι : Type} {p q : ℕ}

/-- Public input with the constant `1` pinned at public coordinate `0`. -/
def withOne [One F] (v : Fin p → F) : Fin (p + 1) → F := Fin.cons 1 v

@[simp] theorem withOne_zero [One F] (v : Fin p → F) : withOne v 0 = 1 := rfl

@[simp] theorem withOne_succ [One F] (v : Fin p → F) (j : Fin p) : withOne v j.succ = v j := rfl

theorem tail_withOne [One F] (v : Fin p → F) : Fin.tail (withOne v) = v := rfl

theorem withOne_injective [One F] : Function.Injective (withOne (F := F) (p := p)) :=
  fun v v' h => by rw [← tail_withOne v, h, tail_withOne]

/-- A public input is of the pinned form iff its coordinate `0` equals `1`. -/
theorem eq_withOne_tail_iff [One F] (u : Fin (p + 1) → F) : u = withOne (Fin.tail u) ↔ u 0 = 1 :=
  ⟨fun h => by rw [h]; rfl, fun h => by rw [withOne, ← h, Fin.cons_self_tail]⟩

/-- Column of the constant coordinate. -/
def constCol (M : Matrix ι (Fin (p + 1) ⊕ Fin q) F) : ι → F := fun i => M i (Sum.inl 0)

/-- Remaining (non-constant) columns. -/
def dropConst (M : Matrix ι (Fin (p + 1) ⊕ Fin q) F) : Matrix ι (Fin p ⊕ Fin q) F :=
  M.submatrix id (Sum.map Fin.succ id)

/-- Put the constant vector `a` into column `0`. -/
def homogenize (M : Matrix ι (Fin p ⊕ Fin q) F) (a : ι → F) : Matrix ι (Fin (p + 1) ⊕ Fin q) F :=
  fun i => Sum.elim (Fin.cons (a i) (fun j => M i (Sum.inl j))) (fun k => M i (Sum.inr k))

@[simp] theorem dropConst_homogenize (M : Matrix ι (Fin p ⊕ Fin q) F) (a : ι → F) :
    dropConst (homogenize M a) = M := by
  funext i t; rcases t with j | k <;> rfl

@[simp] theorem constCol_homogenize (M : Matrix ι (Fin p ⊕ Fin q) F) (a : ι → F) :
    constCol (homogenize M a) = a := rfl

@[simp] theorem homogenize_dropConst (M : Matrix ι (Fin (p + 1) ⊕ Fin q) F) :
    homogenize (dropConst M) (constCol M) = M := by
  funext i t
  rcases t with j | k
  · induction j using Fin.cases <;> rfl
  · rfl

/-- **Constant-coordinate law.** Whatever value `c` sits in public coordinate `0`, it contributes
`c * constCol M`; the pinned case `c = 1` gives the affine form. -/
theorem mulVec_cons [CommSemiring F] (M : Matrix ι (Fin (p + 1) ⊕ Fin q) F) (c : F)
    (v : Fin p → F) (w : Fin q → F) (i : ι) :
    (M *ᵥ Sum.elim (Fin.cons c v) w) i = c * constCol M i + (dropConst M *ᵥ Sum.elim v w) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, Sum.elim_inl,
    Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, constCol, dropConst, submatrix_apply, id,
    Sum.map_inl, Sum.map_inr]
  ring

/-- R1CS with affine constants: `(A z + a) ∘ (B z + b) = C z + c`, `z = (v, w)`, rows `ι`. -/
structure AffineR1CS (F ι : Type) (p q : ℕ) where
  A : Matrix ι (Fin p ⊕ Fin q) F
  B : Matrix ι (Fin p ⊕ Fin q) F
  C : Matrix ι (Fin p ⊕ Fin q) F
  a : ι → F
  b : ι → F
  c : ι → F

def AffineR1CS.Sat [CommSemiring F] (S : AffineR1CS F ι p q) (v : Fin p → F) (w : Fin q → F) :
    Prop :=
  ∀ i, ((S.A *ᵥ Sum.elim v w) i + S.a i) * ((S.B *ᵥ Sum.elim v w) i + S.b i) =
    (S.C *ᵥ Sum.elim v w) i + S.c i

/-- Homogenized square system over `p + 1` public variables (coordinate `0` = constant). -/
def AffineR1CS.toR1CS (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q) :
    Zook.R1CS F (Fin (p + 1)) (Fin q) :=
  ⟨homogenize S.A S.a, homogenize S.B S.b, homogenize S.C S.c⟩

/-- Read any square system with a designated constant coordinate as an affine system. -/
def AffineR1CS.ofR1CS (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)) :
    AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q :=
  ⟨dropConst cs.A, dropConst cs.B, dropConst cs.C, constCol cs.A, constCol cs.B, constCol cs.C⟩

@[simp] theorem AffineR1CS.ofR1CS_toR1CS (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q) :
    AffineR1CS.ofR1CS S.toR1CS = S := by
  simp [AffineR1CS.ofR1CS, AffineR1CS.toR1CS]

@[simp] theorem AffineR1CS.toR1CS_ofR1CS (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)) :
    (AffineR1CS.ofR1CS cs).toR1CS = cs := by
  simp [AffineR1CS.ofR1CS, AffineR1CS.toR1CS]

variable [Field F]

/-- Satisfaction with an ARBITRARY value `c` in the constant slot. -/
theorem sat_cons_iff (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)) (c : F) (v : Fin p → F)
    (w : Fin q → F) :
    cs.Sat (Fin.cons c v) w ↔
      ∀ i, (c * constCol cs.A i + (dropConst cs.A *ᵥ Sum.elim v w) i) *
          (c * constCol cs.B i + (dropConst cs.B *ᵥ Sum.elim v w) i) =
        c * constCol cs.C i + (dropConst cs.C *ᵥ Sum.elim v w) i := by
  simp only [Zook.R1CS.Sat, mulVec_cons]

/-- Pinned constant: the square relation at `withOne v` is the affine relation at `v`. -/
theorem sat_withOne_iff (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)) (v : Fin p → F)
    (w : Fin q → F) :
    cs.Sat (withOne v) w ↔ (AffineR1CS.ofR1CS cs).Sat v w := by
  rw [withOne, sat_cons_iff]
  simp only [AffineR1CS.Sat, AffineR1CS.ofR1CS, one_mul, add_comm]

theorem toR1CS_sat_iff (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q) (v : Fin p → F)
    (w : Fin q → F) :
    S.toR1CS.Sat (withOne v) w ↔ S.Sat v w := by
  rw [sat_withOne_iff, AffineR1CS.ofR1CS_toR1CS]

/-- Any public input whose coordinate `0` is `1` is read affinely. -/
theorem sat_of_pinned_iff (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)) (u : Fin (p + 1) → F)
    (hu : u 0 = 1) (w : Fin q → F) :
    cs.Sat u w ↔ (AffineR1CS.ofR1CS cs).Sat (Fin.tail u) w := by
  conv_lhs => rw [(eq_withOne_tail_iff u).2 hu]
  exact sat_withOne_iff cs _ w

/-- **The pin is necessary.** The affine system `0 * 0 = 1` is unsatisfiable, yet its
homogenization is satisfied by every witness once the constant slot holds `0`. A verifier must
therefore fix public coordinate `0` to `1`; leaving it prover-chosen loses affine constants. -/
theorem pin_required :
    ∃ S : AffineR1CS F (Fin (0 + 1) ⊕ Fin 0) 0 0,
      (∀ v w, ¬ S.Sat v w) ∧ ∀ v w, S.toR1CS.Sat (Fin.cons 0 v) w := by
  refine ⟨⟨0, 0, 0, 0, 0, 1⟩, fun v w h => ?_, fun v w => ?_⟩
  · have := h (Sum.inl 0)
    simp at this
  · rw [sat_cons_iff]
    intro i
    simp [AffineR1CS.toR1CS]

/-- Location of the constant in a padded layout: column `0`. -/
theorem colIndex_const_val (sz : R1CS.Size) (hx : p + 1 ≤ sz.n_x) (hw : q ≤ sz.n_w) :
    (colIndex sz hx hw (Sum.inl 0)).val = 0 := by
  simp

/-- The padded assignment holds `1` at the constant column, for EVERY padded witness. -/
theorem z_pad_const (sz : R1CS.Size) (hx : p + 1 ≤ sz.n_x) (hw : q ≤ sz.n_w) (v : Fin p → F)
    (wit : R1CS.Witness F sz) :
    R1CS.𝕫 (padStatement (p + 1) q sz (withOne v)) wit (colIndex sz hx hw (Sum.inl 0)) = 1 := by
  rw [z_pad_colIndex]; rfl

/-- In the power-of-two layout the constant column is the all-zero hypercube point. -/
theorem pow2_const_cube :
    (cubeIndex (ℓ := (pow2Params (p + 1) q).ℓ_n)).symm
        (colIndex (pow2Size (p + 1) q) (pow2_hx _ _) (pow2_hw _ _) (Sum.inl 0)) = fun _ => 0 := by
  have h : colIndex (pow2Size (p + 1) q) (pow2_hx _ _) (pow2_hw _ _) (Sum.inl 0) =
      (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ (pow2Params (p + 1) q).ℓ_n)) :=
    Fin.ext (colIndex_const_val _ _ _)
  rw [h, cubeIndex_symm_zero]

/-- Affine system through the full pipeline (pin, concatenate, pad to powers of two), for EVERY
padded witness. -/
theorem affine_pow2_relation_iff (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size (p + 1) q)) :
    R1CS.relation F (pow2Size (p + 1) q) (pow2Statement (withOne v)) (pow2Matrices S.toR1CS) wit ↔
      S.Sat v (pow2Unpad wit) := by
  rw [pow2_relation_iff, toR1CS_sat_iff]

end Const

/-! ## 8. Capstone field specialisations -/

section Capstone

variable {p q : ℕ}

theorem capstone_pow2_relation_iff (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)) :
    R1CS.relation Field128 (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) :=
  pow2_relation_iff cs v wit

theorem capstone_sat_iff_cubeResidual (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ ∀ b, cubeResidual cs v wit b = 0 :=
  sat_iff_cubeResidual cs v wit

theorem capstone_sat_iff_residualMLE_eq_zero (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ residualMLE cs v wit = 0 :=
  sat_iff_residualMLE_eq_zero cs v wit

theorem capstone_sat_withOne_iff (cs : ConstraintSystem (p + 1) q) (v : Fin p → Field128)
    (w : Fin q → Field128) :
    cs.Sat (withOne v) w ↔ (AffineR1CS.ofR1CS cs).Sat v w :=
  sat_withOne_iff cs v w

end Capstone

end Zook.Char2.Capstone.R1CSIndex
