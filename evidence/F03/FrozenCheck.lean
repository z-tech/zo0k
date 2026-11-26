import Bizook.Capstone.Work.F03

/-! F03 frozen-type check: each `example` restates a delivered theorem's exact type by hand and
closes it with the theorem itself. A change of any delivered type breaks this file. -/

open Matrix Bizook.Capstone Bizook.Capstone.R1CSBridge Bizook.Capstone.R1CSIndex

-- 1. residuals
example : ∀ {F : Type} [Field F] {n0 ℓ : Type} [Fintype n0] [Fintype ℓ]
    (cs : Zook.R1CS F n0 ℓ) (v : n0 → F) (w : ℓ → F),
    cs.Sat v w ↔ sqResidual cs v w = 0 := @sat_iff_sqResidual_eq_zero
example : ∀ {R : Type} [CommRing R] (sz : R1CS.Size) (stmt : R1CS.Statement R sz)
    (M : ∀ idx, R1CS.OracleStatement R sz idx) (wit : R1CS.Witness R sz),
    R1CS.relation R sz stmt M wit ↔ arkResidual sz stmt M wit = 0 :=
  @relation_iff_arkResidual_eq_zero

-- 2. concatenation
example : ∀ {R : Type} {p q : ℕ} (cs : Zook.R1CS R (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
    (s t : Fin p ⊕ Fin q),
    toArkMatrices cs idx (finSumFinEquiv s) (finSumFinEquiv t) = selectMatrix cs idx s t :=
  @toArkMatrices_apply
example : ∀ {R : Type} {p q : ℕ} [CommSemiring R] (cs : Zook.R1CS R (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (x : R1CS.Statement R (squareSize p q))
    (wit : R1CS.Witness R (squareSize p q)) (s : Fin p ⊕ Fin q),
    (toArkMatrices cs idx *ᵥ R1CS.𝕫 x wit) (finSumFinEquiv s) =
      (selectMatrix cs idx *ᵥ Sum.elim (ofArkStatement x) (ofArkWitness wit)) s :=
  @toArkMatrices_mulVec_apply
example : ∀ {R : Type} {p q : ℕ} [CommRing R] (cs : Zook.R1CS R (Fin p) (Fin q))
    (x : R1CS.Statement R (squareSize p q)) (wit : R1CS.Witness R (squareSize p q)),
    arkResidual (squareSize p q) x (toArkMatrices cs) wit =
      sqResidual cs (ofArkStatement x) (ofArkWitness wit) ∘ finSumFinEquiv.symm :=
  @arkResidual_toArk

-- 3. generic ArkLib padding
example : ∀ {R : Type} [CommRing R] (sz₁ sz₂ : R1CS.Size), sz₁.n_x ≤ sz₂.n_x →
    ∀ (hw : sz₁.n_w ≤ sz₂.n_w) (stmt : R1CS.Statement R sz₁)
      (M : ∀ idx, R1CS.OracleStatement R sz₁ idx) (wit : R1CS.Witness R sz₂),
      arkResidual sz₂ (R1CS.embedStatement R sz₁ sz₂ stmt) (R1CS.embedMatrices R sz₁ sz₂ M) wit =
        Fin.rightpad sz₂.m 0 (arkResidual sz₁ stmt M (R1CS.pullbackWitness R sz₁ sz₂ hw wit)) :=
  @embed_arkResidual
example : ∀ {R : Type} [CommRing R] (sz₁ sz₂ : R1CS.Size), sz₁.n_x ≤ sz₂.n_x →
    ∀ (hw : sz₁.n_w ≤ sz₂.n_w) (stmt : R1CS.Statement R sz₁)
      (M : ∀ idx, R1CS.OracleStatement R sz₁ idx) (idx : R1CS.MatrixIdx)
      (wit wit' : R1CS.Witness R sz₂),
      R1CS.pullbackWitness R sz₁ sz₂ hw wit = R1CS.pullbackWitness R sz₁ sz₂ hw wit' →
        R1CS.embedMatrices R sz₁ sz₂ M idx *ᵥ R1CS.𝕫 (R1CS.embedStatement R sz₁ sz₂ stmt) wit =
          R1CS.embedMatrices R sz₁ sz₂ M idx *ᵥ R1CS.𝕫 (R1CS.embedStatement R sz₁ sz₂ stmt) wit' :=
  @embed_mulVec_congr

-- 4. square instance padded into any size: index maps
example : ∀ {p q : ℕ} {sz : R1CS.Size} (hm : p + q ≤ sz.m),
    Function.Injective (rowIndex sz hm) := @rowIndex_injective
example : ∀ {p q : ℕ} {sz : R1CS.Size} (hm : p + q ≤ sz.m) (i : Fin sz.m),
    (∃ s, rowIndex sz hm s = i) ↔ i.val < p + q := @exists_rowIndex_iff
example : ∀ {p q : ℕ} {sz : R1CS.Size} (hm : p + q ≤ sz.m) (k : Fin q),
    (rowIndex sz hm (Sum.inr k)).val = p + k.val := @rowIndex_inr_val
example : ∀ {p q : ℕ} {sz : R1CS.Size} (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w),
    Function.Injective (colIndex sz hx hw) := @colIndex_injective
example : ∀ {p q : ℕ} {sz : R1CS.Size} (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (c : Fin sz.n),
    (∃ t, colIndex sz hx hw t = c) ↔ c.val < p ∨ (sz.n_x ≤ c.val ∧ c.val < sz.n_x + q) :=
  @exists_colIndex_iff
example : ∀ {p q : ℕ} {sz : R1CS.Size} (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (k : Fin q),
    (colIndex sz hx hw (Sum.inr k)).val = sz.n_x + k.val := @colIndex_inr_val

-- 4. assignment / entry / product / residual laws (arbitrary enlarged witness)
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (v : Fin p → F) (wit : R1CS.Witness F sz) (t : Fin p ⊕ Fin q),
    R1CS.𝕫 (padStatement p q sz v) wit (colIndex sz hx hw t) =
      Sum.elim v (unpadWitness p q sz hw wit) t := @z_pad_colIndex
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (v : Fin p → F)
    (wit : R1CS.Witness F sz) (c : Fin sz.n),
    p ≤ c.val → c.val < sz.n_x → R1CS.𝕫 (padStatement p q sz v) wit c = 0 := @z_pad_public_pad
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (hm : p + q ≤ sz.m)
    (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (s t : Fin p ⊕ Fin q),
    padMatrices sz cs idx (rowIndex sz hm s) (colIndex sz hx hw t) = selectMatrix cs idx s t :=
  @padMatrices_rowIndex_colIndex
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (cs : Zook.R1CS F (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (i : Fin sz.m), p + q ≤ i.val → padMatrices sz cs idx i = 0 :=
  @padMatrices_row_eq_zero
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w)
    (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (i : Fin sz.m) (c : Fin sz.n),
    (∀ t, colIndex sz hx hw t ≠ c) → padMatrices sz cs idx i c = 0 := @padMatrices_col_eq_zero
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F], p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
      (v : Fin p → F) (wit : R1CS.Witness F sz),
      padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit =
        Fin.rightpad sz.m 0
          ((selectMatrix cs idx *ᵥ Sum.elim v (unpadWitness p q sz hw wit)) ∘
            finSumFinEquiv.symm) := @padMatrices_mulVec
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (hm : p + q ≤ sz.m), p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
      (v : Fin p → F) (wit : R1CS.Witness F sz) (s : Fin p ⊕ Fin q),
      (padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit) (rowIndex sz hm s) =
        (selectMatrix cs idx *ᵥ Sum.elim v (unpadWitness p q sz hw wit)) s :=
  @padMatrices_mulVec_rowIndex
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F], p ≤ sz.n_x → q ≤ sz.n_w →
    ∀ (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx) (v : Fin p → F)
      (wit : R1CS.Witness F sz) (i : Fin sz.m), p + q ≤ i.val →
      (padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit) i = 0 :=
  @padMatrices_mulVec_of_le
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F], p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (idx : R1CS.MatrixIdx)
      (v : Fin p → F) (wit wit' : R1CS.Witness F sz),
      unpadWitness p q sz hw wit = unpadWitness p q sz hw wit' →
        padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit =
          padMatrices sz cs idx *ᵥ R1CS.𝕫 (padStatement p q sz v) wit' :=
  @padMatrices_mulVec_congr
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F], p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
      (wit : R1CS.Witness F sz),
      arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit =
        Fin.rightpad sz.m 0 (sqResidual cs v (unpadWitness p q sz hw wit) ∘ finSumFinEquiv.symm) :=
  @padResidual_eq
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F] (hm : p + q ≤ sz.m), p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
      (wit : R1CS.Witness F sz) (s : Fin p ⊕ Fin q),
      arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit (rowIndex sz hm s) =
        sqResidual cs v (unpadWitness p q sz hw wit) s := @padResidual_rowIndex
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F], p ≤ sz.n_x → q ≤ sz.n_w →
    ∀ (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F) (wit : R1CS.Witness F sz)
      (i : Fin sz.m), p + q ≤ i.val →
      arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit i = 0 := @padResidual_of_le
example : ∀ {p q : ℕ} {sz : R1CS.Size} {F : Type} [Field F], p + q ≤ sz.m → p ≤ sz.n_x →
    ∀ (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
      (wit : R1CS.Witness F sz),
      cs.Sat v (unpadWitness p q sz hw wit) ↔
        arkResidual sz (padStatement p q sz v) (padMatrices sz cs) wit = 0 :=
  @sat_iff_padResidual_eq_zero

-- 5. power-of-two sizes
example : ∀ p q : ℕ, (pow2Params p q).ℓ_m = Nat.clog 2 (p + q) := pow2Params_ℓ_m
example : ∀ p q : ℕ, (pow2Params p q).ℓ_w = Nat.clog 2 (max p q) := pow2Params_ℓ_w
example : ∀ p q : ℕ, (pow2Params p q).ℓ_n = Nat.clog 2 (max p q) + 1 := pow2Params_ℓ_n
example : ∀ p q : ℕ, (pow2Size p q).m = 2 ^ (pow2Params p q).ℓ_m := pow2Size_m
example : ∀ p q : ℕ, (pow2Size p q).n = 2 ^ (pow2Params p q).ℓ_n := pow2Size_n
example : ∀ p q : ℕ, (pow2Size p q).n_w = 2 ^ (pow2Params p q).ℓ_w := pow2Size_n_w
example : ∀ p q : ℕ, (pow2Size p q).n_x = 2 ^ (pow2Params p q).ℓ_w := pow2Size_n_x
example : ∀ p q : ℕ, p + q ≤ (pow2Size p q).m := pow2_hm
example : ∀ p q : ℕ, p ≤ (pow2Size p q).n_x := pow2_hx
example : ∀ p q : ℕ, q ≤ (pow2Size p q).n_w := pow2_hw
example : ∀ p q : ℕ,
    0 < (pow2Size p q).m ∧ 0 < (pow2Size p q).n_x ∧ 0 < (pow2Size p q).n_w := pow2Size_pos
example : ∀ {F : Type} [Field F] {p q : ℕ} (v : Fin p → F),
    pow2Statement (q := q) v = Spartan.embedStatement (squareSize p q) (toArkStatement v) :=
  @pow2Statement_eq_spartan
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)),
    pow2Matrices cs = Spartan.embedMatrices (squareSize p q) (toArkMatrices cs) :=
  @pow2Matrices_eq_spartan
example : ∀ {F : Type} [Field F] {p q : ℕ} (w : Fin q → F),
    pow2Unpad (pow2Witness (p := p) w) = w := @pow2Unpad_pow2Witness
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)),
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) := @pow2_relation_iff
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (w : Fin q → F), cs.Sat v w →
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) (pow2Witness w) :=
  @pow2_relation_of_sat

-- 6. hypercube indexing
example : ∀ {ℓ : ℕ} (b : Fin ℓ → Fin 2),
    (cubeIndex b : ℕ) = ∑ i : Fin ℓ, (b i : ℕ) * 2 ^ (i : ℕ) := @cubeIndex_val
example : ∀ {ℓ : ℕ} (j : Fin (2 ^ ℓ)) (i : Fin ℓ),
    (cubeIndex.symm j i : ℕ) = (j : ℕ) / 2 ^ (i : ℕ) % 2 := @cubeIndex_symm_val
example : ∀ {ℓ : ℕ} (b : Fin ℓ → Fin 2), cubeIndex.symm (cubeIndex b) = b :=
  @cubeIndex_symm_apply_apply
example : ∀ {ℓ : ℕ} (j : Fin (2 ^ ℓ)), cubeIndex (cubeIndex.symm j) = j :=
  @cubeIndex_apply_symm_apply
example : ∀ {ℓ : ℕ} (h : 0 < 2 ^ ℓ), cubeIndex.symm (⟨0, h⟩ : Fin (2 ^ ℓ)) = fun _ => 0 :=
  @cubeIndex_symm_zero
example : ∀ {ℓ : ℕ} (b : Fin ℓ → Fin 2), cubeIndexMSB b = cubeIndex (b ∘ Fin.rev) :=
  @cubeIndexMSB_apply
example : ∀ {ℓ : ℕ} (b : Fin ℓ → Fin 2),
    (cubeIndexMSB b : ℕ) = ∑ i : Fin ℓ, (b i : ℕ) * 2 ^ (ℓ - 1 - (i : ℕ)) := @cubeIndexMSB_val
example : ∀ {R : Type} [NonUnitalNonAssocSemiring R] {a b : ℕ}
    (M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) R) (z : Fin (2 ^ b) → R) (r : Fin a → Fin 2),
    (M *ᵥ z) (cubeIndex r) =
      ∑ c : Fin b → Fin 2, M (cubeIndex r) (cubeIndex c) * z (cubeIndex c) := @mulVec_cubeIndex
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (s : Fin p ⊕ Fin q),
    cubeResidual cs v wit (cubeIndex.symm (rowIndex (pow2Size p q) (pow2_hm p q) s)) =
      sqResidual cs v (pow2Unpad wit) s := @cubeResidual_rowIndex
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (b : Fin (pow2Params p q).ℓ_m → Fin 2),
    p + q ≤ (cubeIndex b : ℕ) → cubeResidual cs v wit b = 0 := @cubeResidual_of_le
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit wit' : R1CS.Witness F (pow2Size p q)),
    pow2Unpad wit = pow2Unpad wit' → cubeResidual cs v wit = cubeResidual cs v wit' :=
  @cubeResidual_congr
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (v : Fin p → F) (wit : R1CS.Witness F (pow2Size p q))
    (r : Fin (pow2Params p q).ℓ_m → Fin 2),
    (pow2Matrices cs idx *ᵥ R1CS.𝕫 (pow2Statement v) wit) (cubeIndex r) =
      ∑ c : Fin (pow2Params p q).ℓ_n → Fin 2,
        pow2Matrices cs idx (cubeIndex r) (cubeIndex c) *
          R1CS.𝕫 (pow2Statement v) wit (cubeIndex c) := @pow2_mulVec_cube
example : ∀ {F : Type} [Field F] {p q : ℕ} (v : Fin p → F) (wit : R1CS.Witness F (pow2Size p q))
    (t : Fin p ⊕ Fin q),
    R1CS.𝕫 (pow2Statement v) wit
        (cubeIndex ((cubeIndex (ℓ := (pow2Params p q).ℓ_n)).symm
          (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) t))) =
      Sum.elim v (pow2Unpad wit) t := @pow2_z_cube
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (s t : Fin p ⊕ Fin q),
    pow2Matrices cs idx
        (cubeIndex ((cubeIndex (ℓ := (pow2Params p q).ℓ_m)).symm
          (rowIndex (pow2Size p q) (pow2_hm p q) s)))
        (cubeIndex ((cubeIndex (ℓ := (pow2Params p q).ℓ_n)).symm
          (colIndex (pow2Size p q) (pow2_hx p q) (pow2_hw p q) t))) =
      selectMatrix cs idx s t := @pow2Matrices_cube
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)),
    cs.Sat v (pow2Unpad wit) ↔ ∀ b, cubeResidual cs v wit b = 0 := @sat_iff_cubeResidual
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)),
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      ∀ b, cubeResidual cs v wit b = 0 := @pow2_relation_iff_cube

-- 6. multilinear residual
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)),
    residualMLE cs v wit = MvPolynomial.MLE' (n := (pow2Params p q).ℓ_m)
      (arkResidual (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit) := @residualMLE_eq_MLE'
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (b : Fin (pow2Params p q).ℓ_m → Fin 2),
    MvPolynomial.eval (fun i => ((b i : ℕ) : F)) (residualMLE cs v wit) =
      cubeResidual cs v wit b := @residualMLE_eval_cube
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) (i : Fin (pow2Params p q).ℓ_m),
    MvPolynomial.degreeOf i (residualMLE cs v wit) ≤ 1 := @residualMLE_degreeOf_le
example : ∀ {F : Type} [Field F] {p q : ℕ} (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)),
    cs.Sat v (pow2Unpad wit) ↔ residualMLE cs v wit = 0 := @sat_iff_residualMLE_eq_zero

-- 7. constant coordinate
example : ∀ {F : Type} {p : ℕ} [One F], Function.Injective (withOne (F := F) (p := p)) :=
  @withOne_injective
example : ∀ {F : Type} {p : ℕ} [One F] (u : Fin (p + 1) → F),
    u = withOne (Fin.tail u) ↔ u 0 = 1 := @eq_withOne_tail_iff
example : ∀ {F ι : Type} {p q : ℕ} (M : Matrix ι (Fin (p + 1) ⊕ Fin q) F),
    homogenize (dropConst M) (constCol M) = M := @homogenize_dropConst
example : ∀ {F ι : Type} {p q : ℕ} (M : Matrix ι (Fin p ⊕ Fin q) F) (a : ι → F),
    dropConst (homogenize M a) = M := @dropConst_homogenize
example : ∀ {F ι : Type} {p q : ℕ} [CommSemiring F] (M : Matrix ι (Fin (p + 1) ⊕ Fin q) F)
    (c : F) (v : Fin p → F) (w : Fin q → F) (i : ι),
    (M *ᵥ Sum.elim (Fin.cons c v) w) i = c * constCol M i + (dropConst M *ᵥ Sum.elim v w) i :=
  @mulVec_cons
example : ∀ {F : Type} {p q : ℕ} (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q),
    AffineR1CS.ofR1CS S.toR1CS = S := @AffineR1CS.ofR1CS_toR1CS
example : ∀ {F : Type} {p q : ℕ} (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)),
    (AffineR1CS.ofR1CS cs).toR1CS = cs := @AffineR1CS.toR1CS_ofR1CS
example : ∀ {F : Type} {p q : ℕ} [Field F] (cs : Zook.R1CS F (Fin (p + 1)) (Fin q)) (c : F)
    (v : Fin p → F) (w : Fin q → F),
    cs.Sat (Fin.cons c v) w ↔
      ∀ i, (c * constCol cs.A i + (dropConst cs.A *ᵥ Sum.elim v w) i) *
          (c * constCol cs.B i + (dropConst cs.B *ᵥ Sum.elim v w) i) =
        c * constCol cs.C i + (dropConst cs.C *ᵥ Sum.elim v w) i := @sat_cons_iff
example : ∀ {F : Type} {p q : ℕ} [Field F] (cs : Zook.R1CS F (Fin (p + 1)) (Fin q))
    (v : Fin p → F) (w : Fin q → F),
    cs.Sat (withOne v) w ↔ (AffineR1CS.ofR1CS cs).Sat v w := @sat_withOne_iff
example : ∀ {F : Type} {p q : ℕ} [Field F] (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q)
    (v : Fin p → F) (w : Fin q → F),
    S.toR1CS.Sat (withOne v) w ↔ S.Sat v w := @toR1CS_sat_iff
example : ∀ {F : Type} {p q : ℕ} [Field F] (cs : Zook.R1CS F (Fin (p + 1)) (Fin q))
    (u : Fin (p + 1) → F), u 0 = 1 → ∀ (w : Fin q → F),
    cs.Sat u w ↔ (AffineR1CS.ofR1CS cs).Sat (Fin.tail u) w := @sat_of_pinned_iff
example : ∀ {F : Type} [Field F],
    ∃ S : AffineR1CS F (Fin (0 + 1) ⊕ Fin 0) 0 0,
      (∀ v w, ¬ S.Sat v w) ∧ ∀ v w, S.toR1CS.Sat (Fin.cons 0 v) w := @pin_required
example : ∀ {F : Type} {p q : ℕ} [Field F] (sz : R1CS.Size) (hx : p + 1 ≤ sz.n_x)
    (hw : q ≤ sz.n_w) (v : Fin p → F) (wit : R1CS.Witness F sz),
    R1CS.𝕫 (padStatement (p + 1) q sz (withOne v)) wit (colIndex sz hx hw (Sum.inl 0)) = 1 :=
  @z_pad_const
example : ∀ {p q : ℕ},
    (cubeIndex (ℓ := (pow2Params (p + 1) q).ℓ_n)).symm
        (colIndex (pow2Size (p + 1) q) (pow2_hx _ _) (pow2_hw _ _) (Sum.inl 0)) = fun _ => 0 :=
  @pow2_const_cube
example : ∀ {F : Type} {p q : ℕ} [Field F] (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q)
    (v : Fin p → F) (wit : R1CS.Witness F (pow2Size (p + 1) q)),
    R1CS.relation F (pow2Size (p + 1) q) (pow2Statement (withOne v)) (pow2Matrices S.toR1CS) wit ↔
      S.Sat v (pow2Unpad wit) := @affine_pow2_relation_iff

-- 8. capstone field
example : ∀ {p q : ℕ} (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)),
    R1CS.relation Field128 (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) := @capstone_pow2_relation_iff
example : ∀ {p q : ℕ} (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)),
    cs.Sat v (pow2Unpad wit) ↔ ∀ b, cubeResidual cs v wit b = 0 := @capstone_sat_iff_cubeResidual
example : ∀ {p q : ℕ} (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)),
    cs.Sat v (pow2Unpad wit) ↔ residualMLE cs v wit = 0 := @capstone_sat_iff_residualMLE_eq_zero
example : ∀ {p q : ℕ} (cs : ConstraintSystem (p + 1) q) (v : Fin p → Field128)
    (w : Fin q → Field128),
    cs.Sat (withOne v) w ↔ (AffineR1CS.ofR1CS cs).Sat v w := @capstone_sat_withOne_iff
