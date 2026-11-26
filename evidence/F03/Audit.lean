import Bizook.Capstone.Work.F03

/-! F03 audit: exact types and transitive axioms of every delivered declaration. -/

#check @Bizook.Capstone.R1CSIndex.sqResidual
#print axioms Bizook.Capstone.R1CSIndex.sqResidual
#check @Bizook.Capstone.R1CSIndex.sat_iff_sqResidual_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.sat_iff_sqResidual_eq_zero
#check @Bizook.Capstone.R1CSIndex.arkResidual
#print axioms Bizook.Capstone.R1CSIndex.arkResidual
#check @Bizook.Capstone.R1CSIndex.relation_iff_arkResidual_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.relation_iff_arkResidual_eq_zero
#check @Bizook.Capstone.R1CSIndex.toArkMatrices_apply
#print axioms Bizook.Capstone.R1CSIndex.toArkMatrices_apply
#check @Bizook.Capstone.R1CSIndex.toArkMatrices_mulVec_apply
#print axioms Bizook.Capstone.R1CSIndex.toArkMatrices_mulVec_apply
#check @Bizook.Capstone.R1CSIndex.arkResidual_toArk
#print axioms Bizook.Capstone.R1CSIndex.arkResidual_toArk
#check @Bizook.Capstone.R1CSIndex.embed_arkResidual
#print axioms Bizook.Capstone.R1CSIndex.embed_arkResidual
#check @Bizook.Capstone.R1CSIndex.embed_mulVec_congr
#print axioms Bizook.Capstone.R1CSIndex.embed_mulVec_congr
#check @Bizook.Capstone.R1CSIndex.rowIndex
#print axioms Bizook.Capstone.R1CSIndex.rowIndex
#check @Bizook.Capstone.R1CSIndex.colIndex
#print axioms Bizook.Capstone.R1CSIndex.colIndex
#check @Bizook.Capstone.R1CSIndex.rowIndex_inl_val
#print axioms Bizook.Capstone.R1CSIndex.rowIndex_inl_val
#check @Bizook.Capstone.R1CSIndex.rowIndex_inr_val
#print axioms Bizook.Capstone.R1CSIndex.rowIndex_inr_val
#check @Bizook.Capstone.R1CSIndex.rowIndex_injective
#print axioms Bizook.Capstone.R1CSIndex.rowIndex_injective
#check @Bizook.Capstone.R1CSIndex.exists_rowIndex_iff
#print axioms Bizook.Capstone.R1CSIndex.exists_rowIndex_iff
#check @Bizook.Capstone.R1CSIndex.colIndex_inl_val
#print axioms Bizook.Capstone.R1CSIndex.colIndex_inl_val
#check @Bizook.Capstone.R1CSIndex.colIndex_inr_val
#print axioms Bizook.Capstone.R1CSIndex.colIndex_inr_val
#check @Bizook.Capstone.R1CSIndex.colIndex_injective
#print axioms Bizook.Capstone.R1CSIndex.colIndex_injective
#check @Bizook.Capstone.R1CSIndex.exists_colIndex_iff
#print axioms Bizook.Capstone.R1CSIndex.exists_colIndex_iff
#check @Bizook.Capstone.R1CSIndex.z_pad_colIndex
#print axioms Bizook.Capstone.R1CSIndex.z_pad_colIndex
#check @Bizook.Capstone.R1CSIndex.z_pad_public_pad
#print axioms Bizook.Capstone.R1CSIndex.z_pad_public_pad
#check @Bizook.Capstone.R1CSIndex.padMatrices_rowIndex_colIndex
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_rowIndex_colIndex
#check @Bizook.Capstone.R1CSIndex.padMatrices_row_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_row_eq_zero
#check @Bizook.Capstone.R1CSIndex.padMatrices_col_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_col_eq_zero
#check @Bizook.Capstone.R1CSIndex.padMatrices_mulVec
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_mulVec
#check @Bizook.Capstone.R1CSIndex.padMatrices_mulVec_rowIndex
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_mulVec_rowIndex
#check @Bizook.Capstone.R1CSIndex.padMatrices_mulVec_of_le
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_mulVec_of_le
#check @Bizook.Capstone.R1CSIndex.padMatrices_mulVec_congr
#print axioms Bizook.Capstone.R1CSIndex.padMatrices_mulVec_congr
#check @Bizook.Capstone.R1CSIndex.padResidual_eq
#print axioms Bizook.Capstone.R1CSIndex.padResidual_eq
#check @Bizook.Capstone.R1CSIndex.padResidual_rowIndex
#print axioms Bizook.Capstone.R1CSIndex.padResidual_rowIndex
#check @Bizook.Capstone.R1CSIndex.padResidual_of_le
#print axioms Bizook.Capstone.R1CSIndex.padResidual_of_le
#check @Bizook.Capstone.R1CSIndex.sat_iff_padResidual_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.sat_iff_padResidual_eq_zero
#check @Bizook.Capstone.R1CSIndex.pow2Params
#print axioms Bizook.Capstone.R1CSIndex.pow2Params
#check @Bizook.Capstone.R1CSIndex.pow2Size
#print axioms Bizook.Capstone.R1CSIndex.pow2Size
#check @Bizook.Capstone.R1CSIndex.pow2Params_ℓ_m
#print axioms Bizook.Capstone.R1CSIndex.pow2Params_ℓ_m
#check @Bizook.Capstone.R1CSIndex.pow2Params_ℓ_w
#print axioms Bizook.Capstone.R1CSIndex.pow2Params_ℓ_w
#check @Bizook.Capstone.R1CSIndex.pow2Params_ℓ_n
#print axioms Bizook.Capstone.R1CSIndex.pow2Params_ℓ_n
#check @Bizook.Capstone.R1CSIndex.pow2Size_m
#print axioms Bizook.Capstone.R1CSIndex.pow2Size_m
#check @Bizook.Capstone.R1CSIndex.pow2Size_n
#print axioms Bizook.Capstone.R1CSIndex.pow2Size_n
#check @Bizook.Capstone.R1CSIndex.pow2Size_n_w
#print axioms Bizook.Capstone.R1CSIndex.pow2Size_n_w
#check @Bizook.Capstone.R1CSIndex.pow2Size_n_x
#print axioms Bizook.Capstone.R1CSIndex.pow2Size_n_x
#check @Bizook.Capstone.R1CSIndex.pow2_hm
#print axioms Bizook.Capstone.R1CSIndex.pow2_hm
#check @Bizook.Capstone.R1CSIndex.pow2_hx
#print axioms Bizook.Capstone.R1CSIndex.pow2_hx
#check @Bizook.Capstone.R1CSIndex.pow2_hw
#print axioms Bizook.Capstone.R1CSIndex.pow2_hw
#check @Bizook.Capstone.R1CSIndex.pow2Size_pos
#print axioms Bizook.Capstone.R1CSIndex.pow2Size_pos
#check @Bizook.Capstone.R1CSIndex.pow2Statement
#print axioms Bizook.Capstone.R1CSIndex.pow2Statement
#check @Bizook.Capstone.R1CSIndex.pow2Matrices
#print axioms Bizook.Capstone.R1CSIndex.pow2Matrices
#check @Bizook.Capstone.R1CSIndex.pow2Witness
#print axioms Bizook.Capstone.R1CSIndex.pow2Witness
#check @Bizook.Capstone.R1CSIndex.pow2Unpad
#print axioms Bizook.Capstone.R1CSIndex.pow2Unpad
#check @Bizook.Capstone.R1CSIndex.pow2Statement_eq_spartan
#print axioms Bizook.Capstone.R1CSIndex.pow2Statement_eq_spartan
#check @Bizook.Capstone.R1CSIndex.pow2Matrices_eq_spartan
#print axioms Bizook.Capstone.R1CSIndex.pow2Matrices_eq_spartan
#check @Bizook.Capstone.R1CSIndex.pow2Witness_eq_spartan
#print axioms Bizook.Capstone.R1CSIndex.pow2Witness_eq_spartan
#check @Bizook.Capstone.R1CSIndex.pow2Unpad_eq_spartan
#print axioms Bizook.Capstone.R1CSIndex.pow2Unpad_eq_spartan
#check @Bizook.Capstone.R1CSIndex.pow2Unpad_pow2Witness
#print axioms Bizook.Capstone.R1CSIndex.pow2Unpad_pow2Witness
#check @Bizook.Capstone.R1CSIndex.pow2_relation_iff
#print axioms Bizook.Capstone.R1CSIndex.pow2_relation_iff
#check @Bizook.Capstone.R1CSIndex.pow2_relation_of_sat
#print axioms Bizook.Capstone.R1CSIndex.pow2_relation_of_sat
#check @Bizook.Capstone.R1CSIndex.cubeIndex
#print axioms Bizook.Capstone.R1CSIndex.cubeIndex
#check @Bizook.Capstone.R1CSIndex.cubeIndex_val
#print axioms Bizook.Capstone.R1CSIndex.cubeIndex_val
#check @Bizook.Capstone.R1CSIndex.cubeIndex_symm_val
#print axioms Bizook.Capstone.R1CSIndex.cubeIndex_symm_val
#check @Bizook.Capstone.R1CSIndex.cubeIndex_symm_apply_apply
#print axioms Bizook.Capstone.R1CSIndex.cubeIndex_symm_apply_apply
#check @Bizook.Capstone.R1CSIndex.cubeIndex_apply_symm_apply
#print axioms Bizook.Capstone.R1CSIndex.cubeIndex_apply_symm_apply
#check @Bizook.Capstone.R1CSIndex.cubeIndex_symm_zero
#print axioms Bizook.Capstone.R1CSIndex.cubeIndex_symm_zero
#check @Bizook.Capstone.R1CSIndex.cubeIndexMSB
#print axioms Bizook.Capstone.R1CSIndex.cubeIndexMSB
#check @Bizook.Capstone.R1CSIndex.cubeIndexMSB_apply
#print axioms Bizook.Capstone.R1CSIndex.cubeIndexMSB_apply
#check @Bizook.Capstone.R1CSIndex.cubeIndexMSB_val
#print axioms Bizook.Capstone.R1CSIndex.cubeIndexMSB_val
#check @Bizook.Capstone.R1CSIndex.mulVec_cubeIndex
#print axioms Bizook.Capstone.R1CSIndex.mulVec_cubeIndex
#check @Bizook.Capstone.R1CSIndex.cubeResidual
#print axioms Bizook.Capstone.R1CSIndex.cubeResidual
#check @Bizook.Capstone.R1CSIndex.cubeResidual_eq
#print axioms Bizook.Capstone.R1CSIndex.cubeResidual_eq
#check @Bizook.Capstone.R1CSIndex.cubeResidual_rowIndex
#print axioms Bizook.Capstone.R1CSIndex.cubeResidual_rowIndex
#check @Bizook.Capstone.R1CSIndex.cubeResidual_of_le
#print axioms Bizook.Capstone.R1CSIndex.cubeResidual_of_le
#check @Bizook.Capstone.R1CSIndex.cubeResidual_congr
#print axioms Bizook.Capstone.R1CSIndex.cubeResidual_congr
#check @Bizook.Capstone.R1CSIndex.pow2_mulVec_cube
#print axioms Bizook.Capstone.R1CSIndex.pow2_mulVec_cube
#check @Bizook.Capstone.R1CSIndex.pow2_z_cube
#print axioms Bizook.Capstone.R1CSIndex.pow2_z_cube
#check @Bizook.Capstone.R1CSIndex.pow2Matrices_cube
#print axioms Bizook.Capstone.R1CSIndex.pow2Matrices_cube
#check @Bizook.Capstone.R1CSIndex.sat_iff_cubeResidual
#print axioms Bizook.Capstone.R1CSIndex.sat_iff_cubeResidual
#check @Bizook.Capstone.R1CSIndex.pow2_relation_iff_cube
#print axioms Bizook.Capstone.R1CSIndex.pow2_relation_iff_cube
#check @Bizook.Capstone.R1CSIndex.residualMLE
#print axioms Bizook.Capstone.R1CSIndex.residualMLE
#check @Bizook.Capstone.R1CSIndex.residualMLE_eq_MLE'
#print axioms Bizook.Capstone.R1CSIndex.residualMLE_eq_MLE'
#check @Bizook.Capstone.R1CSIndex.residualMLE_eval_cube
#print axioms Bizook.Capstone.R1CSIndex.residualMLE_eval_cube
#check @Bizook.Capstone.R1CSIndex.residualMLE_degreeOf_le
#print axioms Bizook.Capstone.R1CSIndex.residualMLE_degreeOf_le
#check @Bizook.Capstone.R1CSIndex.sat_iff_residualMLE_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.sat_iff_residualMLE_eq_zero
#check @Bizook.Capstone.R1CSIndex.withOne
#print axioms Bizook.Capstone.R1CSIndex.withOne
#check @Bizook.Capstone.R1CSIndex.withOne_zero
#print axioms Bizook.Capstone.R1CSIndex.withOne_zero
#check @Bizook.Capstone.R1CSIndex.withOne_succ
#print axioms Bizook.Capstone.R1CSIndex.withOne_succ
#check @Bizook.Capstone.R1CSIndex.tail_withOne
#print axioms Bizook.Capstone.R1CSIndex.tail_withOne
#check @Bizook.Capstone.R1CSIndex.withOne_injective
#print axioms Bizook.Capstone.R1CSIndex.withOne_injective
#check @Bizook.Capstone.R1CSIndex.eq_withOne_tail_iff
#print axioms Bizook.Capstone.R1CSIndex.eq_withOne_tail_iff
#check @Bizook.Capstone.R1CSIndex.constCol
#print axioms Bizook.Capstone.R1CSIndex.constCol
#check @Bizook.Capstone.R1CSIndex.dropConst
#print axioms Bizook.Capstone.R1CSIndex.dropConst
#check @Bizook.Capstone.R1CSIndex.homogenize
#print axioms Bizook.Capstone.R1CSIndex.homogenize
#check @Bizook.Capstone.R1CSIndex.dropConst_homogenize
#print axioms Bizook.Capstone.R1CSIndex.dropConst_homogenize
#check @Bizook.Capstone.R1CSIndex.constCol_homogenize
#print axioms Bizook.Capstone.R1CSIndex.constCol_homogenize
#check @Bizook.Capstone.R1CSIndex.homogenize_dropConst
#print axioms Bizook.Capstone.R1CSIndex.homogenize_dropConst
#check @Bizook.Capstone.R1CSIndex.mulVec_cons
#print axioms Bizook.Capstone.R1CSIndex.mulVec_cons
#check @Bizook.Capstone.R1CSIndex.AffineR1CS
#print axioms Bizook.Capstone.R1CSIndex.AffineR1CS
#check @Bizook.Capstone.R1CSIndex.AffineR1CS.Sat
#print axioms Bizook.Capstone.R1CSIndex.AffineR1CS.Sat
#check @Bizook.Capstone.R1CSIndex.AffineR1CS.toR1CS
#print axioms Bizook.Capstone.R1CSIndex.AffineR1CS.toR1CS
#check @Bizook.Capstone.R1CSIndex.AffineR1CS.ofR1CS
#print axioms Bizook.Capstone.R1CSIndex.AffineR1CS.ofR1CS
#check @Bizook.Capstone.R1CSIndex.AffineR1CS.ofR1CS_toR1CS
#print axioms Bizook.Capstone.R1CSIndex.AffineR1CS.ofR1CS_toR1CS
#check @Bizook.Capstone.R1CSIndex.AffineR1CS.toR1CS_ofR1CS
#print axioms Bizook.Capstone.R1CSIndex.AffineR1CS.toR1CS_ofR1CS
#check @Bizook.Capstone.R1CSIndex.sat_cons_iff
#print axioms Bizook.Capstone.R1CSIndex.sat_cons_iff
#check @Bizook.Capstone.R1CSIndex.sat_withOne_iff
#print axioms Bizook.Capstone.R1CSIndex.sat_withOne_iff
#check @Bizook.Capstone.R1CSIndex.toR1CS_sat_iff
#print axioms Bizook.Capstone.R1CSIndex.toR1CS_sat_iff
#check @Bizook.Capstone.R1CSIndex.sat_of_pinned_iff
#print axioms Bizook.Capstone.R1CSIndex.sat_of_pinned_iff
#check @Bizook.Capstone.R1CSIndex.pin_required
#print axioms Bizook.Capstone.R1CSIndex.pin_required
#check @Bizook.Capstone.R1CSIndex.colIndex_const_val
#print axioms Bizook.Capstone.R1CSIndex.colIndex_const_val
#check @Bizook.Capstone.R1CSIndex.z_pad_const
#print axioms Bizook.Capstone.R1CSIndex.z_pad_const
#check @Bizook.Capstone.R1CSIndex.pow2_const_cube
#print axioms Bizook.Capstone.R1CSIndex.pow2_const_cube
#check @Bizook.Capstone.R1CSIndex.affine_pow2_relation_iff
#print axioms Bizook.Capstone.R1CSIndex.affine_pow2_relation_iff
#check @Bizook.Capstone.R1CSIndex.capstone_pow2_relation_iff
#print axioms Bizook.Capstone.R1CSIndex.capstone_pow2_relation_iff
#check @Bizook.Capstone.R1CSIndex.capstone_sat_iff_cubeResidual
#print axioms Bizook.Capstone.R1CSIndex.capstone_sat_iff_cubeResidual
#check @Bizook.Capstone.R1CSIndex.capstone_sat_iff_residualMLE_eq_zero
#print axioms Bizook.Capstone.R1CSIndex.capstone_sat_iff_residualMLE_eq_zero
#check @Bizook.Capstone.R1CSIndex.capstone_sat_withOne_iff
#print axioms Bizook.Capstone.R1CSIndex.capstone_sat_withOne_iff
