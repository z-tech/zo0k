import Bizook.Capstone.Work.C00

/-! C00 audit: exact types and transitive axioms of every declaration in
`Bizook/Capstone/Work/C00.lean` (namespace `Bizook.Capstone.C00`). -/

#check @Bizook.Capstone.C00.span_eq_sum_testBit
#print axioms Bizook.Capstone.C00.span_eq_sum_testBit
#check @Bizook.Capstone.C00.address_addressEquiv_symm
#print axioms Bizook.Capstone.C00.address_addressEquiv_symm
#check @Bizook.Capstone.C00.c00dom
#print axioms Bizook.Capstone.C00.c00dom
#check @Bizook.Capstone.C00.log_pow2
#print axioms Bizook.Capstone.C00.log_pow2
#check @Bizook.Capstone.C00.rsFam_apply
#print axioms Bizook.Capstone.C00.rsFam_apply
#check @Bizook.Capstone.C00.c00spec
#print axioms Bizook.Capstone.C00.c00spec
#check @Bizook.Capstone.C00.c00enc
#print axioms Bizook.Capstone.C00.c00enc
#check @Bizook.Capstone.C00.encL
#print axioms Bizook.Capstone.C00.encL
#check @Bizook.Capstone.C00.encL_apply
#print axioms Bizook.Capstone.C00.encL_apply
#check @Bizook.Capstone.C00.encInterL
#print axioms Bizook.Capstone.C00.encInterL
#check @Bizook.Capstone.C00.encInterL_apply
#print axioms Bizook.Capstone.C00.encInterL_apply
#check @Bizook.Capstone.C00.encInter_row
#print axioms Bizook.Capstone.C00.encInter_row
#check @Bizook.Capstone.C00.card_rowAlphabet
#print axioms Bizook.Capstone.C00.card_rowAlphabet
#check @Bizook.Capstone.C00.levelCode_enc
#print axioms Bizook.Capstone.C00.levelCode_enc
#check @Bizook.Capstone.C00.auxCode_enc
#print axioms Bizook.Capstone.C00.auxCode_enc
#check @Bizook.Capstone.C00.rsEncL
#print axioms Bizook.Capstone.C00.rsEncL
#check @Bizook.Capstone.C00.rsEncL_apply
#print axioms Bizook.Capstone.C00.rsEncL_apply
#check @Bizook.Capstone.C00.assemble
#print axioms Bizook.Capstone.C00.assemble
#check @Bizook.Capstone.C00.assemble_bodyPos
#print axioms Bizook.Capstone.C00.assemble_bodyPos
#check @Bizook.Capstone.C00.assemble_padPos
#print axioms Bizook.Capstone.C00.assemble_padPos
#check @Bizook.Capstone.C00.assemble_carriedPos
#print axioms Bizook.Capstone.C00.assemble_carriedPos
#check @Bizook.Capstone.C00.colSplit
#print axioms Bizook.Capstone.C00.colSplit
#check @Bizook.Capstone.C00.colSplit_symm_apply
#print axioms Bizook.Capstone.C00.colSplit_symm_apply
#check @Bizook.Capstone.C00.colSplit_apply
#print axioms Bizook.Capstone.C00.colSplit_apply
#check @Bizook.Capstone.C00.layoutCol_eq_assemble
#print axioms Bizook.Capstone.C00.layoutCol_eq_assemble
#check @Bizook.Capstone.C00.levelCode_pad_region
#print axioms Bizook.Capstone.C00.levelCode_pad_region
#check @Bizook.Capstone.C00.auxSrc
#print axioms Bizook.Capstone.C00.auxSrc
#check @Bizook.Capstone.C00.K2_eq
#print axioms Bizook.Capstone.C00.K2_eq
#check @Bizook.Capstone.C00.auxSrcPos
#print axioms Bizook.Capstone.C00.auxSrcPos
#check @Bizook.Capstone.C00.auxAssemble
#print axioms Bizook.Capstone.C00.auxAssemble
#check @Bizook.Capstone.C00.auxAssemble_w2PadPos
#print axioms Bizook.Capstone.C00.auxAssemble_w2PadPos
#check @Bizook.Capstone.C00.auxAssemble_auxSrcPos
#print axioms Bizook.Capstone.C00.auxAssemble_auxSrcPos
#check @Bizook.Capstone.C00.auxSplit
#print axioms Bizook.Capstone.C00.auxSplit
#check @Bizook.Capstone.C00.auxSplit_symm_apply
#print axioms Bizook.Capstone.C00.auxSplit_symm_apply
#check @Bizook.Capstone.C00.auxCode_pad_region
#print axioms Bizook.Capstone.C00.auxCode_pad_region
#check @Bizook.Capstone.C00.levelEncSplit
#print axioms Bizook.Capstone.C00.levelEncSplit
#check @Bizook.Capstone.C00.levelEncSplit_apply
#print axioms Bizook.Capstone.C00.levelEncSplit_apply
#check @Bizook.Capstone.C00.levelEncSplit_affine
#print axioms Bizook.Capstone.C00.levelEncSplit_affine
#check @Bizook.Capstone.C00.levelEncSplit_slice
#print axioms Bizook.Capstone.C00.levelEncSplit_slice
#check @Bizook.Capstone.C00.range_levelEncSplit
#print axioms Bizook.Capstone.C00.range_levelEncSplit
#check @Bizook.Capstone.C00.auxEncSplit
#print axioms Bizook.Capstone.C00.auxEncSplit
#check @Bizook.Capstone.C00.auxEncSplit_apply
#print axioms Bizook.Capstone.C00.auxEncSplit_apply
#check @Bizook.Capstone.C00.auxEncSplit_affine
#print axioms Bizook.Capstone.C00.auxEncSplit_affine
#check @Bizook.Capstone.C00.range_auxEncSplit
#print axioms Bizook.Capstone.C00.range_auxEncSplit
#check @Bizook.Capstone.C00.rsDom
#print axioms Bizook.Capstone.C00.rsDom
#check @Bizook.Capstone.C00.levelDom
#print axioms Bizook.Capstone.C00.levelDom
#check @Bizook.Capstone.C00.auxDom
#print axioms Bizook.Capstone.C00.auxDom
#check @Bizook.Capstone.C00.rsFam_eq_levelDom
#print axioms Bizook.Capstone.C00.rsFam_eq_levelDom
#check @Bizook.Capstone.C00.rsFam_eq_auxDom
#print axioms Bizook.Capstone.C00.rsFam_eq_auxDom
#check @Bizook.Capstone.C00.rsDom_injective
#print axioms Bizook.Capstone.C00.rsDom_injective
#check @Bizook.Capstone.C00.rsDom_injective_of_normalizers
#print axioms Bizook.Capstone.C00.rsDom_injective_of_normalizers
#check @Bizook.Capstone.C00.domN_injOn
#print axioms Bizook.Capstone.C00.domN_injOn
#check @Bizook.Capstone.C00.levelDom_injective
#print axioms Bizook.Capstone.C00.levelDom_injective
#check @Bizook.Capstone.C00.auxDom_injective
#print axioms Bizook.Capstone.C00.auxDom_injective
#check @Bizook.Capstone.C00.card_image_levelDom
#print axioms Bizook.Capstone.C00.card_image_levelDom
#check @Bizook.Capstone.C00.card_image_auxDom
#print axioms Bizook.Capstone.C00.card_image_auxDom
#check @Bizook.Capstone.C00.levelDomEmb
#print axioms Bizook.Capstone.C00.levelDomEmb
#check @Bizook.Capstone.C00.auxDomEmb
#print axioms Bizook.Capstone.C00.auxDomEmb
#check @Bizook.Capstone.C00.rsParams_levelDom_injective
#print axioms Bizook.Capstone.C00.rsParams_levelDom_injective
#check @Bizook.Capstone.C00.rsParams_auxDom_injective
#print axioms Bizook.Capstone.C00.rsParams_auxDom_injective
#check @Bizook.Capstone.C00.enc_rsFam_eq_transform
#print axioms Bizook.Capstone.C00.enc_rsFam_eq_transform
#check @Bizook.Capstone.C00.enc_rsFam_eq_transform_zeroExtend
#print axioms Bizook.Capstone.C00.enc_rsFam_eq_transform_zeroExtend
#check @Bizook.Capstone.C00.target
#print axioms Bizook.Capstone.C00.target
