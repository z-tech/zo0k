import Bizook.Capstone.Work.F02

/-! F02 audit: exact types and transitive axioms of every delivered declaration. -/

open Bizook.Capstone.R1CSBridge

#check @Bizook.Capstone.R1CSBridge.z_castAdd
#print axioms Bizook.Capstone.R1CSBridge.z_castAdd
#check @Bizook.Capstone.R1CSBridge.z_natAdd
#print axioms Bizook.Capstone.R1CSBridge.z_natAdd
#check @Bizook.Capstone.R1CSBridge.squareSize_n_x
#print axioms Bizook.Capstone.R1CSBridge.squareSize_n_x
#check @Bizook.Capstone.R1CSBridge.ofArkStatement_toArkStatement
#print axioms Bizook.Capstone.R1CSBridge.ofArkStatement_toArkStatement
#check @Bizook.Capstone.R1CSBridge.toArkStatement_ofArkStatement
#print axioms Bizook.Capstone.R1CSBridge.toArkStatement_ofArkStatement
#check @Bizook.Capstone.R1CSBridge.statementEquiv
#print axioms Bizook.Capstone.R1CSBridge.statementEquiv
#check @Bizook.Capstone.R1CSBridge.toArkStatement_injective
#print axioms Bizook.Capstone.R1CSBridge.toArkStatement_injective
#check @Bizook.Capstone.R1CSBridge.ofArkWitness_toArkWitness
#print axioms Bizook.Capstone.R1CSBridge.ofArkWitness_toArkWitness
#check @Bizook.Capstone.R1CSBridge.toArkWitness_ofArkWitness
#print axioms Bizook.Capstone.R1CSBridge.toArkWitness_ofArkWitness
#check @Bizook.Capstone.R1CSBridge.z_toArk
#print axioms Bizook.Capstone.R1CSBridge.z_toArk
#check @Bizook.Capstone.R1CSBridge.z_toArk_comp
#print axioms Bizook.Capstone.R1CSBridge.z_toArk_comp
#check @Bizook.Capstone.R1CSBridge.toArkMatrices_mulVec
#print axioms Bizook.Capstone.R1CSBridge.toArkMatrices_mulVec
#check @Bizook.Capstone.R1CSBridge.toArkMatrices_mulVec'
#print axioms Bizook.Capstone.R1CSBridge.toArkMatrices_mulVec'
#check @Bizook.Capstone.R1CSBridge.relation_iff_sat
#print axioms Bizook.Capstone.R1CSBridge.relation_iff_sat
#check @Bizook.Capstone.R1CSBridge.toArk_relation_iff
#print axioms Bizook.Capstone.R1CSBridge.toArk_relation_iff
#check @Bizook.Capstone.R1CSBridge.relation_of_sat
#print axioms Bizook.Capstone.R1CSBridge.relation_of_sat
#check @Bizook.Capstone.R1CSBridge.sat_of_relation
#print axioms Bizook.Capstone.R1CSBridge.sat_of_relation
#check @Bizook.Capstone.R1CSBridge.squareSize_n_x_le
#print axioms Bizook.Capstone.R1CSBridge.squareSize_n_x_le
#check @Bizook.Capstone.R1CSBridge.padded_relation_iff
#print axioms Bizook.Capstone.R1CSBridge.padded_relation_iff
#check @Bizook.Capstone.R1CSBridge.padded_relation_of_sat
#print axioms Bizook.Capstone.R1CSBridge.padded_relation_of_sat
#check @Bizook.Capstone.R1CSBridge.padded_sat_of_relation
#print axioms Bizook.Capstone.R1CSBridge.padded_sat_of_relation
#check @Bizook.Capstone.R1CSBridge.unpadWitness_padWitness
#print axioms Bizook.Capstone.R1CSBridge.unpadWitness_padWitness
#check @Bizook.Capstone.R1CSBridge.unpadStatement_padStatement
#print axioms Bizook.Capstone.R1CSBridge.unpadStatement_padStatement
#check @Bizook.Capstone.R1CSBridge.padStatement_injective
#print axioms Bizook.Capstone.R1CSBridge.padStatement_injective
#check @Bizook.Capstone.R1CSBridge.capstone_relation_iff
#print axioms Bizook.Capstone.R1CSBridge.capstone_relation_iff
#check @Bizook.Capstone.R1CSBridge.capstone_sat_of_relation
#print axioms Bizook.Capstone.R1CSBridge.capstone_sat_of_relation
#check @Bizook.Capstone.R1CSBridge.capstone_relation_of_sat
#print axioms Bizook.Capstone.R1CSBridge.capstone_relation_of_sat
#check @Bizook.Capstone.R1CSBridge.capstone_padded_relation_iff
#print axioms Bizook.Capstone.R1CSBridge.capstone_padded_relation_iff

-- data definitions (types and bodies)
#print Bizook.Capstone.R1CSBridge.squareSize
#print axioms Bizook.Capstone.R1CSBridge.squareSize
#print Bizook.Capstone.R1CSBridge.toArkStatement
#print axioms Bizook.Capstone.R1CSBridge.toArkStatement
#print Bizook.Capstone.R1CSBridge.ofArkStatement
#print axioms Bizook.Capstone.R1CSBridge.ofArkStatement
#print Bizook.Capstone.R1CSBridge.toArkWitness
#print axioms Bizook.Capstone.R1CSBridge.toArkWitness
#print Bizook.Capstone.R1CSBridge.ofArkWitness
#print axioms Bizook.Capstone.R1CSBridge.ofArkWitness
#print Bizook.Capstone.R1CSBridge.selectMatrix
#print axioms Bizook.Capstone.R1CSBridge.selectMatrix
#print Bizook.Capstone.R1CSBridge.toArkMatrices
#print axioms Bizook.Capstone.R1CSBridge.toArkMatrices
#print Bizook.Capstone.R1CSBridge.padStatement
#print axioms Bizook.Capstone.R1CSBridge.padStatement
#print Bizook.Capstone.R1CSBridge.padMatrices
#print axioms Bizook.Capstone.R1CSBridge.padMatrices
#print Bizook.Capstone.R1CSBridge.padWitness
#print axioms Bizook.Capstone.R1CSBridge.padWitness
#print Bizook.Capstone.R1CSBridge.unpadWitness
#print axioms Bizook.Capstone.R1CSBridge.unpadWitness
#print Bizook.Capstone.R1CSBridge.unpadStatement
#print axioms Bizook.Capstone.R1CSBridge.unpadStatement

-- reused ArkLib declarations (51a35e41)
#check @R1CS.relation_embed_iff
#print axioms R1CS.relation_embed_iff
#check @R1CS.pullbackWitness_embedWitness
#print axioms R1CS.pullbackWitness_embedWitness
#check @R1CS.embed_preserves_relation
#print axioms R1CS.embed_preserves_relation
-- unchanged targets
#print Zook.R1CS.Sat
#print R1CS.relation
#print Bizook.Capstone.ConstraintSystem
