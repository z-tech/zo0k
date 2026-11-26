import Bizook.Capstone.Work.P04
import Bizook.Capstone.Work.I04
import Bizook.Capstone.Work.M03
import Bizook.Capstone.Work.C00
import Bizook.Capstone.Work.C09
import Bizook.Capstone.Work.F04
import Bizook.Capstone.TargetsProfiles
import Upstreaming.NovelBasisPad

/-! B01 review: exact types and axioms of the Lean facts B01 cites (read-only audit; no new theorem).
Run: `lake env lean evidence/B01_review/lean/Audit.lean` (loads existing oleans; writes nothing). -/

-- security witnesses (task item 6)
#check @Bizook.Capstone.I04.agree_rs
#check @Bizook.Capstone.P04.view_eq_simOf
#check @Bizook.Capstone.M03.sim_eq_steps
#check @Bizook.Capstone.M03.card_simRand
-- extractor / Lemma E Lean core
#check @Bizook.Capstone.C07.decColRS_def
#check @Bizook.Capstone.C07.eq_decSpec_of_dc
#check @Bizook.Capstone.C07.bwDecColWith_dc
#check @Bizook.Capstone.C07.bwDecColWith_sound
#check @Bizook.Capstone.C07.bwDecCol_eq_some_iff
-- verifier reads / decision / schedule / randomness
#check @Bizook.Capstone.P01.readSet_verifier
#check @Bizook.Capstone.P01.queriesFor_verifier
#check @Bizook.Capstone.P01.decisionCore_iff_termChecks
#check @Bizook.Capstone.M02.readBound_eq
#check @Bizook.Bsm2.length_schedule
#check @Bizook.Capstone.P00.card_coins
-- primitives
#check @Bizook.Capstone.C00.enc_rsFam_eq_transform_zeroExtend
#check @LinearCodes.NovelBasis.Pad.basis_block_factor
#check @LinearCodes.NovelBasis.FFT.transform_injective
#check @Bizook.Capstone.F04.rs_normalizers
#check @Bizook.Capstone.C09.eqwFold_holds
-- profile facts
#check @G06R2.Profiles.smr20_termA
#check @G06R2.Profiles.smr24_termA
#check @G06R2.Profiles.smr20_termC_fails
#check @G06R2.Profiles.smr24_reads

#print axioms Bizook.Capstone.I04.agree_rs
#print axioms Bizook.Capstone.P04.view_eq_simOf
#print axioms Bizook.Capstone.M03.sim_eq_steps
#print axioms Bizook.Capstone.C07.eq_decSpec_of_dc
#print axioms Bizook.Capstone.C07.bwDecColWith_dc
#print axioms Bizook.Capstone.C07.bwDecColWith_sound
#print axioms Bizook.Capstone.P01.readSet_verifier
#print axioms Bizook.Capstone.P01.queriesFor_verifier
#print axioms Bizook.Capstone.M02.readBound_eq
#print axioms Bizook.Bsm2.length_schedule
#print axioms Bizook.Capstone.P00.card_coins
#print axioms Bizook.Capstone.C00.enc_rsFam_eq_transform_zeroExtend
#print axioms LinearCodes.NovelBasis.Pad.basis_block_factor
#print axioms LinearCodes.NovelBasis.FFT.transform_injective
#print axioms Bizook.Capstone.F04.rs_normalizers
#print axioms Bizook.Capstone.C09.eqwFold_holds
#print axioms G06R2.Profiles.smr24_termA
