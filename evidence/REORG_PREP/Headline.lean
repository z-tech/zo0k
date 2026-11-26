import Bizook.Capstone.Work.H04All
-- Baseline export (pre-rename). After the rename, apply rename_map.tsv (decl rows) to this
-- file's output and diff; the axiom lines must match verbatim.
set_option pp.fullNames true
set_option pp.universes true
set_option pp.proofs false
#check @Bizook.Capstone.H04All.corollary_profileAll
#check @Bizook.Capstone.H04All.profileAll
#check @Bizook.Capstone.H04All.capstone_profileAll128
#check @Bizook.Capstone.H04All.corollary_profileAll_both
#check @Bizook.Capstone.V04All.h04_premisesAll
#print Bizook.Capstone.Targets.capstoneFor
#print ProofTargets.Model.Capstone
#print ProofTargets.Model.Contract
#print Bizook.Capstone.Field128
#print G06R2.privacyWithFor
#print G06R2.knowledgeWithFor
#print Bizook.Capstone.P05.bizookModel128
#print axioms Bizook.Capstone.H04All.corollary_profileAll
#print axioms Bizook.Capstone.H04All.profileAll
#print axioms Bizook.Capstone.H04All.capstone_profileAll128
#print axioms Bizook.Capstone.H04All.corollary_profileAll_both
#print axioms Bizook.Capstone.V04All.h04_premisesAll
#print axioms Bizook.Capstone.H04.target
#print axioms Bizook.Capstone.H04.corollary_bizookModel128
