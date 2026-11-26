import Bizook.Capstone.Work.H04
/-! B02 read-only check (evidence only; imports the integrated H04, defines nothing).
It prints the exact objects an implementation would have to match: the GF(2^128) corollary,
the RS code family and its affine domain, the GF(2^128) basis used by V04.rsParams, and the
fact that the numeric premise holds for ANY RSParams bundle carrying a V04 table shape. -/
open Bizook.Capstone
#check @Bizook.Capstone.H04.corollary_profile
#check @Bizook.Capstone.H04.target
#print Bizook.Bsm2.domN
#print Bizook.Bsm2.rsFam
#check @Bizook.Capstone.V04.rsParams
#print G06R2.Profiles.gf128Field
#print G06R2.Profiles.gf128Basis
#check @Bizook.Capstone.V04.budgetHyp128
#print G06R2.caCount
#print axioms Bizook.Capstone.H04.corollary_profile
#print axioms Bizook.Capstone.H04.target
