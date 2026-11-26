import Bizook.Capstone.Work.H04All

/-! H04All audit: the frozen target (rev 7), every delivered declaration's exact type, and its
transitive axioms. Permitted: propext, Classical.choice, Quot.sound. -/

-- frozen (read-only)
#print G06R2.H04.Target
#print Bizook.Capstone.Targets.capstoneFor

-- delivered (namespace Bizook.Capstone.H04All)
#check @Bizook.Capstone.H04All.profileAll
#check @Bizook.Capstone.H04All.corollary_profileAll
#check @Bizook.Capstone.H04All.capstone_profileAll128
#check @Bizook.Capstone.H04All.corollary_profileAll_both

#print axioms Bizook.Capstone.H04All.profileAll
#print axioms Bizook.Capstone.H04All.corollary_profileAll
#print axioms Bizook.Capstone.H04All.capstone_profileAll128
#print axioms Bizook.Capstone.H04All.corollary_profileAll_both
