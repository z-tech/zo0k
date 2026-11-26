import Bizook.Capstone.Targets

#check Bizook.Capstone.Generic.Targets.capstoneFor
#check Bizook.Capstone.Targets.capstoneFor

example {p w : Nat} {cs : Bizook.Capstone.ConstraintSystem p w}
    (m : Bizook.Capstone.Candidate cs) :
    Bizook.Capstone.Generic.Candidate Bizook.Capstone.Field128 cs := m

#print axioms Bizook.Capstone.Generic.Targets.capstoneFor
