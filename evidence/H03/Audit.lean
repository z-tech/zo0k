import Bizook
/-! H03 boundary report: exact types and transitive axioms of the theorems the report cites.
Run from the Lake root: `lake env lean evidence/H03/Audit.lean > evidence/H03/Audit.out 2>&1`.
Accepted axioms: propext, Classical.choice, Quot.sound. -/
open Bizook.Capstone

-- ## 1. Generic theorem (every finite char-2 field, every code family `P.code`)
#check @H00.target
#check @H00.named
#check @H00.rs
#check @H00.capstone_rs
#check @H00.capstone_bizookModel128
#print G06R2.H00.Target

-- ## 2. GF(2^128) corollary, conditional form (any RSParams, `budgetHyp` premise)
#check @H04.target
#check @H04.corollary_bizookModel128

-- ## 3. GF(2^128) corollary, premise-free at p = 64, N = 2^k, 16 ≤ k ≤ 24, both G-4 modes
#check @H04All.profileAll
#check @H04All.corollary_profileAll
#check @H04All.capstone_profileAll128
#check @H04All.corollary_profileAll_both

-- ## 4. Profile card, rule, ledgers, costs (V04All)
#check @V04All.v04profileAll
#check @V04All.v04profileAll_both
#check @V04All.h04_premisesAll
#check @V04All.rule_eq_allTable
#check @V04All.noShapeBelow
#check @V04All.admissibleN_allRule
#check @V04All.rsParamsAll_mode_indep
#check @V04All.not_v04profileAll_readingC
#check @V04.not_v04general

-- ## 5. Code / decoder discharges used by the RS instance
#check @S06.codeHyps_rs
#check @C07.c07_target

-- ## 6. Transitive axioms
#print axioms H00.target
#print axioms H00.named
#print axioms H00.rs
#print axioms H00.capstone_rs
#print axioms H00.capstone_bizookModel128
#print axioms H04.target
#print axioms H04.corollary_bizookModel128
#print axioms H04.profile
#print axioms H04.corollary_profile
#print axioms H04All.profileAll
#print axioms H04All.corollary_profileAll
#print axioms H04All.capstone_profileAll128
#print axioms H04All.corollary_profileAll_both
#print axioms V04All.v04profileAll
#print axioms V04All.v04profileAll_both
#print axioms V04All.h04_premisesAll
#print axioms V04All.rule_eq_allTable
#print axioms V04All.noShapeBelow
#print axioms V04All.admissibleN_allRule
#print axioms V04All.lamAll_table
#print axioms V04All.ledger_bracketsAll
#print axioms V04All.cost_tableAll
#print axioms V04All.not_v04profileAll_readingC
#print axioms V04All.readingC_allTable
#print axioms V04.not_v04general
#print axioms S06.codeHyps_rs
#print axioms C07.c07_target
