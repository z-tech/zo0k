import Bizook.Capstone.Work.V04All

/-!
# V04All frozen check: `example : <frozen statement> := <V04All theorem>`

Frozen: `Bizook/Capstone/TargetsRev2.lean` rev 7 (`G06R2.RS.V04shape`, `RSAdmissible`,
`admissibleN`, `V04profile`, `smrExps`; `G06R2.V03.budgetHyp`), `Bizook/Capstone/TargetsProfiles.lean`
(`smr16`, `smr19`, `smr20`, `smr23`, `smr24fb`, `smrProfileFb`). The new nine-size statements
(`V04profileAll`, `admissibleNAll`) are restated here BY HAND in terms of the frozen predicates.
-/

open IOPContract Bizook.Bsm2 G06R2 G06R2.Profiles
open Bizook.Capstone

namespace V04AllFrozen

/-! ## 1. The nine-size card: the frozen `RS.V04shape` at every `N = 2^k`, `16 ≤ k ≤ 24`, `p = 64` -/

example (mode : G4Mode) :
    ∀ k, 16 ≤ k → k ≤ 24 → RS.V04shape mode {} 64 (2 ^ k - 64) (V04All.allProfile mode k) :=
  V04All.v04profileAll mode

/-- the card's body unfolded BY HAND, BOTH G-4 ledgers at the SAME table, default Q4 reading (A) -/
example : ∀ k, 16 ≤ k → k ≤ 24 →
    (ShapeAdm (N1 64 (2 ^ k - 64)) (V04All.allTable k) ∧
      (∀ l ∈ (V04All.allTable k).levels, RSLevel 128 l) ∧ RSAux 128 (V04All.allTable k) ∧
      TerminalOK { reading := .ua, bound := 512 } (V04All.allTable k) ∧
      V03.closedForm (caOf .factor1) (V04All.allTable k).aux.n2 (V04All.allTable k)
        (ell 64 (2 ^ k - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100) ∧
    (ShapeAdm (N1 64 (2 ^ k - 64)) (V04All.allTable k) ∧
      (∀ l ∈ (V04All.allTable k).levels, RSLevel 128 l) ∧ RSAux 128 (V04All.allTable k) ∧
      TerminalOK { reading := .ua, bound := 512 } (V04All.allTable k) ∧
      V03.closedForm (caOf .columnUnion) (V04All.allTable k).aux.n2 (V04All.allTable k)
        (ell 64 (2 ^ k - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100) :=
  V04All.v04shape_allTable

/-- the table, named: the four new shapes and the five V04 shapes (2^24 = `smr24fb`, λ_q = 103) -/
example : V04All.allTable 16 = smr16 ∧ V04All.allTable 17 = V04All.smr17 ∧
    V04All.allTable 18 = V04All.smr18 ∧ V04All.allTable 19 = smr19 ∧ V04All.allTable 20 = smr20 ∧
    V04All.allTable 21 = V04All.smr21 ∧ V04All.allTable 22 = V04All.smr22 ∧
    V04All.allTable 23 = smr23 ∧ V04All.allTable 24 = smr24fb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- per new shape, both ledgers (frozen `RS.V04shape`) -/
example : RS.V04shape .factor1 {} 64 (2 ^ 17 - 64) V04All.smr17 ∧
    RS.V04shape .columnUnion {} 64 (2 ^ 17 - 64) V04All.smr17 :=
  V04All.v04shape_allTable 17 (by norm_num) (by norm_num)
example : RS.V04shape .factor1 {} 64 (2 ^ 18 - 64) V04All.smr18 ∧
    RS.V04shape .columnUnion {} 64 (2 ^ 18 - 64) V04All.smr18 :=
  V04All.v04shape_allTable 18 (by norm_num) (by norm_num)
example : RS.V04shape .factor1 {} 64 (2 ^ 21 - 64) V04All.smr21 ∧
    RS.V04shape .columnUnion {} 64 (2 ^ 21 - 64) V04All.smr21 :=
  V04All.v04shape_allTable 21 (by norm_num) (by norm_num)
example : RS.V04shape .factor1 {} 64 (2 ^ 22 - 64) V04All.smr22 ∧
    RS.V04shape .columnUnion {} 64 (2 ^ 22 - 64) V04All.smr22 :=
  V04All.v04shape_allTable 22 (by norm_num) (by norm_num)
example : RS.V04shape .factor1 {} 64 (2 ^ 24 - 64) smr24fb ∧
    RS.V04shape .columnUnion {} 64 (2 ^ 24 - 64) smr24fb :=
  V04All.v04shape_allTable 24 (by norm_num) (by norm_num)

/-- the FROZEN five-size card `RS.V04profile` at the unified table, both modes -/
example : RS.V04profile .factor1 {} (V04All.allProfile .factor1) := V04All.v04profile_allProfile _
example : RS.V04profile .columnUnion {} (V04All.allProfile .columnUnion) :=
  V04All.v04profile_allProfile _

/-! ## 2. The admissible-`N` statement with `rule :=` the Lean v3.4 rule -/

/-- frozen `RS.admissibleN` with `exps = [16, …, 24]` -/
example : RS.admissibleN V04All.allRule [16, 17, 18, 19, 20, 21, 22, 23, 24] :=
  V04All.admissibleN_allRule
/-- unfolded by hand -/
example : ∀ k, 6 ≤ k → k ≤ 24 →
    (RS.RSAdmissible 64 (2 ^ k - 64) (V04All.allRule 64 (2 ^ k - 64)) ↔ 16 ≤ k) :=
  V04All.admissibleNAll_allRule
/-- the rule's output IS the table, and no shape below 2^16 at ANY λ_q ∈ [101, 129] -/
example : ∀ k, 16 ≤ k → k ≤ 24 → V04All.allRule 64 (2 ^ k - 64) = V04All.allTable k :=
  V04All.rule_eq_allTable
example : ∀ k, 6 ≤ k → k ≤ 15 → ∀ i < 29, V04All.genAt (101 + i) 64 (2 ^ k - 64) = .no :=
  fun _ h6 h15 => V04All.noShapeBelow h6 h15
example : ∀ k ∈ RS.smrExps,
    V04All.allRule 64 (2 ^ k - 64) = V04.smrRule .columnUnion 64 (2 ^ k - 64) :=
  V04All.allRule_eq_smrRule

/-! ## 3. Q4 is a parameter: (A) and (B) pass, (C) fails -/

example (mode : G4Mode) (acct : TerminalAcct) :
    V04All.V04profileAll mode acct (V04All.allProfile mode) ↔
      ∀ k, 16 ≤ k → k ≤ 24 → TerminalOK acct (V04All.allTable k) :=
  V04All.v04profileAll_iff_terminal mode acct
example (mode : G4Mode) :
    ∀ k, 16 ≤ k → k ≤ 24 →
      RS.V04shape mode { reading := .body, bound := 512 } 64 (2 ^ k - 64) (V04All.allProfile mode k) :=
  V04All.v04profileAll_readingB mode
example (mode : G4Mode) :
    ¬ ∀ k, 16 ≤ k → k ≤ 24 →
      RS.V04shape mode { reading := .uaPlusU2, bound := 512 } 64 (2 ^ k - 64) (V04All.allProfile mode k) :=
  V04All.not_v04profileAll_readingC mode

/-! ## 4. H04's numeric premise `V03.budgetHyp` and the RS bundles at all nine sizes -/

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) (P : RSParams Field128 64 (2 ^ k - 64))
    (hsh : P.shape = V04All.allProfile mode k) (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams :=
  V04All.budgetHyp128All mode h16 h24 P hsh hB
example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    64 + (2 ^ k - 64) ≤ 2 ^ 24 ∧ (V04All.rsParamsAll mode k h16 h24).knowledgeBudget = 1 / 2 ^ 100 ∧
      V03.budgetHyp (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2
        (V04All.rsParamsAll mode k h16 h24).toParams :=
  V04All.h04_premisesAll mode k h16 h24
example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    (V04All.rsParamsAll mode k h16 h24).shape = V04All.allTable k ∧
      (V04All.rsParamsAll mode k h16 h24).terminal = {} :=
  ⟨rfl, rfl⟩

/-! ## 5. Cost table (interface counters) and the exact ledger brackets -/

example : [16, 17, 18, 19, 20, 21, 22, 23, 24].map
      (fun k => [(V04All.allTable k).S, roundsOf 64 (2 ^ k - 64) (V04All.allTable k),
        readBound (ell 64 (2 ^ k - 64)) (V04All.allTable k), oracleCells (V04All.allTable k),
        ((schedule (ell 64 (2 ^ k - 64)) (V04All.allTable k)).map RoundKind.cells).sum,
        (V04All.allTable k).NS, (V04All.allTable k).K2]) =
      [[2, 31, 5637, 299008, 299630, 403, 151],
       [3, 34, 5911, 598016, 598719, 472, 158],
       [3, 37, 6375, 1200128, 1200650, 273, 169],
       [3, 39, 7312, 2396160, 2396682, 262, 175],
       [3, 40, 7678, 4755456, 4756122, 403, 175],
       [4, 43, 7932, 9510912, 9511658, 472, 181],
       [4, 46, 8353, 19025920, 19026456, 272, 164],
       [4, 48, 9288, 38047744, 38048278, 262, 167],
       [4, 49, 9757, 76058624, 76059305, 405, 168]] :=
  V04All.cost_tableAll

example : ∀ r ∈ V04All.bracketTable,
    ((r.2.1 : ℚ) / 10 ^ 6 ≤ V03.closedForm (caOf .factor1) (V04All.allTable r.1).aux.n2
        (V04All.allTable r.1) (ell 64 (2 ^ r.1 - 64)) (2 ^ 128) * 2 ^ 100 ∧
      V03.closedForm (caOf .factor1) (V04All.allTable r.1).aux.n2 (V04All.allTable r.1)
        (ell 64 (2 ^ r.1 - 64)) (2 ^ 128) * 2 ^ 100 ≤ ((r.2.1 : ℚ) + 1) / 10 ^ 6) ∧
    ((r.2.2 : ℚ) / 10 ^ 6 ≤ V03.closedForm (caOf .columnUnion) (V04All.allTable r.1).aux.n2
        (V04All.allTable r.1) (ell 64 (2 ^ r.1 - 64)) (2 ^ 128) * 2 ^ 100 ∧
      V03.closedForm (caOf .columnUnion) (V04All.allTable r.1).aux.n2 (V04All.allTable r.1)
        (ell 64 (2 ^ r.1 - 64)) (2 ^ 128) * 2 ^ 100 ≤ ((r.2.2 : ℚ) + 1) / 10 ^ 6) :=
  V04All.ledger_bracketsAll

example : V04All.bracketTable =
    [(16, 742441, 743197), (17, 617423, 618934), (18, 508931, 511982), (19, 588206, 594332),
     (20, 639555, 651724), (21, 775475, 799813), (22, 736238, 784944), (23, 862099, 959534),
     (24, 502035, 696822)] := rfl

end V04AllFrozen
