import Bizook.Capstone.Work.V04

/-!
# V04 frozen check: `example : <frozen target> := <V04 theorem>`

Frozen statements: `Bizook/Capstone/TargetsRev2.lean` rev 7 (`G06R2.RS.V04shape`, `smrExps`,
`RSAdmissible`, `admissibleN`, `V04profile`), `Bizook/Capstone/TargetsProfiles.lean`
(`smrProfile`, `smrProfileFb`, `smr*`), `G06R2.V03.budgetHyp`, `G06R2.H04.Target`'s premise form.
Each `example` is stated with the FROZEN names only (no V04 definition in the statement, except where
the V04 rule is the `rule` slot of `admissibleN`, or where noted); several restate the body by hand.
-/

open IOPContract Bizook.Bsm2 G06R2 G06R2.Profiles
open Bizook.Capstone

namespace V04Frozen

/-! ## 1. THE CARD: `RS.V04profile`, both G-4 modes, default Q4 accounting `{}` (reading (A), 512) -/

example : RS.V04profile .factor1 {} smrProfile := V04.v04profile_factor1
example : RS.V04profile .columnUnion {} smrProfileFb := V04.v04profile_columnUnion

/-- the card's body unfolded BY HAND (definitional; checks the frozen meaning) -/
example : ∀ k ∈ ([16, 19, 20, 23, 24] : List ℕ),
    ShapeAdm (N1 64 (2 ^ k - 64)) (smrProfile k) ∧ (∀ l ∈ (smrProfile k).levels, RSLevel 128 l) ∧
      RSAux 128 (smrProfile k) ∧ TerminalOK { reading := .ua, bound := 512 } (smrProfile k) ∧
      V03.closedForm (caOf .factor1) (smrProfile k).aux.n2 (smrProfile k) (ell 64 (2 ^ k - 64))
        (2 ^ 128) ≤ 1 / 2 ^ 100 :=
  V04.v04profile_factor1

example : ∀ k ∈ ([16, 19, 20, 23, 24] : List ℕ),
    ShapeAdm (N1 64 (2 ^ k - 64)) (smrProfileFb k) ∧ (∀ l ∈ (smrProfileFb k).levels, RSLevel 128 l) ∧
      RSAux 128 (smrProfileFb k) ∧ TerminalOK { reading := .ua, bound := 512 } (smrProfileFb k) ∧
      V03.closedForm (caOf .columnUnion) (smrProfileFb k).aux.n2 (smrProfileFb k)
        (ell 64 (2 ^ k - 64)) (2 ^ 128) ≤ 1 / 2 ^ 100 :=
  V04.v04profile_columnUnion

/-- per exhibited shape (`RS.V04shape`), named: the 2^24 fallback is `smr24fb` (λ_q = 103) -/
example : RS.V04shape .factor1 {} 64 (2 ^ 16 - 64) smr16 := V04.v04shape_table .factor1 16 (by decide)
example : RS.V04shape .factor1 {} 64 (2 ^ 19 - 64) smr19 := V04.v04shape_table .factor1 19 (by decide)
example : RS.V04shape .factor1 {} 64 (2 ^ 20 - 64) smr20 := V04.v04shape_table .factor1 20 (by decide)
example : RS.V04shape .factor1 {} 64 (2 ^ 23 - 64) smr23 := V04.v04shape_table .factor1 23 (by decide)
example : RS.V04shape .factor1 {} 64 (2 ^ 24 - 64) smr24 := V04.v04shape_table .factor1 24 (by decide)
example : RS.V04shape .columnUnion {} 64 (2 ^ 24 - 64) smr24fb :=
  V04.v04shape_table .columnUnion 24 (by decide)

/-- `Adm` (the `Params.adm` clause) and `RSAdmissible` at every exhibited profile, both modes -/
example : ∀ k ∈ RS.smrExps, Adm 64 (2 ^ k - 64) (smrProfile k) ∧ Adm 64 (2 ^ k - 64) (smrProfileFb k) :=
  fun _ hk => ⟨V04.adm_table .factor1 hk, V04.adm_table .columnUnion hk⟩
example : ∀ k ∈ RS.smrExps,
    RS.RSAdmissible 64 (2 ^ k - 64) (smrProfile k) ∧ RS.RSAdmissible 64 (2 ^ k - 64) (smrProfileFb k) :=
  fun _ hk => ⟨V04.rsAdmissible_table .factor1 hk, V04.rsAdmissible_table .columnUnion hk⟩

/-! ## 2. Q4 is a PARAMETER: readings (A) pass, (B) pass, (C) FAIL; every `acct` characterised -/

example (acct : TerminalAcct) :
    RS.V04profile .factor1 acct smrProfile ↔ ∀ k ∈ RS.smrExps, TerminalOK acct (smrProfile k) :=
  V04.v04profile_iff_terminal .factor1 acct
example (acct : TerminalAcct) :
    RS.V04profile .columnUnion acct smrProfileFb ↔ ∀ k ∈ RS.smrExps, TerminalOK acct (smrProfileFb k) :=
  V04.v04profile_iff_terminal .columnUnion acct
example : RS.V04profile .factor1 { reading := .body, bound := 512 } smrProfile :=
  V04.v04profile_readingB .factor1
example : RS.V04profile .columnUnion { reading := .body, bound := 512 } smrProfileFb :=
  V04.v04profile_readingB .columnUnion
example : ¬ RS.V04profile .factor1 { reading := .uaPlusU2, bound := 512 } smrProfile :=
  V04.not_v04profile_readingC .factor1
example : ¬ RS.V04profile .columnUnion { reading := .uaPlusU2, bound := 512 } smrProfileFb :=
  V04.not_v04profile_readingC .columnUnion
example : RS.V04shape .factor1 { reading := .uaPlusU2, bound := 512 } 64 (2 ^ 19 - 64) smr19 ∧
    RS.V04shape .factor1 { reading := .uaPlusU2, bound := 512 } 64 (2 ^ 23 - 64) smr23 :=
  V04.v04shape_readingC_19_23 .factor1

/-! ## 3. cross-mode (the profile depends on G-4) -/

example : RS.V04profile .factor1 {} smrProfileFb := V04.v04profile_factor1_fb
example : ¬ RS.V04profile .columnUnion {} smrProfile := V04.not_v04profile_columnUnion_smrProfile {}

/-! ## 4. `RS.admissibleN` with `rule :=` the Lean SM-R rule (V04 is the slot's producer) -/

example : RS.admissibleN (V04.smrRule .factor1) RS.smrExps := V04.admissibleN_factor1
example : RS.admissibleN (V04.smrRule .columnUnion) RS.smrExps := V04.admissibleN_columnUnion
/-- unfolded by hand -/
example : ∀ k, 6 ≤ k → k ≤ 24 →
    (RS.RSAdmissible 64 (2 ^ k - 64) (V04.smrRule .factor1 64 (2 ^ k - 64)) ↔
      k ∈ ([16, 19, 20, 23, 24] : List ℕ)) :=
  V04.admissibleN_factor1
/-- `RS.V04general` (NOT a released card) is FALSE for the SM-R rule, both modes, any accounting -/
example (acct : TerminalAcct) : ¬ RS.V04general .factor1 acct (V04.smrRule .factor1) :=
  V04.not_v04general .factor1 acct
example (acct : TerminalAcct) : ¬ RS.V04general .columnUnion acct (V04.smrRule .columnUnion) :=
  V04.not_v04general .columnUnion acct
/-- the REVIEW D4 sweep form at fixed `λ_q = 101` -/
example : RS.admissibleN (V04.smrAt 101) RS.smrExps := V04.admissibleN_smrAt101
/-- the rule's output at the exhibited sizes IS the frozen table -/
example : ∀ k ∈ RS.smrExps, V04.smrRule .factor1 64 (2 ^ k - 64) = smrProfile k :=
  V04.rule_eq_smrProfile
example : ∀ k ∈ RS.smrExps, V04.smrRule .columnUnion 64 (2 ^ k - 64) = smrProfileFb k :=
  V04.rule_eq_smrProfileFb
/-- the card for the rule's own output -/
example : RS.V04profile .factor1 {} (fun k => V04.smrRule .factor1 64 (2 ^ k - 64)) :=
  V04.v04profile_rule .factor1

/-! ## 5. H04's numeric premise `V03.budgetHyp` discharged at the exhibited profiles -/

noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- H04's premise form: every `RSParams Field128` at an exhibited size with the table's shape and
budget `2^-100` meets `V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams` -/
example (k : ℕ) (hk : k ∈ RS.smrExps) (P : RSParams Field128 64 (2 ^ k - 64))
    (hsh : P.shape = smrProfile k) (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf .factor1) P.shape.aux.n2 P.toParams :=
  V04.budgetHyp128 .factor1 hk P hsh hB
example (k : ℕ) (hk : k ∈ RS.smrExps) (P : RSParams Field128 64 (2 ^ k - 64))
    (hsh : P.shape = smrProfileFb k) (hB : P.knowledgeBudget = 1 / 2 ^ 100) :
    V03.budgetHyp (caOf .columnUnion) P.shape.aux.n2 P.toParams :=
  V04.budgetHyp128 .columnUnion hk P hsh hB
/-- the premises of `H04.Target` (`p + q ≤ 2^24`, budget, `budgetHyp`) hold at concrete bundles -/
example (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps) :
    64 + (2 ^ k - 64) ≤ 2 ^ 24 ∧ (V04.rsParams mode k hk).knowledgeBudget = 1 / 2 ^ 100 ∧
      V03.budgetHyp (caOf mode) (V04.rsParams mode k hk).shape.aux.n2 (V04.rsParams mode k hk).toParams :=
  V04.h04_premises mode k hk
example (mode : G4Mode) (k : ℕ) (hk : k ∈ RS.smrExps) :
    (V04.rsParams mode k hk).shape = V04.table mode k := rfl

/-! ## 6. cost table (interface counters) -/

example : roundsOf 64 (2 ^ 16 - 64) smr16 = 31 ∧ roundsOf 64 (2 ^ 20 - 64) smr20 = 40 ∧
    roundsOf 64 (2 ^ 24 - 64) smr24 = 49 ∧ readBound (ell 64 (2 ^ 16 - 64)) smr16 = 5637 ∧
    readBound (ell 64 (2 ^ 20 - 64)) smr20 = 7678 ∧ readBound (ell 64 (2 ^ 24 - 64)) smr24 = 9654 ∧
    readBound (ell 64 (2 ^ 24 - 64)) smr24fb = 9757 := by
  obtain ⟨h16, -, h20, -, h24, h24fb⟩ := V04.cost_table
  simp only [V04.costRow, List.cons.injEq] at h16 h20 h24 h24fb
  exact ⟨h16.2.1, h20.2.1, h24.2.1, h16.2.2.1, h20.2.2.1, h24.2.2.1, h24fb.2.2.1⟩

end V04Frozen
