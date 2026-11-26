import Zook.Char2.Capstone.Work.H04
import Zook.Char2.Capstone.Work.V04All

/-!
# H04All — the GF(2^128) corollary at ALL nine SPEC v3.4 sizes, NO premise

Extension of H04 (`Zook.Char2/Capstone/Work/H04.lean`; frozen `G06R2.H04.Target`, TargetsRev2 rev 7)
from the five V04 exhibited sizes to every `N = 2^k`, `16 ≤ k ≤ 24`, `p = 64` (SPEC v3.4 §13.4,
user decision §29.4), with the unified V04All profile (`V04All.allProfile mode k`, one shape per
size meeting `2^-100` under both G-4 ledgers).

Deliverables (namespace `Zook.Char2.Capstone.H04All`):
* `profileAll mode k h16 h24 idx`: the three conclusions of the frozen `H04.Target` body (contract
  capstone over GF(2^128), knowledge soundness with the named extractor `E_B`, HVZK with error 0)
  at the integrated slot families (`H04.slot*`) and the bundle `V04All.rsParamsAll mode k h16 h24`,
  with NO hypothesis: the three frozen premises (`p + q ≤ 2^24`, budget `2^-100`, `V03.budgetHyp`)
  come from `V04All.h04_premisesAll`.
* `corollary_profileAll mode k h16 h24 idx`: the same in the paper's named-model form
  (`P05.bizookModel128`, named extractor `E_B`, named simulator `P05.bizookSim`).
* `corollary_profileAll_both k h16 h24 idx`: both G-4 modes at the SAME bundle.
* `capstone_profileAll128`: the capstone conjunct alone.

Pure specialization of the integrated H04 (`H04.target`, `H04.corollary_bizookModel128`) and V04All
(`h04_premisesAll`). No `sorry`, `admit`, `axiom` or `native_decide`; no hypothesis is introduced.
-/

set_option linter.unusedSectionVars false

open IOPContract
open Zook.Char2.Bsm2
open G06R2

namespace Zook.Char2.Capstone.H04All
open Zook.Char2.Capstone
open Zook.Char2.Capstone.H04 (slotProver slotVerifier slotDecCol slotC slotPsi slotCanon)

/-- the same `DecidableEq Field128` instance the frozen `H04` namespace, P05, H00, V04, H04 use -/
noncomputable local instance : DecidableEq Field128 := Classical.decEq _

/-- **H04 at every nine-size SPEC v3.4 profile** (`p = 64`, `q = 2^k − 64`, `16 ≤ k ≤ 24`, both
G-4 modes, Q4 reading (A), budget `2^-100`): the three conclusions with NO hypothesis; the three
frozen premises are `V04All.h04_premisesAll` -/
theorem profileAll (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
          (slotProver (V04All.rsParamsAll mode k h16 h24) idx)
          (slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)
          (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
            (V04All.rsParamsAll mode k h16 h24).shape)) ∧
      (∃ hterm, knowledgeWithFor
        (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
          (slotProver (V04All.rsParamsAll mode k h16 h24) idx)
          (slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)
          (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
            (V04All.rsParamsAll mode k h16 h24).shape)) Unit
        (EB (rsFam (V04All.rsParamsAll mode k h16 h24).field.β)
          (slotDecCol (V04All.rsParamsAll mode k h16 h24))
          (slotProver (V04All.rsParamsAll mode k h16 h24) idx)
          (slotVerifier (V04All.rsParamsAll mode k h16 h24) idx))
        (nativeState (mkIOP (slotProver (V04All.rsParamsAll mode k h16 h24) idx)
            (slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)) idx.denote.Sat
          (DB (rsFam (V04All.rsParamsAll mode k h16 h24).field.β)
            (slotDecCol (V04All.rsParamsAll mode k h16 h24)))
          (chainBad (slotC (V04All.rsParamsAll mode k h16 h24) idx))
          (roundsOf_pos 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape) hterm)) ∧
      privacyWithFor
        (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
          (slotProver (V04All.rsParamsAll mode k h16 h24) idx)
          (slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)
          (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
            (V04All.rsParamsAll mode k h16 h24).shape))
        (Chals Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape ×
          SimCoins Field128 (ell 64 (2 ^ k - 64)) (V04All.rsParamsAll mode k h16 h24).shape)
        (M03.simOf (slotVerifier (V04All.rsParamsAll mode k h16 h24) idx)
          (slotPsi (V04All.rsParamsAll mode k h16 h24) idx)
          (slotCanon (V04All.rsParamsAll mode k h16 h24) idx)) :=
  have h := V04All.h04_premisesAll mode k h16 h24
  H04.target mode 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24) idx h.1 h.2.1 h.2.2

/-- **GF(2^128) corollary at all nine SPEC v3.4 sizes, NO hypothesis** (named-model form): the
named model `P05.bizookModel128` satisfies the contract capstone, knowledge soundness with the named
straight-line extractor `E_B` (Unit extractor coins, native state function), and HVZK (error 0)
with the named simulator `P05.bizookSim` -/
theorem corollary_profileAll (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode) ∧
      (∃ hterm, knowledgeWithFor (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode) Unit
        (EB (rsFam (V04All.rsParamsAll mode k h16 h24).field.β)
          (C07.decColRS (V04All.rsParamsAll mode k h16 h24))
          (P05.bizookProver (V04All.rsParamsAll mode k h16 h24).toParams idx)
          (P05.bizookVerifier (V04All.rsParamsAll mode k h16 h24).toParams idx))
        (nativeState (P05.bizookIOP (V04All.rsParamsAll mode k h16 h24).toParams idx) idx.denote.Sat
          (DB (rsFam (V04All.rsParamsAll mode k h16 h24).field.β)
            (C07.decColRS (V04All.rsParamsAll mode k h16 h24)))
          (chainBad (P05.bizookChain (V04All.rsParamsAll mode k h16 h24).toParams idx))
          (roundsOf_pos 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape) hterm)) ∧
      privacyWithFor (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode)
        (Chals Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape ×
          SimCoins Field128 (ell 64 (2 ^ k - 64)) (V04All.rsParamsAll mode k h16 h24).shape)
        (P05.bizookSim (V04All.rsParamsAll mode k h16 h24).toParams idx) :=
  have h := V04All.h04_premisesAll mode k h16 h24
  H04.corollary_bizookModel128 mode (V04All.rsParamsAll mode k h16 h24) idx h.1 h.2.1 h.2.2

/-- the capstone conjunct alone at all nine sizes -/
theorem capstone_profileAll128 (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
      (P05.bizookModel128 (V04All.rsParamsAll mode k h16 h24) idx mode) :=
  (corollary_profileAll mode k h16 h24 idx).1

/-- **one bundle, both ledgers**: at the SAME RS bundle (`rsParamsAll` does not depend on the mode,
`V04All.rsParamsAll_mode_indep`), the named-model corollary holds under the factor-1 AND the
column-union ledger -/
theorem corollary_profileAll_both (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04All.rsParamsAll .columnUnion k h16 h24) idx .factor1) ∧
      Zook.Char2.Capstone.Targets.capstoneFor (cs := idx.denote)
        (P05.bizookModel128 (V04All.rsParamsAll .columnUnion k h16 h24) idx .columnUnion) := by
  refine ⟨?_, capstone_profileAll128 .columnUnion k h16 h24 idx⟩
  rw [← V04All.rsParamsAll_mode_indep k h16 h24]
  exact capstone_profileAll128 .factor1 k h16 h24 idx

end Zook.Char2.Capstone.H04All
