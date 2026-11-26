import Bizook.Capstone.Work.H04All

/-! H04All frozen check (TargetsRev2 rev 7, sha256 f892871d…). Each `example` restates a FROZEN type
with the integrated producer definitions written out INLINE (no H04/H04All slot names) and closes it
with a delivered theorem.

1. The frozen `G06R2.H04.Target mode` instantiated at `V04All.rsParamsAll mode k h16 h24`, with every
   frozen premise discharged by `V04All.h04_premisesAll` (all nine sizes, both modes).
2. The body at all nine sizes with NO premise, slot families inline (`H04All.profileAll`).
3. Paper form: the P05 named model, named extractor, named simulator (`H04All.corollary_profileAll`),
   and both ledgers at one bundle (`H04All.corollary_profileAll_both`). -/

open IOPContract Bizook.Bsm2 G06R2

noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

open Bizook.Capstone in
/-- 1. the FROZEN target applied at the nine-size bundles: its three premises are exactly what
`V04All.h04_premisesAll` provides -/
example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Targets.capstoneFor (cs := idx.denote)
      (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
        (P00.prover (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
          (V04All.rsParamsAll mode k h16 h24).shape)) :=
  have h := V04All.h04_premisesAll mode k h16 h24
  (H04.target mode 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24) idx h.1 h.2.1 h.2.2).1

open Bizook.Capstone in
/-- 2. the frozen body at all nine sizes, NO premise, slot families written inline -/
example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Targets.capstoneFor (cs := idx.denote)
      (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
        (P00.prover (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
          (V04All.rsParamsAll mode k h16 h24).shape)) ∧
    (∃ hterm, knowledgeWithFor
       (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
         (P00.prover (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
         (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
         (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
           (V04All.rsParamsAll mode k h16 h24).shape)) Unit
       (EB (rsFam (V04All.rsParamsAll mode k h16 h24).field.β)
         (C07.decColRS (V04All.rsParamsAll mode k h16 h24))
         (P00.prover (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
         (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote))
       (nativeState (mkIOP (P00.prover (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
           (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)) idx.denote.Sat
         (DB (rsFam (V04All.rsParamsAll mode k h16 h24).field.β)
           (C07.decColRS (V04All.rsParamsAll mode k h16 h24)))
         (chainBad (R00.chain idx.denote (V04All.rsParamsAll mode k h16 h24).toParams.code
           (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)))
         (roundsOf_pos 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape) hterm)) ∧
    privacyWithFor
      (mkModel (V04All.rsParamsAll mode k h16 h24).toParams idx
        (P00.prover (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (declaredLedger (caOf mode) (V04All.rsParamsAll mode k h16 h24).shape.aux.n2 (2 ^ k - 64)
          (V04All.rsParamsAll mode k h16 h24).shape))
      (Chals Field128 64 (2 ^ k - 64) (V04All.rsParamsAll mode k h16 h24).shape ×
        SimCoins Field128 (ell 64 (2 ^ k - 64)) (V04All.rsParamsAll mode k h16 h24).shape)
      (M03.simOf (P01.verifier (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote)
        (M02.psi (V04All.rsParamsAll mode k h16 h24).toParams.code idx.denote) M02.canon) :=
  H04All.profileAll mode k h16 h24 idx

open Bizook.Capstone in
/-- the bundle's shape is the unified SPEC v3.4 table, its accounting the default reading (A) -/
example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24) :
    (V04All.rsParamsAll mode k h16 h24).shape = V04All.allTable k ∧
      (V04All.rsParamsAll mode k h16 h24).terminal = {} ∧
      (V04All.rsParamsAll mode k h16 h24).knowledgeBudget = 1 / 2 ^ 100 :=
  ⟨rfl, rfl, rfl⟩

open Bizook.Capstone in
/-- 3. paper form at all nine sizes: named model, named extractor `E_B`, named simulator -/
example (mode : G4Mode) (k : ℕ) (h16 : 16 ≤ k) (h24 : k ≤ 24)
    (idx : SparseIndex Field128 64 (2 ^ k - 64)) :
    Targets.capstoneFor (cs := idx.denote)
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
  H04All.corollary_profileAll mode k h16 h24 idx

open Bizook.Capstone in
/-- concrete instances: the four NEW sizes, both ledgers at one bundle -/
example (idx17 : SparseIndex Field128 64 (2 ^ 17 - 64)) (idx18 : SparseIndex Field128 64 (2 ^ 18 - 64))
    (idx21 : SparseIndex Field128 64 (2 ^ 21 - 64)) (idx22 : SparseIndex Field128 64 (2 ^ 22 - 64)) :
    (Targets.capstoneFor (cs := idx17.denote)
        (P05.bizookModel128 (V04All.rsParamsAll .columnUnion 17 (by norm_num) (by norm_num)) idx17 .factor1) ∧
      Targets.capstoneFor (cs := idx17.denote)
        (P05.bizookModel128 (V04All.rsParamsAll .columnUnion 17 (by norm_num) (by norm_num)) idx17
          .columnUnion)) ∧
    Targets.capstoneFor (cs := idx18.denote)
      (P05.bizookModel128 (V04All.rsParamsAll .columnUnion 18 (by norm_num) (by norm_num)) idx18
        .columnUnion) ∧
    Targets.capstoneFor (cs := idx21.denote)
      (P05.bizookModel128 (V04All.rsParamsAll .columnUnion 21 (by norm_num) (by norm_num)) idx21
        .columnUnion) ∧
    Targets.capstoneFor (cs := idx22.denote)
      (P05.bizookModel128 (V04All.rsParamsAll .columnUnion 22 (by norm_num) (by norm_num)) idx22
        .columnUnion) :=
  ⟨H04All.corollary_profileAll_both 17 _ _ idx17,
    H04All.capstone_profileAll128 .columnUnion 18 _ _ idx18,
    H04All.capstone_profileAll128 .columnUnion 21 _ _ idx21,
    H04All.capstone_profileAll128 .columnUnion 22 _ _ idx22⟩
