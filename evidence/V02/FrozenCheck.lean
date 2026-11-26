import Bizook.Capstone.Work.V02

/-! V02 frozen check (TargetsRev2 rev 7). Each `example` restates a FROZEN type and closes it with a
delivered V02 theorem (namespace `Bizook.Capstone.V02`).

1. `G06R2.V02.Target` at the ledger SLOT's producer (`V02.decl` / `V02a.declaredLedger`), every
   admissible `P`, every `cs`, every CA counts; the body unfolded BY HAND (decl ∧ dom ∧ just ∧
   nonneg, with `dom`/`nonneg`/`decl` written out); every `κ` with `V02.decl`; slot reading
   (`Target ↔ decl`, zero ledger refuted).
2. Both G-4 modes (`caOf .factor1`, `caOf .columnUnion`, `ca2 = n2`) = P05 `bizookLedger P mode`.
3. The frozen `V03.sumEq` (Σκ = `V03.closedForm`), every shape/ℓ/|F|/CA counts.
4. Links: the same ledger in `S06.Target`, `M08.Target`, P05 named slots.
5. Concrete instances: GF(2^128) SM-R 2^20 (`Profiles.rsParams20`) both modes; GF(2^8) F04 bundle.
6. Free-shape `V02.dom` is false (`rad > n`), so admissibility is necessary. -/

open IOPContract Bizook.Bsm2 G06R2
open scoped BigOperators

section Frozen
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
variable (P : Params F p q) (cs : Bizook.Capstone.Generic.ConstraintSystem F p q)
  (ca : CACounts) (ca2 : ℕ)

/-! ### 1. The frozen target at the slot producer -/

/-- **frozen `V02.Target` at the declared ledger** -/
example : G06R2.V02.Target P cs ca ca2 (declaredLedger ca ca2 q P.shape) :=
  Bizook.Capstone.V02.target P cs ca ca2

/-- the integrated producer V02a -/
example : G06R2.V02.Target P cs ca ca2 (V02a.declaredLedger ca ca2 q P.shape) :=
  Bizook.Capstone.V02.target_v02a P cs ca ca2

/-- the frozen body, by hand -/
example :
    declaredLedger (F := F) (p := p) ca ca2 q P.shape = declaredLedger ca ca2 q P.shape ∧
    (∀ k, kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) k ≤
        kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) k) ∧
    (CodeHyps P.code P.shape ca ca2 → ∀ x r, 1 ≤ r → r ≤ roundsOf p q P.shape →
      LeafCert P cs P.code x (roundKind (ell p q) P.shape r)
        (kappaCaseSplit ca ca2 P.shape (ell p q) (Fintype.card F) (roundKind (ell p q) P.shape r))) ∧
    (∀ r (x : Fin p → F), 0 ≤ declaredLedger ca ca2 q P.shape r x) :=
  Bizook.Capstone.V02.target P cs ca ca2

/-- each conjunct separately, at its frozen name -/
example : G06R2.V02.decl P ca ca2 (declaredLedger ca ca2 q P.shape) := Bizook.Capstone.V02.decl P ca ca2
example : G06R2.V02.dom ca ca2 P.shape (ell p q) (Fintype.card F) := Bizook.Capstone.V02.dom P ca ca2
example : G06R2.V02.just P cs ca ca2 := Bizook.Capstone.V02.just P cs ca ca2
example : G06R2.V02.nonneg (declaredLedger (F := F) (p := p) ca ca2 q P.shape) :=
  Bizook.Capstone.V02.nonneg P ca ca2

/-- every row nonnegative, every kind (admissible shape) -/
example (k : RoundKind) : 0 ≤ kappaProfile ca ca2 P.shape (ell p q) (Fintype.card F) k :=
  Bizook.Capstone.V02.profile_nonneg P ca ca2 k

/-- statement independence of the rows -/
example (r : ℕ) (x y : Fin p → F) :
    declaredLedger ca ca2 q P.shape r x = declaredLedger ca ca2 q P.shape r y :=
  Bizook.Capstone.V02.stmt_indep P ca ca2 r x y

/-- every `κ` with the frozen declaration; and the slot reading -/
example (κ : Ledger F p) (h : G06R2.V02.decl P ca ca2 κ) : G06R2.V02.Target P cs ca ca2 κ :=
  Bizook.Capstone.V02.target_of_decl P cs ca ca2 κ h
example (κ : Ledger F p) : G06R2.V02.Target P cs ca ca2 κ ↔ G06R2.V02.decl P ca ca2 κ :=
  Bizook.Capstone.V02.target_iff_decl P cs ca ca2 κ
example (x : Fin p → F) : ¬ G06R2.V02.Target P cs ca ca2 (fun _ _ => 0) :=
  Bizook.Capstone.V02.not_target_zero P cs ca ca2 x

/-! ### 2. Both G-4 modes -/

example (mode : G4Mode) :
    G06R2.V02.Target P cs (caOf mode) P.shape.aux.n2 (declaredLedger (caOf mode) P.shape.aux.n2 q P.shape) :=
  Bizook.Capstone.V02.target_mode P cs mode
example : G06R2.V02.Target P cs (caOf .factor1) P.shape.aux.n2
    (declaredLedger (caOf .factor1) P.shape.aux.n2 q P.shape) :=
  Bizook.Capstone.V02.target_factor1 P cs
example : G06R2.V02.Target P cs (caOf .columnUnion) P.shape.aux.n2
    (declaredLedger (caOf .columnUnion) P.shape.aux.n2 q P.shape) :=
  Bizook.Capstone.V02.target_columnUnion P cs

/-! ### 3. The frozen sum identity -/

example (sh : Shape) (ℓ cardF : ℕ) : V03.sumEq ca ca2 sh ℓ cardF :=
  Bizook.Capstone.V02.sumEq ca ca2 sh ℓ cardF
example : V03.sumEq ca ca2 P.shape (ell p q) (Fintype.card F) :=
  Bizook.Capstone.V02.sumEq_params P ca ca2

/-! ### 4. Links to S06 / M08 / P05 -/

example (idx : SparseIndex F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (κ : Ledger F p) (h : G06R2.V02.Target P idx.denote ca ca2 κ) :
    G06R2.S06.Target P idx decCol prover (Bizook.Capstone.P01.verifier P.code idx.denote) κ
      (Bizook.Capstone.R00.chain idx.denote P.code (Bizook.Capstone.P01.verifier P.code idx.denote))
      ca ca2 :=
  Bizook.Capstone.V02.s06_of_target P idx decCol prover ca ca2 κ h

example (idx : SparseIndex F p q) (κ : Ledger F p) (h : G06R2.V02.Target P idx.denote ca ca2 κ) :
    G06R2.M08.Target P idx (Bizook.Capstone.P00.prover P.code idx.denote)
      (Bizook.Capstone.P01.verifier P.code idx.denote) κ (Bizook.Capstone.M02.psi P.code idx.denote)
      Bizook.Capstone.M02.canon :=
  Bizook.Capstone.V02.m08_of_target P idx ca ca2 κ h

example (idx : SparseIndex F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (mode : G4Mode) :
    G06R2.V02.Target P idx.denote (caOf mode) P.shape.aux.n2
        (Bizook.Capstone.P05.bizookLedger P mode) ∧
    G06R2.S06.Target P idx decCol (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedger P mode)
      (Bizook.Capstone.P05.bizookChain P idx) (caOf mode) P.shape.aux.n2 ∧
    G06R2.M08.Target P idx (Bizook.Capstone.P05.bizookProver P idx)
      (Bizook.Capstone.P05.bizookVerifier P idx) (Bizook.Capstone.P05.bizookLedger P mode)
      (Bizook.Capstone.M02.psi P.code idx.denote) Bizook.Capstone.M02.canon :=
  Bizook.Capstone.V02.named_package_mode P idx decCol mode

end Frozen

/-! ### 5. Concrete instances -/

section Concrete
noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _

/-- GF(2^128), SM-R 2^20 profile, both G-4 modes -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem Bizook.Capstone.Field128 64 (2 ^ 20 - 64))
    (mode : G4Mode) :
    G06R2.V02.Target Profiles.rsParams20.toParams cs (caOf mode) Profiles.smr20.aux.n2
      (declaredLedger (caOf mode) Profiles.smr20.aux.n2 (2 ^ 20 - 64) Profiles.smr20) :=
  Bizook.Capstone.V02.target_mode Profiles.rsParams20.toParams cs mode

/-- the SM-R 2^20 sum identity (cf. V02a's `decide` check of the same numeral) -/
example (mode : G4Mode) :
    V03.sumEq (caOf mode) Profiles.smr20.aux.n2 Profiles.smr20 20 (2 ^ 128) :=
  Bizook.Capstone.V02.sumEq _ _ _ _ _

/-- GF(2^8), the F04 RS bundle -/
example (cs : Bizook.Capstone.Generic.ConstraintSystem GF8 1 1) (mode : G4Mode) :
    G06R2.V02.Target Bizook.Capstone.F04.rsParamsS2.toParams cs (caOf mode)
      Bizook.Capstone.F04.rsParamsS2.toParams.shape.aux.n2
      (declaredLedger (caOf mode) Bizook.Capstone.F04.rsParamsS2.toParams.shape.aux.n2 1
        Bizook.Capstone.F04.rsParamsS2.toParams.shape) :=
  Bizook.Capstone.V02.target_mode _ cs mode

end Concrete

/-! ### 6. Admissibility is necessary for `dom` -/

example : ∀ (ca : CACounts) (ca2 ℓ cardF : ℕ), ¬ G06R2.V02.dom ca ca2 Bizook.Capstone.V02.badShape ℓ cardF :=
  Bizook.Capstone.V02.dom_free_false
example : ¬ ∀ (ca : CACounts) (ca2 : ℕ) (sh : Shape) (ℓ cardF : ℕ), G06R2.V02.dom ca ca2 sh ℓ cardF :=
  fun h => Bizook.Capstone.V02.dom_free_false (fun _ _ => 0) 0 0 0 (h _ _ _ _ _)
