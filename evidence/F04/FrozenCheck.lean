import Bizook.Capstone.Work.F04

/-! F04 frozen-type check. Each `example` states a FROZEN target of
`Bizook/Capstone/TargetsRev2.lean` (by its frozen name, and once more fully unfolded by hand)
and closes it with the delivered theorem. A change of a frozen definition or of a delivered
type breaks this file. -/

open Bizook.Bsm2

-- F04 code-free part: the frozen closure statement, by name
example : G06R2.F04.Target := Bizook.Capstone.F04.target

-- F04 code-free part: the frozen statement restated by hand (definitions of `G06R2.F04.Target`)
example : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (p q : ℕ)
    (P : Params F p q),
    (∀ s, G06R2.F04.level P s) ∧ G06R2.F04.aux P ∧ G06R2.F04.level0 P ∧
      (∀ s h, G06R2.F04.step P s h) ∧ G06R2.F04.radDC P :=
  Bizook.Capstone.F04.target

-- each conjunct, fully unfolded
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (s : Fin P.shape.levels.length),
    (P.shape.levels.get s).K ≤ (P.shape.levels.get s).n ∧
      (P.shape.levels.get s).rad < (P.shape.levels.get s).n ∧ 1 ≤ (P.shape.levels.get s).t ∧
      (P.shape.levels.get s).t ≤ (P.shape.levels.get s).κ ∧ 1 ≤ (P.shape.levels.get s).body ∧
      G06R2.agreeA (P.shape.levels.get s).n (P.shape.levels.get s).rad +
          (P.shape.levels.get s).rad + 1 = (P.shape.levels.get s).n :=
  @Bizook.Capstone.F04.level_holds
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q),
    P.shape.K2 ≤ P.shape.aux.n2 ∧ P.shape.aux.rad2 < P.shape.aux.n2 ∧ 1 ≤ P.shape.aux.t2 ∧
      P.shape.aux.t2 ≤ P.shape.aux.κ2 ∧ P.shape.aux.κ2 + 4 ≤ P.shape.K2 :=
  @Bizook.Capstone.F04.aux_holds
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q),
    q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) ∧
      N1 p q ≤ P.shape.level0.m * (P.shape.level0.body + P.shape.level0.carried) ∧
      0 < P.shape.level0.body :=
  @Bizook.Capstone.F04.level0_holds
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q) (s : Fin P.shape.levels.length) (h : s.val + 1 < P.shape.levels.length),
    StepAdm (P.shape.levels.get s) (P.shape.levels.get ⟨s.val + 1, h⟩) :=
  @Bizook.Capstone.F04.step_holds
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : Params F p q),
    (P.shape.level0.n : ℕ) ≤ (P.shape.level0.n - P.shape.level0.rad) + P.shape.level0.rad :=
  @Bizook.Capstone.F04.radDC_holds

-- RS child F04.rs (O1): the frozen definition, by name, for EVERY RS bundle
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q), G06R2.RS.F04normalizers P :=
  @Bizook.Capstone.F04.rs_normalizers

-- RS child, unfolded (`F04normalizers P := Normalizers P.field.β P.field.e`)
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q),
    ∀ j < P.field.e, (LinearCodes.NovelBasis.Wpoly P.field.β j).eval (P.field.β j) ≠ 0 :=
  @Bizook.Capstone.F04.rs_normalizers

-- the protocol-neutral O1 lemma (hypothesis = frozen `BetaIndependent` only)
example : ∀ {F : Type} [Field F] [CharP F 2] (β : ℕ → F) (e : ℕ),
    BetaIndependent e β → G06R2.Normalizers β e :=
  @Bizook.Capstone.F04.normalizers_of_betaIndependent

-- the RS.discharge premise `Normalizers P.field.β P.field.e` is now unconditional
example : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q), G06R2.Normalizers P.field.β P.field.e :=
  @Bizook.Capstone.F04.rs_normalizers

-- non-vacuity: the admissible families are inhabited (generic and RS; GF(2^8) and GF(2^128))
example : Nonempty (Params GF8 1 1) := Bizook.Capstone.F04.params_nonempty
example : Nonempty (RSParams GF8 1 1) := Bizook.Capstone.F04.rsParams_nonempty
noncomputable local instance : DecidableEq Bizook.Capstone.Field128 := Classical.decEq _
example : Nonempty (RSParams Bizook.Capstone.Field128 1 1) :=
  Bizook.Capstone.F04.rsParams128_nonempty
