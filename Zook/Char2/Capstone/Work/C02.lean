import Zook.Char2.Capstone.Work.C01
import LinearCodes.RowAgreement

/-!
# C02 — distance and unique-decoding facts (generic code record + RS instance)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, namespace `G06R2`):

* generic `C02.Target := closeBridge ∧ unique ∧ decSpecOfU ∧ injOfU`
  (`@G06R2.C02.Target : {F} → [Field F] → [DecidableEq F] → Prop`);
* RS `RS.C02 β e := Normalizers β e → (∀ l, RSLevel e l → (levelCode (rsFam β) l).U) ∧
  (∀ sh, RSAux e sh → (auxCode (rsFam β) sh).U)`
  (`@G06R2.RS.C02 : {F} → [Field F] → [DecidableEq F] → [CharP F 2] → (ℕ → F) → ℕ → Prop`).

Regime. `U` is the UNIQUE-decoding regime `2·rad < dist` of every interleaving; nothing here
asserts uniqueness beyond it (no Johnson-range statement). No query-test soundness is inferred.

Contents
* §1 Bridges to ArkLib's Hamming notions: `disagreeRows` IS `hammingDist` over the row alphabet
  `Fin m → F`; the frozen `Close` is `Δ₀(encI v, y) ≤ rad`; triangle inequality.
* §2 `U` ⇔ the row code's pairwise distance exceeds `2·rad` (one differing column suffices):
  `u_iff_row`; with ArkLib's code distance: `u_of_inj_dist`, `dist_of_u`.
* §3 The generic target `c02` (`closeBridge` is definitional; uniqueness by the row triangle
  inequality; `decSpec` returns the close message; `injOfU` is the width-1 case).
* §4 RS: the encoder image is ArkLib's `ReedSolomon.code` (C01 `range_levelCode/range_auxCode`),
  whose distance is `n − K + 1` (`ReedSolomon.dist_eq_of_le`); with `2·rad + K ≤ n` this gives U at
  every RS level and at `W2`. `rs_c02` is the frozen target.
-/

open Zook.Char2.Bsm2
open scoped BigOperators

namespace Zook.Char2.Capstone.C02

/-! ## 1. Row-counted closeness = Hamming distance over the row alphabet -/

section Hamming
variable {F : Type} [DecidableEq F]

theorem disagreeRows_eq_errors {n m : ℕ} (y y' : Fin n → Fin m → F) :
    disagreeRows y y' = (LinearCodes.RowAgreement.errors y y').card := by
  simp [disagreeRows, LinearCodes.RowAgreement.errors]

/-- `disagreeRows` is ArkLib/Mathlib `hammingDist` with the rows `Fin m → F` as symbols -/
theorem disagreeRows_eq_hammingDist {n m : ℕ} (y y' : Fin n → Fin m → F) :
    disagreeRows y y' = hammingDist y y' := (disagreeRows_eq_errors _ _).trans (LinearCodes.RowAgreement.count_eq_hamming y y')

end Hamming

namespace LevelCodeFacts
variable {F : Type} [Field F] [DecidableEq F] (L : LevelCode F)

/-! ## 2. U ⇔ distance of the row code exceeds `2·rad` -/

/-- **U ⇔ row-code distance** (one differing column suffices): every interleaving uniquely
decodes iff any two distinct messages have codewords at Hamming distance `> 2·rad`. -/
theorem u_iff_row :
    L.U ↔ ∀ a b : Fin L.K → F, a ≠ b → 2 * L.rad < hammingDist (L.enc a) (L.enc b) := by
  unfold LevelCode.U
  simp only [disagreeRows_eq_errors]
  exact LinearCodes.RowAgreement.separated_iff L.enc _

/-- A systematic generator recovers each message coordinate from its matching row. -/
theorem systematic (hgen : ∀ x i, L.gen x i = if x.val = i.val then 1 else 0)
    (u : Fin L.K → F) (x : Fin L.n) (i : Fin L.K) (hi : x.val = i.val) : L.enc u x = u i := by
  simp [LevelCode.enc, hgen, hi, Fin.val_inj]

theorem systematic_unique (hgen : ∀ x i, L.gen x i = if x.val = i.val then 1 else 0)
    (hKn : L.K ≤ L.n) (hrad : L.rad = 0) : L.Inj ∧ L.U := by
  have hinj : L.Inj := fun u v eq => funext fun i => by
    rw [← systematic L hgen u ⟨i, i.isLt.trans_le hKn⟩ i rfl,
      ← systematic L hgen v ⟨i, i.isLt.trans_le hKn⟩ i rfl, eq]
  refine ⟨hinj, (u_iff_row L).2 fun a b ne => ?_⟩
  simpa [hrad] using (hammingDist_pos.mpr (fun eq => ne (hinj eq)))

/-- **U from ArkLib's code distance**: INJ and `2·rad < ‖range enc‖₀` give U -/
theorem u_of_inj_dist (hinj : L.Inj) (hd : 2 * L.rad < ‖(Set.range L.enc)‖₀) : L.U :=
  (u_iff_row L).2 fun a b hab => lt_of_lt_of_le hd
    (Code.pairDist_ge_code_mindist_of_ne ⟨a, rfl⟩ ⟨b, rfl⟩ fun h => hab (hinj h))

end LevelCodeFacts

/-! ## 3. The generic target -/

section Generic
variable {F : Type} [Field F] [DecidableEq F]

/-- C02.g1 -/
theorem closeBridge : G06R2.C02.closeBridge (F := F) := fun _ _ _ _ _ => Iff.rfl

/-- C02.g2 U ⇒ uniqueness of the close message (row triangle inequality) -/
theorem unique : G06R2.C02.unique (F := F) := by
  intro L hU w v v' y hv hv'
  unfold LevelCode.Close at hv hv'
  simp only [disagreeRows_eq_errors] at hv hv'
  exact LinearCodes.RowAgreement.unique (enc := L.encI w)
    (fun a b ne => (disagreeRows_eq_errors _ _).subst (hU w a b ne)) hv hv'

/-- A separated code has an unambiguous analysis decoder at every width. -/
theorem decSpecOfU : G06R2.C02.decSpecOfU (F := F) := fun cf n K rad hU m y =>
  LinearCodes.RowAgreement.decode_of_unique
    (unique (G06R2.codeAt cf n K rad) hU m · · y)

/-- C02.g4 U ⇒ INJ (width-1 case) -/
theorem injOfU : G06R2.C02.injOfU (F := F) := by
  intro L hU a b hab
  by_contra hne
  simpa [hab] using (LevelCodeFacts.u_iff_row L).mp hU a b hne

end Generic

/-! ## 4. RS instance: MDS distance `n − K + 1` gives U at every level and at `W2` -/

section RS
variable {F : Type} [Field F] [DecidableEq F] [CharP F 2]

theorem distance {L : LevelCode F} (ev : C01.Evaluation L) :
    ‖(Set.range L.enc)‖₀ = (L.n : ℕ) - L.K + 1 := by
  have := ev.capacity
  haveI : NeZero L.K := ⟨ev.dimension_pos.ne'⟩
  rw [ev.image, ReedSolomon.dist_eq_of_le (by rw [Fintype.card_fin]; omega), Fintype.card_fin]

theorem unique_of_evaluation {L : LevelCode F} (ev : C01.Evaluation L) : L.U :=
  LevelCodeFacts.u_of_inj_dist _ ev.inj (by have := ev.capacity; rw [distance ev]; omega)

/-- for every RS bundle (O1 discharged by F04 `rs_normalizers`): `UHyps` of the RS instance -/
theorem uHyps_rsParams {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}
    (P : RSParams F p q) : G06R2.UHyps (rsFam P.field.β) P.shape :=
  ⟨fun l hl => unique_of_evaluation (C01.levelEvaluation _ (F04.rs_normalizers P) (P.rsLevels l hl)),
   unique_of_evaluation (C01.auxEvaluation _ (F04.rs_normalizers P) P.rsAux)⟩

end RS

end Zook.Char2.Capstone.C02
