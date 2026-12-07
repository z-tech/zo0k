import Zook.Char2.Capstone.Work.R08
import Zook.Char2.Capstone.Work.M01
import Zook.Char2.Capstone.Work.C05
import Zook.Char2.Capstone.Work.R04
/-! Prototype: grind on real characteristic-two / ring lemmas of Zook. Each `example` restates a
production lemma and tries a one-line `grind` proof. -/
open IOPContract Zook.Char2.Bsm2 G06R2
open scoped BigOperators
namespace Proto
open Zook.Char2.Capstone

section
variable {F : Type} [Field F] [CharP F 2]
-- R04.frontStep_eq_decode (6 lines: have h2; simp only [...]; linear_combination ...)
example (run : F) (msg : FrontMsg F) (Y : F) :
    frontStep run msg Y = IOPKnowledge.RoundCodec.decode run ⟨msg.1, ![msg.2.1, msg.2.2]⟩ Y := by
  simp only [frontStep, IOPKnowledge.RoundCodec.decode, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  grind
end

section
variable {F : Type} [Field F] {p q : ℕ}
variable (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (pub : FrontPub F p (ell p q))
-- R08.lamC2_ne_zero (uses lamC2_eq + CharTwo.add_eq_zero)
example [CharP F 2] (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (hne : Qfront (ell p q) pub.ε pub.τ (rowTable cs pub.x w .A) (rowTable cs pub.x w .B)
      (rowTable cs pub.x w .C) M pub.α ≠ pub.R) :
    R08.lamC2 cs pub w M ≠ 0 := by
  grind [R08.lamC2_eq]
end

section
variable {F : Type} [Field F] [CharP F 2]
-- M01.sm23_algebra (11 lines: four index haves, simp only, split_ifs <;> first | omega | ring)
example (μ j : ℕ) (hj : j < μ) (M : Fin (2 * μ) → F) (C Y : F) :
    (if j + 1 < μ then 0 else stageTail μ M) + ((Y * C + stageUni μ M (j + 1) Y) +
        (if _h : j + 1 < μ then stageUni μ M (j + 1 + 1) 1 else 0)) =
      (stageObserve μ M ⟨j, hj⟩).1 + (C + (if j = 0 then coin M 0 else coin M (2 * j - 1))) * Y +
        (stageObserve μ M ⟨j, hj⟩).2 * Y ^ 2 := by
  simp only [stageObserve, stageUni]
  split_ifs <;> grind
end
end Proto
