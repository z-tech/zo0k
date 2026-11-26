import Bizook.Capstone.Work.F05
open Bizook.Capstone Bizook.Capstone.R1CSExamples Bizook.Capstone.R1CSIndex Bizook.Capstone.R1CSBridge
example : ∀ {F : Type} [Field F] (v w : Fin 2 → F), (exSys F).Sat v w ↔ w 0 * w 0 = w 0 ∧ v 1 * v 0 = w 1 := @exSys_sat_iff
example : ∀ {F : Type} [Field F] (b : F), b * b = b ↔ b = 0 ∨ b = 1 := @bit_iff
example : ∀ {F : Type} [Field F] (x : F) (w : Fin 2 → F), (exSys F).Sat (withOne (fun _ : Fin 1 => x)) w ↔ (w 0 = 0 ∨ w 0 = 1) ∧ w 1 = x := @exSys_sat_withOne_iff
example : ∀ {F : Type} [Field F] (g x : F), g ≠ 0 → g ≠ 1 → ∀ y : F, ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![g, y] := @nonbit_in_bit_slot_rejected
example : ∀ {F : Type} [Field F] (y b : F), (b = 0 ∨ b = 1) → (exSys F).Sat (withOne (fun _ : Fin 1 => y)) ![b, y] := @free_coordinate_arbitrary
example : ∀ {F : Type} [Field F] (x x' b y : F), x' ≠ x → (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![b, y] → ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x')) ![b, y] := @public_binding
example : ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 ∧ (exSys Field128 : ConstraintSystem 2 2).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] := target_accepts_nonboolean_witness
example : ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 ∧ R1CS.relation Field128 (squareSize 2 2) (toArkStatement (withOne (fun _ : Fin 1 => g))) (toArkMatrices (exSys Field128 : ConstraintSystem 2 2)) (toArkWitness ![0, g]) := ark_relation_accepts_nonboolean_witness
example : ∀ (x x' : Field128), x' ≠ x → (exSys Field128 : ConstraintSystem 2 2).Sat (withOne (fun _ : Fin 1 => x)) ![0, x] ∧ ¬ (exSys Field128 : ConstraintSystem 2 2).Sat (withOne (fun _ : Fin 1 => x')) ![0, x] := target_public_binding
example : ∀ (x x' : Field128), x' ≠ x → ¬ R1CS.relation Field128 (squareSize 2 2) (toArkStatement (withOne (fun _ : Fin 1 => x'))) (toArkMatrices (exSys Field128 : ConstraintSystem 2 2)) (toArkWitness ![0, x]) := ark_public_binding
example : ∀ x : Field128, x ≠ 0 → (exSys Field128 : ConstraintSystem 2 2).Sat ![0, x] ![0, 0] ∧ ¬ (exSys Field128 : ConstraintSystem 2 2).Sat (withOne (fun _ : Fin 1 => x)) ![0, 0] := target_unpinned_accepts_wrong
