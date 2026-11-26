import Zook.Char2.Model.IOPShape
import Mathlib.Data.ZMod.Basic

/-! Kernel-checked regression cases for the standalone Rust backend schedule.
The ζ barrier and terminal vector cannot disappear from the challenge types. -/
namespace Zook.Char2.Model.ShapeTests
def params : Params := ⟨7, 9, 3, 4, 5, 6⟩
example : params.rounds = 13 := rfl
example : params.commit1Round = 7 := rfl
example : params.queryWeightsRound = 8 := rfl
example : params.sc1Start = 9 := rfl
example : params.terminalRound = 13 := rfl
example : challenge params 32 16 (ZMod 2) 7 = (Fin 5 → Fin 32) := rfl
example : challenge params 32 16 (ZMod 2) 8 = (Fin 5 → ZMod 2) := rfl
example : challenge params 32 16 (ZMod 2) 9 = ZMod 2 := rfl
example : challenge params 32 16 (ZMod 2) 12 = ZMod 2 := rfl
example : challenge params 32 16 (ZMod 2) 13 = (Fin 6 → Fin 16) := rfl
example : challenge params 32 16 (ZMod 2) 14 = PUnit := rfl
example (j : Nat) : Nonempty (challenge params 32 16 (ZMod 2) j) := inferInstance
example (j : Nat) : Fintype (challenge params 32 16 (ZMod 2) j) := inferInstance
end Zook.Char2.Model.ShapeTests
