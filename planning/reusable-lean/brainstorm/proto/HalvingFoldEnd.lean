import CastEnd
import HalvingFoldMod
open StageProgram
namespace HalvingFold
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]
def protocol1 (n : ℕ) : Block (claim F (2^n)) (claim F 1) :=
  (protocol F n).castEnd (by simp)
theorem protocol1_length (n : ℕ) : (protocol1 F n).length = n := by
  simp [protocol1, Block.length_castEnd, protocol_length]
end HalvingFold
