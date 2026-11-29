import Zook.Char2.Capstone.Work.I00
import Upstreaming.UniformMask
import IOPKnowledge.ProbBridge

/-! # Uniform-mask laws in the IOP contract

The probability and masking arguments live in `Upstreaming.UniformMask`.
This module only transfers them from `seedProb` to the contract's Boolean events.
-/

namespace Zook.Char2.Capstone.M00
open scoped BigOperators

namespace Generic
export LinearCodes.Uniform (seedProb_eq_card_div seedProb_comp_bijective seedProb_comp_surjective_addHom
  seedProb_comp_masked_surjective triangularMask jointMap
  seedProb_joint_mask seedProb_product seedProb_adaptive_joint_mask)
end Generic


/-! ## Contract adapter: statements identical to `Zook.Char2.Model.PadPrivacy` -/

open IOPContract

export IOPKnowledge.ProbBridge (prob_bijective prob_masked_surjective)

end Zook.Char2.Capstone.M00
