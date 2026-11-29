import Zook.Char2.Capstone.Work.I00
import Upstreaming.UniformMask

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

theorem prob_bijective {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Bijective f) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  exact Generic.seedProb_comp_bijective f hf (fun b => event b = true)

theorem prob_masked_surjective {A B : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (source : B) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a + source)) = IOPContract.prob event := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  exact Generic.seedProb_comp_masked_surjective f hf source (fun b => event b = true)

end Zook.Char2.Capstone.M00
