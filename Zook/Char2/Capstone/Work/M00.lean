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

theorem prob_surjective_addHom {A B : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  exact Generic.seedProb_comp_surjective_addHom f hf (fun b => event b = true)

theorem prob_masked_surjective {A B : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (source : B) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a + source)) = IOPContract.prob event := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  exact Generic.seedProb_comp_masked_surjective f hf source (fun b => event b = true)

theorem prob_joint_mask {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : A →+ B)
    (hf : Function.Surjective f) (source : B) (shift : A → C)
    (event : B × C → Bool) :
    IOPContract.prob (fun coins : A × C =>
      event (f coins.1 + source, coins.2 + shift coins.1)) =
      IOPContract.prob event := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  exact Generic.seedProb_joint_mask f hf source shift (fun x => event x = true)

theorem prob_adaptive_joint_mask {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : C → A →+ B)
    (hf : ∀ u, Function.Surjective (f u)) (source : C → B) (shift : A → C)
    (event : B × C → Bool) :
    IOPContract.prob (fun coins : A × C =>
      let u := coins.2 + shift coins.1
      event (f u coins.1 + source u,u)) = IOPContract.prob event := by
  rw [I00.prob_eq_seedProb, I00.prob_eq_seedProb]
  exact Generic.seedProb_adaptive_joint_mask f hf source shift (fun x => event x = true)

/-- Product-space averaging in contract form (for sequential composition, M06). -/
theorem prob_product {A B : Type} [Fintype A] [Fintype B] (event : A → B → Bool) :
    IOPContract.prob (fun x : A × B => event x.1 x.2) =
      (∑ a : A, IOPContract.prob (event a)) / Fintype.card A := by
  rw [I00.prob_eq_seedProb]
  simp_rw [I00.prob_eq_seedProb (e := event _)]
  exact Generic.seedProb_product (fun a b => event a b = true)

end Zook.Char2.Capstone.M00
