import Bizook.Capstone.Work.M00
import Bizook.Model.PadPrivacy

/-! M00 frozen-type check: exact PadPrivacy statements, plus definitional equality of the
adapter statements with the originals (proof irrelevance makes the two theorems `rfl`-equal). -/

open Bizook.Capstone.M00

example {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Bijective f) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event :=
  prob_bijective f hf event

example {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event :=
  prob_surjective_addHom f hf event

example {A B : Type} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (source : B) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a + source)) = IOPContract.prob event :=
  prob_masked_surjective f hf source event

example {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : A →+ B)
    (hf : Function.Surjective f) (source : B) (shift : A → C) (event : B × C → Bool) :
    IOPContract.prob (fun coins : A × C =>
      event (f coins.1 + source, coins.2 + shift coins.1)) = IOPContract.prob event :=
  prob_joint_mask f hf source shift event

example {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : C → A →+ B)
    (hf : ∀ u, Function.Surjective (f u)) (source : C → B) (shift : A → C)
    (event : B × C → Bool) :
    IOPContract.prob (fun coins : A × C =>
      let u := coins.2 + shift coins.1
      event (f u coins.1 + source u,u)) = IOPContract.prob event :=
  prob_adaptive_joint_mask f hf source shift event

example {A B : Type} [Fintype A] [Fintype B] (event : A → B → Bool) :
    IOPContract.prob (fun x : A × B => event x.1 x.2) =
      (∑ a : A, IOPContract.prob (event a)) / Fintype.card A :=
  prob_product event

/-! Same statements as the originals (types are syntactically identical up to proof terms). -/
example : @Bizook.Model.PadPrivacy.prob_bijective = @prob_bijective := rfl
example : @Bizook.Model.PadPrivacy.prob_surjective_addHom = @prob_surjective_addHom := rfl
example : @Bizook.Model.PadPrivacy.prob_masked_surjective = @prob_masked_surjective := rfl
example : @Bizook.Model.PadPrivacy.prob_joint_mask = @prob_joint_mask := rfl
example : @Bizook.Model.PadPrivacy.prob_adaptive_joint_mask = @prob_adaptive_joint_mask := rfl

/-! Generic layer (z-lean `seedProb`, Prop events). -/
open Generic LinearCodes

example {A B : Type*} [Fintype A] [Fintype B] (f : A → B) (hf : Function.Bijective f)
    (P : B → Prop) : seedProb (fun a => P (f a)) = seedProb P := seedProb_comp_bijective f hf P

example {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B)
    (hf : Function.Surjective f) (P : B → Prop) :
    seedProb (fun a => P (f a)) = seedProb P := seedProb_comp_surjective_addHom f hf P

example {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B)
    (hf : Function.Surjective f) (source : B) (P : B → Prop) :
    seedProb (fun a => P (f a + source)) = seedProb P :=
  seedProb_comp_masked_surjective f hf source P

example {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : A →+ B)
    (hf : Function.Surjective f) (source : B) (shift : A → C) (P : B × C → Prop) :
    seedProb (fun coins : A × C => P (f coins.1 + source, coins.2 + shift coins.1)) =
      seedProb P := seedProb_joint_mask f hf source shift P

example {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : C → A →+ B)
    (hf : ∀ u, Function.Surjective (f u)) (source : C → B) (shift : A → C) (P : B × C → Prop) :
    seedProb (fun coins : A × C =>
      let u := coins.2 + shift coins.1
      P (f u coins.1 + source u, u)) = seedProb P :=
  seedProb_adaptive_joint_mask f hf source shift P

example {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop) :
    seedProb (fun x : A × B => P x.1 x.2) = (∑ a : A, seedProb (P a)) / Fintype.card A :=
  seedProb_product P

/-- Zero/boundary: bijection law on empty coin spaces (both sides 0). -/
example : seedProb (fun a : Empty => (fun b : Empty => True) (id a)) = seedProb (fun b : Empty => True) :=
  seedProb_comp_bijective id Function.bijective_id _
