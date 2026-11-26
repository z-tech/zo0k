import Zook.Base
import Zook.Security

/-!
# Construction 7.2 as an instance of the generic `IOR` model

This is the pattern every Zook construction should follow: the protocol is a *value* of type `IOR`,
and its properties are the generic `IOR.Complete` / `IOR.RBRKnowledgeSound` applied to that value.
-/

namespace Zook.Base

open Classical

variable {F : Type} [Field F] {L R P A Lz Rz Pz Az N T : Type} {t tz : ℕ}

/-- Challenge spaces: round 0 is the combination randomness `γ`, round 1 the spot-check positions. -/
abbrev Chal (F P Pz : Type) (t tz : ℕ) : ℕ → Type
  | 0 => F
  | 1 => (Fin t → P) × (Fin tz → Pz)
  | _ => Unit

/-- Construction 7.2 as an IOR to the trivial relation, i.e. an IOPP (Remark 3.5). -/
noncomputable def ior [Fintype L] [Fintype Lz] [Fintype N]
    (E : ZKEnc F L R P A) (Ez : ZKEnc F Lz Rz Pz Az) :
    IOR (Inst F L Lz N T) (Orc F P A Pz Az N) (Wit F L R Lz Rz N) Unit Unit Unit
      (Msg1 F P A Pz Az N T ⊕ Msg2 F L R Lz Rz N) (Coins F L R Lz Rz N) (Chal F P Pz t tz) where
  rounds := 2
  prover := fun x _ w c tr =>
    match tr with
    | [(_, ⟨0, γ⟩)] => Sum.inr (honest2 w c γ)
    | _ => Sum.inl (honest1 E Ez x c)
  proverOut := fun _ _ _ _ _ => ()
  verifier := fun x y tr =>
    match tr with
    | [(Sum.inl m1, ⟨0, γ⟩), (Sum.inr m2, ⟨1, q⟩)] =>
      if Accepts E Ez x y m1 γ m2 q.1 q.2 then some ((), ()) else none
    | _ => none

/-- Perfect completeness of Construction 7.2, in the generic model. -/
theorem ior_complete [Fintype L] [Fintype Lz] [Fintype N]
    (E : ZKEnc F L R P A) (Ez : ZKEnc F Lz Rz Pz Az) :
    IOR.Complete
      (ior E Ez : IOR (Inst F L Lz N T) (Orc F P A Pz Az N) (Wit F L R Lz Rz N) Unit Unit Unit
        (Msg1 F P A Pz Az N T ⊕ Msg2 F L R Lz Rz N) (Coins F L R Lz Rz N) (Chal F P Pz t tz))
      (fun x y w => Rel E.encode Ez.encode x y w) (fun _ _ _ => True) := by
  intro x y w h c cs
  refine ⟨(), (), ?_, trivial⟩
  have hacc := complete E Ez x y w h c (cs 0) (cs 1).1 (cs 1).2
  simp [IOR.honestTr, ior, hacc]

end Zook.Base
