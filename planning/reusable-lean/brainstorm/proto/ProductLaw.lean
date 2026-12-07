import IOPKnowledge.SpotCheck

/-! Library candidate (W51): the law of answers from two independent coin blocks. If each block's
answers have the law of a simulator, the pair has the law of the product simulator, for EVERY test
on the pair. This is the composition step of HVZK for blocks with per-phase prover coins. -/
open IOPContract IOPKnowledge

namespace ProductLaw

/-- swap the factors of a product sample space -/
theorem prob_swap {A B : Type} [Fintype A] [Fintype B] (E : A → B → Bool) :
    prob (fun ω : A × B => E ω.1 ω.2) = prob (fun ω : B × A => E ω.2 ω.1) :=
  Conditioning.prob_comp_equiv (Equiv.prodComm A B) (fun ω : B × A => E ω.2 ω.1)

/-- replace the second factor by one with the same law -/
theorem prob_snd_law {A C Y Z : Type} [Fintype A] [Fintype C] [Fintype Y]
    (f : C → Z) (s : Y → Z) (h : ∀ ev : Z → Bool, prob (fun c => ev (f c)) = prob (fun y => ev (s y)))
    (E : A → Z → Bool) :
    prob (fun ω : A × C => E ω.1 (f ω.2)) = prob (fun ω : A × Y => E ω.1 (s ω.2)) := by
  rw [SpotCheck.prob_prod_eq_sum_div (fun a c => E a (f c)),
    SpotCheck.prob_prod_eq_sum_div (fun a y => E a (s y))]
  congr 1
  exact Finset.sum_congr rfl fun a _ => h (E a)

/-- **Product law.** Independent coin blocks with simulated laws compose. -/
theorem prob_pair_law {C₁ C₂ Y₁ Y₂ A₁ A₂ : Type} [Fintype C₁] [Fintype C₂] [Fintype Y₁] [Fintype Y₂]
    (f₁ : C₁ → A₁) (s₁ : Y₁ → A₁) (f₂ : C₂ → A₂) (s₂ : Y₂ → A₂)
    (h₁ : ∀ ev : A₁ → Bool, prob (fun c => ev (f₁ c)) = prob (fun y => ev (s₁ y)))
    (h₂ : ∀ ev : A₂ → Bool, prob (fun c => ev (f₂ c)) = prob (fun y => ev (s₂ y)))
    (ev : A₁ × A₂ → Bool) :
    prob (fun c : C₁ × C₂ => ev (f₁ c.1, f₂ c.2)) = prob (fun y : Y₁ × Y₂ => ev (s₁ y.1, s₂ y.2)) := by
  calc prob (fun c : C₁ × C₂ => ev (f₁ c.1, f₂ c.2))
      = prob (fun ω : C₁ × Y₂ => ev (f₁ ω.1, s₂ ω.2)) :=
        prob_snd_law f₂ s₂ h₂ (fun c₁ a₂ => ev (f₁ c₁, a₂))
    _ = prob (fun ω : Y₂ × C₁ => ev (f₁ ω.2, s₂ ω.1)) := prob_swap (fun c₁ y₂ => ev (f₁ c₁, s₂ y₂))
    _ = prob (fun ω : Y₂ × Y₁ => ev (s₁ ω.2, s₂ ω.1)) :=
        prob_snd_law f₁ s₁ h₁ (fun y₂ a₁ => ev (a₁, s₂ y₂))
    _ = prob (fun y : Y₁ × Y₂ => ev (s₁ y.1, s₂ y.2)) := (prob_swap (fun y₁ y₂ => ev (s₁ y₁, s₂ y₂))).symm

-- a non-trivial check: one-time pads on two independent blocks are jointly uniform
example {F : Type} [Field F] [Fintype F] (w₁ w₂ : F) (ev : F × F → Bool) :
    prob (fun c : F × F => ev (w₁ + c.1, w₂ + c.2)) = prob (fun y : F × F => ev (y.1, y.2)) :=
  prob_pair_law (fun c => w₁ + c) id (fun c => w₂ + c) id
    (fun ev => Conditioning.prob_comp_equiv (Equiv.addLeft w₁) ev)
    (fun ev => Conditioning.prob_comp_equiv (Equiv.addLeft w₂) ev) ev

end ProductLaw
#print axioms ProductLaw.prob_pair_law
