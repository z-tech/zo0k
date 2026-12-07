import IOPKnowledge.ProbBridge
import IOPKnowledge.JointLaw
import Mathlib.Data.Matrix.Mul

/-! Prototype: exact simulator-bridging lemmas for the counting `IOPContract.prob`.
Scratch file; not part of any repo. -/

namespace ProbProto

open IOPContract

/-- Shift by a constant in an additive group preserves the uniform law. -/
theorem prob_add_left {R : Type} [AddGroup R] [Fintype R] (c : R) (ev : R → Bool) :
    prob (fun ρ => ev (c + ρ)) = prob ev :=
  IOPKnowledge.ProbBridge.prob_bijective _ (Equiv.addLeft c).bijective ev

/-- **Affine certificate.** If `B ∘ S = A` then `law(A w + B ρ) = law(B ρ)` for uniform `ρ`,
for every `w` and every test. No surjectivity of `B` is needed. -/
theorem prob_affine_certificate {W R V : Type} [AddGroup R] [AddGroup V] [Fintype R]
    (A : W → V) (B : R →+ V) (S : W → R) (cert : ∀ w, B (S w) = A w) (w : W)
    (ev : V → Bool) :
    prob (fun ρ : R => ev (A w + B ρ)) = prob (fun ρ : R => ev (B ρ)) := by
  have h : (fun ρ : R => ev (A w + B ρ)) = fun ρ => (fun r => ev (B r)) (S w + ρ) := by
    funext ρ; simp [map_add, cert]
  rw [h]
  exact prob_add_left (S w) (fun r => ev (B r))

/-- Matrix form of the certificate: `B * S = A` gives `law(A w + B ρ) = law(B ρ)`. -/
theorem prob_affine_certificate_matrix {F : Type} [CommRing F] [Fintype F]
    {m n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] [Fintype m]
    (A : Matrix m k F) (B : Matrix m n F) (S : Matrix n k F) (cert : B * S = A)
    (w : k → F) (ev : (m → F) → Bool) :
    prob (fun ρ : n → F => ev (A.mulVec w + B.mulVec ρ)) =
      prob (fun ρ : n → F => ev (B.mulVec ρ)) := by
  let Bh : (n → F) →+ (m → F) :=
    { toFun := B.mulVec, map_zero' := Matrix.mulVec_zero B, map_add' := Matrix.mulVec_add B }
  exact prob_affine_certificate (fun w => A.mulVec w) Bh (fun w => S.mulVec w)
    (fun w => by
      change B.mulVec (S.mulVec w) = A.mulVec w
      rw [Matrix.mulVec_mulVec, cert]) w ev

/-- Affine image of uniform coins is uniform on the coset `c + range B` (no surjectivity). -/
theorem prob_affine_coset {R V : Type} [AddCommGroup R] [AddCommGroup V] [Fintype R]
    [Fintype V] [DecidableEq V] (B : R →+ V) (c : V) (ev : V → Bool) :
    prob (fun ρ : R => ev (c + B ρ)) = prob (fun r : B.range => ev (c + r)) := by
  classical
  have h := IOPKnowledge.ProbBridge.prob_masked_surjective B.rangeRestrict
    B.rangeRestrict_surjective 0 (fun r : B.range => ev (c + r))
  simpa using h

/-- Surjective linear part: the affine image is uniform on the whole space. -/
theorem prob_affine_surjective {R V : Type} [AddGroup R] [AddGroup V] [Fintype R] [Fintype V]
    (B : R →+ V) (hB : Function.Surjective B) (c : V) (ev : V → Bool) :
    prob (fun ρ : R => ev (c + B ρ)) = prob ev := by
  have h := IOPKnowledge.ProbBridge.prob_masked_surjective B hB 0 (fun v => ev (c + v))
  simp only [add_zero] at h
  rw [h]
  exact prob_add_left c ev

/-- Marginal of a uniform product: the first coordinate is uniform (needs a nonempty
second factor; otherwise the product is empty and `prob` is `0`). -/
theorem prob_fst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (ev : A → Bool) :
    prob (fun x : A × B => ev x.1) = prob ev := by
  classical
  simp only [prob, Fintype.card_prod, Nat.cast_mul]
  have hc : (Finset.univ.filter fun x : A × B => ev x.1 = true) =
      (Finset.univ.filter fun a : A => ev a = true) ×ˢ (Finset.univ : Finset B) := by
    ext x; simp
  rw [hc, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have hB : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ hB]

/-- Product of independent uniforms: an event on independent coordinates factors. -/
theorem prob_prod_mul {A B : Type} [Fintype A] [Fintype B] (e₁ : A → Bool) (e₂ : B → Bool) :
    prob (fun x : A × B => e₁ x.1 && e₂ x.2) = prob e₁ * prob e₂ := by
  classical
  simp only [prob, Fintype.card_prod, Nat.cast_mul]
  have hc : (Finset.univ.filter fun x : A × B => (e₁ x.1 && e₂ x.2) = true) =
      (Finset.univ.filter fun a : A => e₁ a = true) ×ˢ
        (Finset.univ.filter fun b : B => e₂ b = true) := by
    ext x; simp
  rw [hc, Finset.card_product, Nat.cast_mul, mul_div_mul_comm]

/-- **HVZK-shaped corollary.** Public coins `ρ₁` are revealed; the hidden part is
`A ρ₁ w + B ρ₁ ρ₂` with a per-`ρ₁` certificate `B ρ₁ ∘ S ρ₁ = A ρ₁`. The real joint view equals
the simulator's `(ρ₁, B ρ₁ ρ₂)`, which does not mention `w`. -/
theorem prob_affine_certificate_joint {W R₁ R₂ V : Type} [Fintype R₁] [AddGroup R₂]
    [Fintype R₂] [AddGroup V] (A : R₁ → W → V) (B : R₁ → R₂ →+ V) (S : R₁ → W → R₂)
    (cert : ∀ ρ₁ w, B ρ₁ (S ρ₁ w) = A ρ₁ w) (w : W) (test : R₁ → V → Bool) :
    prob (fun c : R₂ × R₁ => test c.2 (A c.2 w + B c.2 c.1)) =
      prob (fun c : R₁ × R₂ => test c.1 (B c.1 c.2)) :=
  IOPKnowledge.JointLaw.prob_joint_of_fiber (fun ρ₁ ρ₂ => A ρ₁ w + B ρ₁ ρ₂)
    (fun ρ₁ ρ₂ => B ρ₁ ρ₂)
    (fun ρ₁ ev => prob_affine_certificate (A ρ₁) (B ρ₁) (S ρ₁) (cert ρ₁) w ev) test

end ProbProto
