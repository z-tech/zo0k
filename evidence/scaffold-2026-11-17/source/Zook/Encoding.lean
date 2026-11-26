import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Zook.Basic

/-!
# Zero-knowledge encodings (paper §3.2)

`ZKEnc F L R P A` is a linear randomized encoding `Enc_C : F^L × F^R → Σ^P` with `Σ = F^A`
(Definitions 3.16–3.17). The code `C` is its image. Everything in Zook is generic in this object:
the choice of code (Reed–Solomon, amplified RS, a linear-time code) is a parameter of the system.
-/

namespace Zook

/-- A linear encoding with message index `L`, randomness index `R`, block positions `P`
and alphabet `Σ = F^A` (Definition 3.17: linearity is what "generating matrix" gives). -/
structure ZKEnc (F : Type) [Field F] (L R P A : Type) where
  enc : ((L → F) × (R → F)) →ₗ[F] (P → A → F)

namespace ZKEnc

variable {F : Type} [Field F] {L R P A : Type} {k : ℕ}

/-- `Enc_C(f, r)`. -/
def encode (E : ZKEnc F L R P A) (f : L → F) (r : R → F) : P → A → F := E.enc (f, r)

/-- Membership in the code `C = Enc_C(F^L, F^R)`. -/
def IsCodeword (E : ZKEnc F L R P A) (u : P → A → F) : Prop := ∃ f r, E.encode f r = u

/-- The `2^k`-interleaved encoding `Enc_{C^{≡2^k}}` (Definition 3.22): row `b` of the word is the
encoding of row `b` of the message with row `b` of the randomness. -/
def encodeInt (E : ZKEnc F L R P A) (k : ℕ) (f : Cube k × L → F) (r : Cube k × R → F) :
    P → Cube k × A → F :=
  fun p ba => E.encode (fun l => f (ba.1, l)) (fun r' => r (ba.1, r')) p ba.2

theorem encode_add_smul (E : ZKEnc F L R P A) (f₁ f₂ : L → F) (r₁ r₂ : R → F) (c : F) :
    E.encode (f₁ + c • f₂) (r₁ + c • r₂) = E.encode f₁ r₁ + c • E.encode f₂ r₂ := by
  show E.enc ((f₁, r₁) + c • (f₂, r₂)) = _
  rw [map_add, map_smul]
  rfl

/-- **Lemma 3.26** ("encode then fold = fold then encode"), for the full fold `j = k`. -/
theorem foldWord_encodeInt (E : ZKEnc F L R P A) (γ : Fin k → F)
    (f : Cube k × L → F) (r : Cube k × R → F) :
    foldWord γ (E.encodeInt k f r) = E.encode (foldVec γ f) (foldVec γ r) := by
  have key : ((foldVec γ f, foldVec γ r) : (L → F) × (R → F)) =
      ∑ b : Cube k, eqW b γ •
        ((fun l => f (b, l), fun r' => r (b, r')) : (L → F) × (R → F)) := by
    refine Prod.ext ?_ ?_
    · funext l; simp [foldVec, Prod.fst_sum, Finset.sum_apply]
    · funext l; simp [foldVec, Prod.snd_sum, Finset.sum_apply]
  funext p a
  simp only [encode, key, map_sum, map_smul, foldWord, encodeInt, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Encoding from generating matrices `G_C = [G# | G$]` (Definition 3.17). -/
def ofMatrix [Fintype L] [Fintype R] (G : Matrix (P × A) L F) (H : Matrix (P × A) R F) :
    ZKEnc F L R P A where
  enc :=
    { toFun := fun fr p a => G.mulVec fr.1 (p, a) + H.mulVec fr.2 (p, a)
      map_add' := by
        intro x y; funext p a
        simp [Matrix.mulVec_add]; ring
      map_smul' := by
        intro c x; funext p a
        simp [Matrix.mulVec_smul, mul_add] }

/-- Reed–Solomon with randomness in the top coefficients (the shape used in Lemma 9.5):
`Enc(f, r)(p) = Σⱼ fⱼ·xₚʲ + Σⱼ rⱼ·xₚ^{ℓ+j}`. -/
def reedSolomon {ℓ r : ℕ} (dom : P → F) : ZKEnc F (Fin ℓ) (Fin r) P Unit :=
  ofMatrix (fun pa j => dom pa.1 ^ (j : ℕ)) (fun pa j => dom pa.1 ^ (ℓ + (j : ℕ)))

open Classical in
/-- **Definition 3.16**: `t`-query zero-knowledge encoding with error `ζ`. Any `≤ t` positions of
a fresh encoding are `ζ`-close to a distribution that does not depend on the message.
(The paper also asks the simulator to be polynomial-time; that is not expressed here.) -/
def IsZK [Fintype F] [Fintype R] [Fintype A] (E : ZKEnc F L R P A) (t : ℕ) (ζ : ℝ) : Prop :=
  ∃ sim : (S : Finset P) → (S → A → F) → ℝ,
    (∀ S, IsDist (sim S)) ∧
    ∀ (msg : L → F) (S : Finset P), S.card ≤ t →
      tvDist (pushUniform fun r : R → F => fun p : S => E.encode msg r p) (sim S) ≤ ζ

/-- **Proposition 3.19** as an obligation: RS with `r` random coefficients is perfectly
`r`-query zero-knowledge. The side conditions (distinct, non-zero evaluation points) are ours:
the paper does not state them, but the claim is false at `x = 0` for this encoding. -/
def Prop_3_19 [Fintype F] {ℓ r : ℕ} (dom : P → F) : Prop :=
  Function.Injective dom → (∀ p, dom p ≠ 0) →
    (reedSolomon (ℓ := ℓ) (r := r) dom).IsZK r 0

end ZKEnc
end Zook
