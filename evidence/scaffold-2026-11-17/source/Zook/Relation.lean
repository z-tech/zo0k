import Zook.Encoding
import Review.R1CS

/-!
# Relations (paper §5 and §11)

The committed sumcheck relation `R_{C, C_zk, sl}` of Definition 5.8, its proximity relaxation. R1CS
(Definition 11.2) is in `Review.R1CS`.

**Denotational instances.** The paper's explicit instance carries *succinct states* `st` and a fixed
succinct linear form `sl`, and the relation only ever uses the vector `sl(st)`. `Inst` stores that
vector directly. A succinct state is therefore an implementation-level *representation* of an `Inst`;
the obligation on an implementation is that its state evaluates to the vector stored here.

Mask oracles are indexed by an arbitrary finite type `N` (the paper's `[n]`), so that "the `n` old
masks plus `k` new ones" is `N ⊕ Fin k` with no index arithmetic.
-/

namespace Zook

/-- Explicit instance `x = ((μ, st, (stᵢ)), ((μᵢ, st∘ᵢ)))` of Definition 5.8, denotationally.
`T` indexes the rows of the per-mask constraints `sl∘ᵢ(st∘ᵢ) · ξᵢ = μᵢ` (pad with zero rows). -/
structure Inst (F L Lz N T : Type) where
  /-- target `μ` of the joint constraint -/
  μ : F
  /-- `sl(st)` : constraint vector on the main message -/
  v : L → F
  /-- `slᵢ(stᵢ)` : constraint vector on mask `i` -/
  u : N → Lz → F
  /-- `μᵢ` -/
  μc : N → T → F
  /-- `sl∘ᵢ(st∘ᵢ)` -/
  V : N → T → Lz → F

/-- Implicit instance `y = (f, (ξᵢ))`: the oracles. -/
structure Orc (F P A Pz Az N : Type) where
  f : P → A → F
  ξ : N → Pz → Az → F

/-- Witness `w = (f, r, (ξᵢ, rᵢ))`. -/
structure Wit (F L R Lz Rz N : Type) where
  f : L → F
  r : R → F
  ξ : N → Lz → F
  ρ : N → Rz → F

variable {F : Type} [Field F] {L R P A Lz Rz Pz Az N T : Type}

/-- The joint constraint `⟨f, sl(st)⟩ + Σᵢ ⟨ξᵢ, slᵢ(stᵢ)⟩ = μ`. -/
def Inst.Joint [Fintype L] [Fintype Lz] [Fintype N]
    (x : Inst F L Lz N T) (w : Wit F L R Lz Rz N) : Prop :=
  dot w.f x.v + ∑ i, dot (w.ξ i) (x.u i) = x.μ

instance [Fintype L] [Fintype Lz] [Fintype N] [DecidableEq F]
    (x : Inst F L Lz N T) (w : Wit F L R Lz Rz N) : Decidable (x.Joint w) := by
  unfold Inst.Joint; infer_instance

/-- **Definition 5.8**, `R_{C, C_zk, sl}`. The main encoding is passed as a function so that the same
definition covers `C` (`E.encode`) and `C^{≡2^k}` (`E.encodeInt k`). -/
def Rel [Fintype L] [Fintype Lz] [Fintype N]
    (enc : (L → F) → (R → F) → P → A → F) (encz : (Lz → F) → (Rz → F) → Pz → Az → F)
    (x : Inst F L Lz N T) (y : Orc F P A Pz Az N) (w : Wit F L R Lz Rz N) : Prop :=
  y.f = enc w.f w.r ∧
  (∀ i, y.ξ i = encz (w.ξ i) (w.ρ i)) ∧
  (∀ i τ, dot (x.V i τ) (w.ξ i) = x.μc i τ) ∧
  x.Joint w

/-- **Definition 5.8**, relaxed relation `R̃^{δ,δ_zk}`: the oracles are only required to be close to
oracles `ȳ` that satisfy the exact relation. This is the relation that soundness is stated for. -/
def RelRelaxed [Fintype L] [Fintype Lz] [Fintype N] [Fintype P] [Fintype Pz]
    (enc : (L → F) → (R → F) → P → A → F) (encz : (Lz → F) → (Rz → F) → Pz → Az → F)
    (δ δz : ℝ) (x : Inst F L Lz N T) (y : Orc F P A Pz Az N)
    (w : Wit F L R Lz Rz N × Orc F P A Pz Az N) : Prop :=
  relDist y.f w.2.f ≤ δ ∧ (∀ i, relDist (y.ξ i) (w.2.ξ i) ≤ δz) ∧ Rel enc encz x w.2 w.1

end Zook
