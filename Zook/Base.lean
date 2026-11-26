import Mathlib.Tactic.Ring
import Zook.Sumcheck

/-!
# Base IOPP (paper §7, Construction 7.2) and the Theorem 1 protocol (§8, Construction 8.2)

Construction 7.2 is the non-succinct 2-round HVZK IOPP for `R_{C, C_zk, sl}`, used as the base case.
Construction 8.2 = zk-sumcheck (6.3) followed by 7.2 on the folded instance: this is the IOPP of
Theorem 1 / Theorem 8.1 and the first end-to-end target for an implementation.
-/

namespace Zook.Base

variable {F : Type} [Field F] {L R P A Lz Rz Pz Az N T : Type} {t tz : ℕ}

/-- Round 1 prover message: masking oracles `g`, `sᵢ` and the masked targets `μ'`, `μ'ᵢ`. -/
structure Msg1 (F P A Pz Az N T : Type) where
  g : P → A → F
  s : N → Pz → Az → F
  μ' : F
  μc' : N → T → F

/-- Round 2 prover message: the opened combinations `f* = g + γ·f` etc., sent in the clear. -/
structure Msg2 (F L R Lz Rz N : Type) where
  f : L → F
  r : R → F
  ξ : N → Lz → F
  ρ : N → Rz → F

/-- Honest prover randomness. -/
structure Coins (F L R Lz Rz N : Type) where
  g : L → F
  r : R → F
  s : N → Lz → F
  ρ : N → Rz → F

/-- **Reference verifier decision** of Construction 7.2. `xs`, `ys` are the spot-check positions
(the same `ys` are used for every mask oracle, as in the paper). The verifier reads `y.f`, `m1.g`
only at `xs` and `y.ξ i`, `m1.s i` only at `ys`. -/
def Accepts [Fintype L] [Fintype Lz] [Fintype N]
    (E : ZKEnc F L R P A) (Ez : ZKEnc F Lz Rz Pz Az)
    (x : Inst F L Lz N T) (y : Orc F P A Pz Az N)
    (m1 : Msg1 F P A Pz Az N T) (γ : F) (m2 : Msg2 F L R Lz Rz N)
    (xs : Fin t → P) (ys : Fin tz → Pz) : Prop :=
  (∀ i τ, dot (x.V i τ) (m2.ξ i) = m1.μc' i τ + γ * x.μc i τ) ∧
  (dot m2.f x.v + ∑ i, dot (m2.ξ i) (x.u i) = m1.μ' + γ * x.μ) ∧
  (∀ j a, E.encode m2.f m2.r (xs j) a = m1.g (xs j) a + γ * y.f (xs j) a) ∧
  (∀ i j a, Ez.encode (m2.ξ i) (m2.ρ i) (ys j) a = m1.s i (ys j) a + γ * y.ξ i (ys j) a)

/-- Honest round-1 message. -/
def honest1 [Fintype L] [Fintype Lz] [Fintype N]
    (E : ZKEnc F L R P A) (Ez : ZKEnc F Lz Rz Pz Az)
    (x : Inst F L Lz N T) (c : Coins F L R Lz Rz N) : Msg1 F P A Pz Az N T where
  g := E.encode c.g c.r
  s := fun i => Ez.encode (c.s i) (c.ρ i)
  μ' := dot c.g x.v + ∑ i, dot (c.s i) (x.u i)
  μc' := fun i τ => dot (x.V i τ) (c.s i)

/-- Honest round-2 message. -/
def honest2 (w : Wit F L R Lz Rz N) (c : Coins F L R Lz Rz N) (γ : F) : Msg2 F L R Lz Rz N where
  f := c.g + γ • w.f
  r := c.r + γ • w.r
  ξ := fun i => c.s i + γ • w.ξ i
  ρ := fun i => c.ρ i + γ • w.ρ i

/-- **Perfect completeness of Construction 7.2** (Theorem 7.1), proved. -/
theorem complete [Fintype L] [Fintype Lz] [Fintype N]
    (E : ZKEnc F L R P A) (Ez : ZKEnc F Lz Rz Pz Az)
    (x : Inst F L Lz N T) (y : Orc F P A Pz Az N) (w : Wit F L R Lz Rz N)
    (h : Rel E.encode Ez.encode x y w) (c : Coins F L R Lz Rz N) (γ : F)
    (xs : Fin t → P) (ys : Fin tz → Pz) :
    Accepts E Ez x y (honest1 E Ez x c) γ (honest2 w c γ) xs ys := by
  obtain ⟨hf, hξ, hc, hj⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i τ
    simp only [honest1, honest2, dot_add_right, dot_smul_right, hc]
  · have hj' : dot w.f x.v + ∑ i, dot (w.ξ i) (x.u i) = x.μ := hj
    simp only [honest1, honest2, dot_add_left, dot_smul_left, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← hj']
    ring
  · intro j a
    simp only [honest1, honest2, ZKEnc.encode_add_smul, hf, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  · intro i j a
    simp only [honest1, honest2, ZKEnc.encode_add_smul, hξ i, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]

end Zook.Base

namespace Zook.Thm1

variable {F : Type} [Field F] {k ℓz d t tz : ℕ} {L R P A Rz Pz Az N T : Type}

/-- **Reference verifier of Construction 8.2** (the Theorem 1 IOPP): run the sumcheck checks, then the
base IOPP on the folded instance `(x', y')`. The spot check of `Fold(f, γ)` at `xs j` reads the one
symbol `y.f (xs j) ∈ Σ^{2^k}`. -/
def Accepts [Fintype L] [Fintype N] [DecidableEq F]
    (E : ZKEnc F L R P A) (Ez : ZKEnc F (Fin ℓz) Rz Pz Az) (W : Sumcheck.MaskWeights F k)
    (x : Inst F (Cube k × L) (Fin ℓz) N T) (y : Orc F P (Cube k × A) Pz Az N)
    (ms : Sumcheck.Msgs F Pz Az k d) (cs : Sumcheck.Chals F k)
    (m1 : Base.Msg1 F P A Pz Az (N ⊕ Fin k) T) (γ : F)
    (m2 : Base.Msg2 F L R (Fin ℓz) Rz (N ⊕ Fin k))
    (xs : Fin t → P) (ys : Fin tz → Pz) : Prop :=
  ∃ x', Sumcheck.verify W x ms cs = some x' ∧
    Base.Accepts E Ez x' (Sumcheck.outOrc y ms cs) m1 γ m2 xs ys

end Zook.Thm1
