import Zook.Relation

/-!
# Zero-knowledge sumcheck IOR (paper §6, Construction 6.3)

A queryless IOR from `R_{C^{≡2^k}, C_zk, sl}` to `R_{C, C_zk, sl'}`.

Message flow: prover sends mask oracles `s₁..s_k` and `μ̃`; verifier sends `ε`; then `k` rounds
of (prover sends `ĥⱼ`, verifier sends `γⱼ`).

## Two places where this model deviates from the paper text — both need sign-off

1. **Weight of the old masks.** The joint constraint contains the constant `c = Σᵢ ⟨ξᵢ, slᵢ(stᵢ)⟩`.
   The verifier's first check `ĥ₁(0) + ĥ₁(1) = ε·μ + μ̃` counts `ε·c` once, each later check halves
   whatever weight round `j-1` gave it, and the output claim `μ' = ĥ_k(γ_k)` is stated against
   `Σᵢ ⟨ξᵢ, ε·slᵢ(stᵢ)⟩`, i.e. weight `ε` again. These three cannot all hold: the weight after `k`
   rounds is forced to be `ε·2^{-k}`. `MaskWeights.fixed` uses `ε·2^{-k}` in the output instance;
   `MaskWeights.paper` is the literal reading. `Zook/Tests/SumcheckVectors.lean` evaluates both on a
   small field: the literal reading fails completeness as soon as an input mask is present.
2. **Degree of `ĥⱼ`.** The paper bounds `ĥⱼ ∈ F^{<max{2,ℓ_zk}}[X]`. The honest `ĥⱼ` contains a product
   of two polynomials that are linear in `X`, so it has degree 2 and needs 3 coefficients. The model
   leaves the coefficient count `d` as a parameter; `Complete` is only satisfiable for `d ≥ 3`,
   `d ≥ ℓ_zk`.
-/

namespace Zook.Sumcheck

variable {F : Type} [Field F] {k ℓz d : ℕ} {L R P A Rz Pz Az N T : Type}

/-- Prover messages. `s` are oracles; `μt` (the paper's `μ̃`) and `h` are read in full. -/
structure Msgs (F Pz Az : Type) (k d : ℕ) where
  s : Fin k → Pz → Az → F
  μt : F
  h : Fin k → Fin d → F

/-- Verifier randomness. -/
structure Chals (F : Type) (k : ℕ) where
  ε : F
  γ : Fin k → F

/-- Honest prover randomness: mask polynomials and their encoding randomness. -/
structure Coins (F Rz : Type) (k ℓz : ℕ) where
  s : Fin k → Fin ℓz → F
  r : Fin k → Rz → F

/-- How the constant `Σᵢ ⟨ξᵢ, slᵢ(stᵢ)⟩` is weighted in round `j` and in the output instance
(both relative to `ε`). See deviation 1 in the module docstring. -/
structure MaskWeights (F : Type) (k : ℕ) where
  round : Fin k → F
  out : F

/-- Literal reading of Construction 6.3: the constant sits inside the sum over the remaining
Boolean variables, and the output form is `×(slᵢ)` with state `(stᵢ, ε)`. -/
def MaskWeights.paper (F : Type) [Field F] (k : ℕ) : MaskWeights F k :=
  ⟨fun j => 2 ^ (k - 1 - (j : ℕ)), 1⟩

/-- The unique weights for which the verifier's checks telescope. Needs `char F ≠ 2`,
which the paper already assumes for zero-knowledge. -/
def MaskWeights.fixed (F : Type) [Field F] (k : ℕ) : MaskWeights F k :=
  ⟨fun j => (2 : F)⁻¹ ^ ((j : ℕ) + 1), (2 : F)⁻¹ ^ k⟩

/-- The running sumcheck claim: `μ⁽⁰⁾ = μ0`, `μ⁽ʲ⁾ = gⱼ(γⱼ)`. Stated over evaluation functions `g`
so that the same definition serves the verifier (`g = peval ∘ h`) and the honest-prover semantics. -/
def claim (μ0 : F) (g : Fin k → F → F) (γ : Fin k → F) : ℕ → F
  | 0 => μ0
  | j + 1 => if h : j < k then g ⟨j, h⟩ (γ ⟨j, h⟩) else 0

/-- Decision phase of Construction 6.3: `gⱼ(0) + gⱼ(1) = μ⁽ʲ⁻¹⁾` for every round. -/
def Checks (μ0 : F) (g : Fin k → F → F) (γ : Fin k → F) : Prop :=
  ∀ j : Fin k, g j 0 + g j 1 = claim μ0 g γ j

instance [DecidableEq F] (μ0 : F) (g : Fin k → F → F) (γ : Fin k → F) :
    Decidable (Checks μ0 g γ) := by
  unfold Checks; infer_instance

/-- Output explicit instance `x'` (Construction 6.3, "Output claims"), with final claim `μ'`.
New masks `sⱼ` get the linear form `ze⋆(γⱼ) = (1, γⱼ, γⱼ², …)` and a trivial `∘`-constraint. -/
def outInst (W : MaskWeights F k) (x : Inst F (Cube k × L) (Fin ℓz) N T) (c : Chals F k) (μ' : F) :
    Inst F L (Fin ℓz) (N ⊕ Fin k) T where
  μ := μ'
  v := fun l => c.ε * foldVec c.γ x.v l
  u := Sum.elim (fun i l => c.ε * W.out * x.u i l) (fun j l => c.γ j ^ (l : ℕ))
  μc := Sum.elim x.μc (fun _ _ => 0)
  V := Sum.elim x.V (fun _ _ _ => 0)

/-- Output implicit instance `y' = (Fold(f, γ), (ξᵢ), (sⱼ))`. It is virtual: a query to
`Fold(f, γ)` at `p` is answered from the single symbol `f(p) ∈ Σ^{2^k}`. -/
def outOrc (y : Orc F P (Cube k × A) Pz Az N) (m : Msgs F Pz Az k d) (c : Chals F k) :
    Orc F P A Pz Az (N ⊕ Fin k) where
  f := foldWord c.γ y.f
  ξ := Sum.elim y.ξ m.s

/-- The verifier's initial claim `ε·μ + μ̃`. -/
def claim0 (x : Inst F (Cube k × L) (Fin ℓz) N T) (m : Msgs F Pz Az k d) (c : Chals F k) : F :=
  c.ε * x.μ + m.μt

/-- **Reference verifier** of Construction 6.3. -/
def verify [DecidableEq F] (W : MaskWeights F k) (x : Inst F (Cube k × L) (Fin ℓz) N T)
    (m : Msgs F Pz Az k d) (c : Chals F k) : Option (Inst F L (Fin ℓz) (N ⊕ Fin k) T) :=
  if Checks (claim0 x m c) (fun j => peval (m.h j)) c.γ then
    some (outInst W x c (claim (claim0 x m c) (fun j => peval (m.h j)) c.γ k))
  else none

/-! ### Honest prover -/

/-- The point `(γ₁, …, γ_{j-1}, X, b_{j+1}, …, b_k)`. -/
def pt (γ : Fin k → F) (j : Fin k) (X : F) (b : Cube k) : Fin k → F :=
  fun i => if i < j then γ i else if i = j then X else bit F (b i)

/-- Representatives of the Boolean assignments to the variables after `j`. -/
def suffix (j : Fin k) : Finset (Cube k) :=
  Finset.univ.filter fun b => ∀ i : Fin k, i ≤ j → b i = false

/-- The honest `μ̃ = Σ_b (s₁(b₁) + ⋯ + s_k(b_k))`. -/
def honestμt (coins : Coins F Rz k ℓz) : F :=
  ∑ b : Cube k, ∑ j, peval (coins.s j) (bit F (b j))

/-- The honest round polynomial `ĥⱼ`, as a function of `X` (Construction 6.3, step 4a). -/
def honestRound [Fintype L] [Fintype N] (W : MaskWeights F k)
    (x : Inst F (Cube k × L) (Fin ℓz) N T) (w : Wit F (Cube k × L) (Cube k × R) (Fin ℓz) Rz N)
    (coins : Coins F Rz k ℓz) (c : Chals F k) (j : Fin k) (X : F) : F :=
  (∑ b ∈ suffix j,
      ((∑ i, peval (coins.s i) (pt c.γ j X b i)) +
        c.ε * dot (foldVec (pt c.γ j X b) w.f) (foldVec (pt c.γ j X b) x.v))) +
    c.ε * W.round j * ∑ i, dot (w.ξ i) (x.u i)

/-- `m` is what the honest prover sends on coins `coins` against challenges `c`.
(`honestRound … j` only reads `c.ε` and `c.γ i` for `i < j`, so this respects the round order.) -/
def IsHonest [Fintype L] [Fintype N] (Ez : ZKEnc F (Fin ℓz) Rz Pz Az) (W : MaskWeights F k)
    (x : Inst F (Cube k × L) (Fin ℓz) N T) (w : Wit F (Cube k × L) (Cube k × R) (Fin ℓz) Rz N)
    (coins : Coins F Rz k ℓz) (c : Chals F k) (m : Msgs F Pz Az k d) : Prop :=
  (∀ j, m.s j = Ez.encode (coins.s j) (coins.r j)) ∧
  m.μt = honestμt coins ∧
  ∀ j X, peval (m.h j) X = honestRound W x w coins c j X

/-- Output witness `w' = (Fold(f, γ), Fold(r, γ), (ξᵢ, rᵢ), (sⱼ, r'ⱼ))`. -/
def outWit (w : Wit F (Cube k × L) (Cube k × R) (Fin ℓz) Rz N) (coins : Coins F Rz k ℓz)
    (c : Chals F k) : Wit F L R (Fin ℓz) Rz (N ⊕ Fin k) where
  f := foldVec c.γ w.f
  r := foldVec c.γ w.r
  ξ := Sum.elim w.ξ coins.s
  ρ := Sum.elim w.ρ coins.r

/-- **Obligation (perfect completeness, Theorem 6.2).** Honest messages pass every check and the
output triple is in the target relation. -/
def Complete [Fintype L] [Fintype N] (E : ZKEnc F L R P A) (Ez : ZKEnc F (Fin ℓz) Rz Pz Az)
    (W : MaskWeights F k) (d : ℕ) : Prop :=
  ∀ (x : Inst F (Cube k × L) (Fin ℓz) N T) (y : Orc F P (Cube k × A) Pz Az N)
    (w : Wit F (Cube k × L) (Cube k × R) (Fin ℓz) Rz N),
    Rel (E.encodeInt k) Ez.encode x y w →
    ∀ (coins : Coins F Rz k ℓz) (c : Chals F k) (m : Msgs F Pz Az k d),
      IsHonest Ez W x w coins c m →
      Checks (claim0 x m c) (fun j => peval (m.h j)) c.γ ∧
      Rel E.encode Ez.encode
        (outInst W x c (claim (claim0 x m c) (fun j => peval (m.h j)) c.γ k))
        (outOrc y m c) (outWit w coins c)

/-- **Obligation.** With `d` coefficients the honest prover always has a message to send. -/
def HonestExists [Fintype L] [Fintype N] (Ez : ZKEnc F (Fin ℓz) Rz Pz Az) (W : MaskWeights F k)
    (d : ℕ) : Prop :=
  ∀ (x : Inst F (Cube k × L) (Fin ℓz) N T) (w : Wit F (Cube k × L) (Cube k × R) (Fin ℓz) Rz N)
    (coins : Coins F Rz k ℓz) (c : Chals F k), ∃ m : Msgs F Pz Az k d, IsHonest Ez W x w coins c m

end Zook.Sumcheck
