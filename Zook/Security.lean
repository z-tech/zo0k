import Zook.Basic

/-!
# Security notions for IORs (paper §3.1)

A deliberately small, protocol-independent statement of what the paper proves about each
construction: perfect completeness (Definition 3.4) and round-by-round knowledge soundness with a
straight-line extractor (Definitions 3.6–3.7). The contract between an implementation and the Lean
reference is in `Review.Conformance`.

Modelling choices:

* A round is one prover message followed by one verifier challenge. Round `i` draws its challenge
  uniformly from `Chal i`; prover messages live in one type `Msg` (a sum over rounds).
* The verifier is a function of the whole transcript. *Which positions it reads* is not tracked
  here; it matters for zero-knowledge and for the Merkle compilation, not for soundness.
* The knowledge state is only defined after verifier moves. The paper's "prover moves" clause
  (a prover message cannot turn state 0 into state 1) is built in by reading the state before the
  prover message, which is the usual equivalent formulation.

**Not yet formalized: honest-verifier zero-knowledge for IORs (Definitions 4.1–4.2) and the
composition theorem (Theorem 4.5).** They need verifier views, non-adaptive query-bounded
distinguishers and simulators with oracle access; that is the next layer of this model.
-/

namespace Zook

/-- A public-coin interactive oracle reduction from a relation on `(X, Y, W)` to one on
`(X', Y', W')`. `Coins` is the honest prover's randomness. -/
structure IOR (X Y W X' Y' W' Msg Coins : Type) (Chal : ℕ → Type) where
  rounds : ℕ
  /-- honest prover's next message given the transcript so far -/
  prover : X → Y → W → Coins → List (Msg × Sigma Chal) → Msg
  /-- honest prover's output witness -/
  proverOut : X → Y → W → Coins → List (Msg × Sigma Chal) → W'
  /-- verifier: reject, or output a new explicit and implicit instance -/
  verifier : X → Y → List (Msg × Sigma Chal) → Option (X' × Y')

namespace IOR

variable {X Y W X' Y' W' Msg Coins K : Type} {Chal : ℕ → Type}

/-- Transcript of the first `n` rounds of an honest execution against challenges `cs`. -/
def honestTr (π : IOR X Y W X' Y' W' Msg Coins Chal) (x : X) (y : Y) (w : W) (c : Coins)
    (cs : ∀ i, Chal i) : ℕ → List (Msg × Sigma Chal)
  | 0 => []
  | n + 1 =>
    honestTr π x y w c cs n ++ [(π.prover x y w c (honestTr π x y w c cs n), ⟨n, cs n⟩)]

/-- **Definition 3.4**, perfect completeness. -/
def Complete (π : IOR X Y W X' Y' W' Msg Coins Chal)
    (R : X → Y → W → Prop) (R' : X' → Y' → W' → Prop) : Prop :=
  ∀ x y w, R x y w → ∀ (c : Coins) (cs : ∀ i, Chal i),
    ∃ x' y', π.verifier x y (π.honestTr x y w c cs π.rounds) = some (x', y') ∧
      R' x' y' (π.proverOut x y w c (π.honestTr x y w c cs π.rounds))

/-- **Definitions 3.6–3.7**, round-by-round knowledge soundness with relaxation `(R̃, R̃')` and
per-round errors `err`. `K` is the type of knowledge-state witnesses (a sum of the per-round
witness types); `ext` is the deterministic straight-line extractor. -/
def RBRKnowledgeSound [∀ i, Fintype (Chal i)] (π : IOR X Y W X' Y' W' Msg Coins Chal)
    (Rt : X → Y → K → Prop) (Rt' : X' → Y' → K → Prop) (err : ℕ → ℝ) : Prop :=
  ∃ (kstate : X → Y → List (Msg × Sigma Chal) → K → Prop)
    (ext : X → Y → List (Msg × Sigma Chal) → Msg → Sigma Chal → K → K),
    (∀ x y s, kstate x y [] s ↔ Rt x y s) ∧
    (∀ x y tr s, tr.length = π.rounds →
      (kstate x y tr s ↔ ∃ x' y', π.verifier x y tr = some (x', y') ∧ Rt' x' y' s)) ∧
    (∀ x y tr m, tr.length < π.rounds →
      prob (fun ρ : Chal tr.length =>
        ∃ s, ¬ kstate x y tr (ext x y tr m ⟨tr.length, ρ⟩ s) ∧
          kstate x y (tr ++ [(m, ⟨tr.length, ρ⟩)]) s) ≤ err tr.length)

end IOR

end Zook
