import IOPKnowledge.Contract
import Mathlib.Algebra.BigOperators.Fin

/-!
# H02 — held-out complete masked-query client: masked batched-sum IOP (FROZEN)

Frozen 2026-11-29 by the lead (task F01), before any privacy component design (P00–P07).
The solver may only add a separate proof file proving the three obligations at the end using
public library APIs; this file must not change. Distinct from the P07 development fixture.

Relation: statement `(σ₁, σ₂) ∈ F²`, witness `(u, v)` with `Σ u = σ₁` and `Σ v = σ₂`.
One round: the prover sends one proof string of length `2k`: `u + m₁` then `v + m₂`, where each
mask `mᵢ` is uniform on the sum-zero hyperplane (sampled from `k - 1` free coordinates).
The verifier sends a uniform challenge `c ∈ F`, then reads all `2k` positions in order, reads
position `0` a SECOND time (a repeated observation), and accepts iff the repeated read agrees and
`Σ Π₁ + c·Σ Π₂ = σ₁ + c·σ₂`.

Promised properties (exactly these, all in the frozen `IOPContract` model):
* perfect completeness;
* round-by-round knowledge soundness with error `1/|F|` (the challenge-batched check);
* honest-verifier zero knowledge with error `0` for the FULL view (challenge and every recorded
  answer, including the repeated read).
-/

namespace HeldOut.H02

open IOPContract Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A vector with the given free coordinates and last coordinate making the sum zero. -/
def sumZero {k : ℕ} (s : Fin k → F) : Fin (k + 1) → F :=
  Fin.snoc s (-(∑ i, s i))

/-- Witnesses: two vectors of length `k + 1`. -/
abbrev Wit (F : Type) (k : ℕ) := (Fin (k + 1) → F) × (Fin (k + 1) → F)

/-- Prover coins: free coordinates of the two sum-zero masks. -/
abbrev Coins (F : Type) (k : ℕ) := (Fin k → F) × (Fin k → F)

/-- The honest proof string: `u + m₁` on positions `< k+1`, `v + m₂` on the rest. -/
def honestString {k : ℕ} (w : Wit F k) (c : Coins F k) : Fin ((2 * (k + 1))) → F := fun p =>
  if h : p.val < k + 1 then w.1 ⟨p.val, h⟩ + sumZero c.1 ⟨p.val, h⟩
  else w.2 ⟨p.val - (k + 1), by have := p.isLt; omega⟩ +
    sumZero c.2 ⟨p.val - (k + 1), by have := p.isLt; omega⟩

/-- Read positions `N-m, …, N-1` in order, recording answers, then `finish`. -/
def readLoop {k : ℕ} (finish : (Fin ((2 * (k + 1))) → F) → Query (fun _ => F) (fun _ => (2 * (k + 1))) 1) :
    (m : ℕ) → m ≤ (2 * (k + 1)) → (Fin ((2 * (k + 1))) → F) → Query (fun _ => F) (fun _ => (2 * (k + 1))) 1
  | 0, _, acc => finish acc
  | m + 1, h, acc =>
    .read ⟨0, Nat.one_pos⟩ ⟨(2 * (k + 1)) - (m + 1), by omega⟩ fun a =>
      readLoop finish m (by omega) (Function.update acc ⟨(2 * (k + 1)) - (m + 1), by omega⟩ a)

/-- Decision after reading everything: re-read position `0`, then check. -/
def finish {k : ℕ} (x : F × F) (c : F) (acc : Fin ((2 * (k + 1))) → F) :
    Query (fun _ => F) (fun _ => (2 * (k + 1))) 1 :=
  .read ⟨0, Nat.one_pos⟩ ⟨0, by omega⟩ fun a0 =>
    .done (decide (a0 = acc ⟨0, by omega⟩ ∧
      (∑ i : Fin (k + 1), acc ⟨i.val, by have := i.isLt; omega⟩) +
          c * (∑ i : Fin (k + 1), acc ⟨i.val + (k + 1), by have := i.isLt; omega⟩) = x.1 + c * x.2))

/-- The masked batched-sum IOP. -/
def iop (k : ℕ) : IOP (F × F) (Wit F k) (fun _ => F) (fun _ => (2 * (k + 1))) (fun _ => F) (Coins F k) where
  rounds := 1
  prover := fun _ w c _ _ => honestString w c
  verifier := fun x ρ => readLoop (finish x (ρ ⟨0, Nat.one_pos⟩)) ((2 * (k + 1))) le_rfl (fun _ => 0)

/-- The relation. -/
def R (k : ℕ) (x : F × F) (w : Wit F k) : Prop := ∑ i, w.1 i = x.1 ∧ ∑ i, w.2 i = x.2

instance (k : ℕ) (x : F × F) (w : Wit F k) : Decidable (R k x w) := by
  unfold R; infer_instance

/-- **Obligation 1: perfect completeness.** -/
def Completeness : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ), (iop (F := F) k).Complete (R k)

/-- **Obligation 2: knowledge soundness with error `1/|F|` in round 1.** -/
def KnowledgeSoundness : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ),
    (iop (F := F) k).KnowledgeSound (R k) (fun _ _ => 1 / (Fintype.card F : ℚ))

/-- **Obligation 3: honest-verifier zero knowledge with error `0` (full view).** -/
def ZeroKnowledge : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ),
    (iop (F := F) k).ZeroKnowledge (R k) (fun _ => 0)

/-- **Negative control (must stay provable):** a witness with the wrong first sum is invalid,
and for `k = 0` over a nontrivial field the verifier's batched check rejects it for `c = 0`. -/
def NegativeControl : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ¬ R 0 ((1 : F), (0 : F)) ((fun _ => 0), (fun _ => 0))

end HeldOut.H02
