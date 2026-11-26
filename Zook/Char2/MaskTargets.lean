import Zook.Char2.MaskAlgebra
import Mathlib.Algebra.BigOperators.Fin

/-! Fully specified targets, not assertions that their proofs exist.
`def ... : Prop` records a proof task; no target below is an axiom or theorem.
Rust: packed_r1cs.rs:193-225, r1cs.rs:164-175.
-/
namespace Zook.Char2.Mask
open scoped BigOperators
variable {F : Type} [Field F] {k : Nat}

structure Data (F : Type) (k : Nat) where
  tail : F
  linear : Fin k → F
  quadratic : Fin k → F
  cubic : Fin k → F

def polynomial (m : Data F k) (j : Fin k) : Cubic F :=
  normalizedMask m.tail (m.linear j) (m.quadratic j) (m.cubic j)
    (decide (j.val + 1 = k))

def nextSum (m : Data F k) (j : Fin k) : F :=
  if h : j.val + 1 < k then
    m.linear ⟨j.val + 1, h⟩ + m.quadratic ⟨j.val + 1, h⟩ + m.cubic ⟨j.val + 1, h⟩
  else 0

def runningMask (m : Data F k) (gamma : Fin k → F) : Nat → F
  | 0 => 0
  | j + 1 => if h : j < k then
      advance (polynomial m ⟨j, h⟩) (runningMask m gamma j) (gamma ⟨j, h⟩)
    else runningMask m gamma j

def roundPolynomial (m : Data F k) (gamma : Fin k → F) (j : Fin k) : Cubic F :=
  maskRound (polynomial m j) (runningMask m gamma j.val) (nextSum m j)

/-- The coefficient formula used by Rust's terminal `mask_form`. -/
def suffixEvaluation (m : Data F k) (gamma : Fin k → F) : F :=
  m.tail + ∑ j : Fin k,
    (∏ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), gamma i) *
      (m.linear j * gamma j + m.quadratic j * (gamma j)^2 + m.cubic j * (gamma j)^3)

structure Observation (F : Type) (k : Nat) where
  initial : F
  rounds : Fin k → RoundMessage F

def observe (m : Data F k) : Observation F k where
  initial := if h : 0 < k then
      m.linear ⟨0,h⟩ + m.quadratic ⟨0,h⟩ + m.cubic ⟨0,h⟩ else 0
  rounds j :=
    ⟨if j.val + 1 = k then m.tail else nextSum m j, m.quadratic j, m.cubic j⟩

def atRound (o : Observation F k) (j : Nat) : RoundMessage F :=
  if h : j < k then o.rounds ⟨j,h⟩ else ⟨0,0,0⟩

/-- Explicit inverse: each previous p0 supplies the next polynomial's Boolean sum. -/
def recover (o : Observation F k) : Data F k where
  tail := (atRound o (k-1)).c0
  linear j := (if j.val = 0 then o.initial else (atRound o (j.val-1)).c0) +
    (o.rounds j).c2 + (o.rounds j).c3
  quadratic j := (o.rounds j).c2
  cubic j := (o.rounds j).c3

def translate (delta o : Observation F k) : Observation F k where
  initial := delta.initial + o.initial
  rounds j := ⟨(delta.rounds j).c0 + (o.rounds j).c0,
    (delta.rounds j).c2 + (o.rounds j).c2,
    (delta.rounds j).c3 + (o.rounds j).c3⟩

namespace Targets

/-- M01: link the stored masks and the actual compressed transmitted contribution. -/
def compressed_round [CharP F 2] : Prop := ∀ (m : Data F k) (gamma : Fin k → F) (j : Fin k),
  compress (roundPolynomial m gamma j) = (observe m).rounds j

/-- M02: global induction; do not confuse the existing final local identity with this. -/
def terminal_suffix [CharP F 2] : Prop := 0 < k → ∀ (m : Data F k) (gamma : Fin k → F),
  runningMask m gamma k = suffixEvaluation m gamma

/-- M03 and M04 are explicit inverse laws. Both require k>0, as in Rust. -/
def recover_observe [CharP F 2] : Prop := 0 < k → ∀ m : Data F k, recover (observe m) = m
def observe_recover [CharP F 2] : Prop := 0 < k → ∀ o : Observation F k, observe (recover o) = o

/-- M05: full rank on all 3k+1 public mask coordinates, derived from M03/M04. -/
def observation_bijective [CharP F 2] : Prop := 0 < k → Function.Bijective (observe (F := F) (k := k))

/-- M06: translation by a fixed public contribution preserves the bijection.
This alone is not adaptive transcript simulation, nor joint-protocol ZK. -/
def translated_bijective [CharP F 2] : Prop := 0 < k → ∀ delta : Observation F k,
  Function.Bijective (fun m : Data F k => translate delta (observe m))

end Targets
end Zook.Char2.Mask
