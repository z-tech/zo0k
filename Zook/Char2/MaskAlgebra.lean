import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-! Actual compressed cubic messages and normalized suffix masks in Zook.Char2.
Local algebra only: no simulator, extractor, Rust conformance, or full IOP.
Source: packed_r1cs.rs sumcheck_prove/sumcheck_verify (ZK01/ZK02).
The concrete GF128 implementation still needs a field/refinement instance. -/
namespace Zook.Char2
variable {F : Type} [Field F] [CharP F 2]
structure Cubic (F : Type) where
  c0 : F
  c1 : F
  c2 : F
  c3 : F
  deriving DecidableEq

def Cubic.eval (p : Cubic F) (x : F) : F :=
  p.c0 + p.c1 * x + p.c2 * x^2 + p.c3 * x^3

def Cubic.booleanSum (p : Cubic F) : F := p.eval 0 + p.eval 1

theorem Cubic.booleanSum_eq (p : Cubic F) :
    p.booleanSum = p.c1 + p.c2 + p.c3 := by
  simp only [booleanSum, eval, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), one_pow, mul_zero, mul_one, add_zero]
  have h := CharTwo.add_self_eq_zero p.c0
  linear_combination h

/-- Only p0,p2,p3 are transmitted; p1 comes from the running claim. -/
structure RoundMessage (F : Type) where
  c0 : F
  c2 : F
  c3 : F

def compress (p : Cubic F) : RoundMessage F := ⟨p.c0,p.c2,p.c3⟩
def decompress (running : F) (m : RoundMessage F) : Cubic F :=
  ⟨m.c0, running + m.c2 + m.c3, m.c2, m.c3⟩

theorem decompress_consistent (running : F) (m : RoundMessage F) :
    (decompress running m).booleanSum = running := by
  rw [Cubic.booleanSum_eq]
  simp only [decompress]
  have h2 := CharTwo.add_self_eq_zero m.c2
  have h3 := CharTwo.add_self_eq_zero m.c3
  linear_combination h2 + h3

theorem decompress_compress (p : Cubic F) (running : F)
    (h : p.booleanSum = running) : decompress running (compress p) = p := by
  rw [Cubic.booleanSum_eq] at h
  cases p with
  | mk a b c d =>
    simp only [decompress, compress, Cubic.mk.injEq, true_and, and_true]
    have hc := CharTwo.add_self_eq_zero c
    have hd := CharTwo.add_self_eq_zero d
    dsimp at h
    linear_combination -h + hc + hd

/-- Rust stores 3*k+1 masks: only the final s_j carries the tail constant. -/
def normalizedMask (tail linear quadratic cubic : F) (last : Bool) : Cubic F :=
  ⟨if last then tail else 0, linear, quadratic, cubic⟩

/-- s_j(T) + T*previous + nextSum; final nextSum is zero. -/
def maskRound (s : Cubic F) (previous nextSum : F) : Cubic F :=
  ⟨s.c0 + nextSum, s.c1 + previous, s.c2, s.c3⟩
def advance (s : Cubic F) (previous challenge : F) : F :=
  previous * challenge + s.eval challenge

theorem maskRound_booleanSum (s : Cubic F) (previous nextSum : F) :
    (maskRound s previous nextSum).booleanSum = s.booleanSum + previous := by
  simp only [Cubic.booleanSum_eq, maskRound]
  ring

omit [CharP F 2] in
theorem maskRound_eval (s : Cubic F) (previous nextSum challenge : F) :
    (maskRound s previous nextSum).eval challenge =
      advance s previous challenge + nextSum := by
  simp only [maskRound, Cubic.eval, advance]
  ring

/-- Exact algebraic recurrence; joint transcript uniformity remains unproved. -/
theorem maskRound_next (s next : Cubic F) (previous challenge futureSum : F) :
    (maskRound s previous next.booleanSum).eval challenge =
      (maskRound next (advance s previous challenge) futureSum).booleanSum := by
  rw [maskRound_eval, maskRound_booleanSum]
  exact add_comm _ _

omit [CharP F 2] in
theorem final_mask_opening (s : Cubic F) (previous challenge : F) :
    (maskRound s previous 0).eval challenge = advance s previous challenge := by
  rw [maskRound_eval, add_zero]

#print axioms decompress_compress
#print axioms maskRound_next
end Zook.Char2
