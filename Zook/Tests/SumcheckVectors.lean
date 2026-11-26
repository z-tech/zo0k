import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Basic
import Zook.Sumcheck

/-!
# Executable check of Construction 6.3 on a small field

Runs the honest-prover semantics against the verifier's checks over `𝔽₉₇` with `k = 2`, one input
mask, `ℓ_zk = 3`. `#guard` fails the build if the stated outcome changes.

This is evidence for the two deviations recorded in `Zook/Sumcheck.lean`, not a proof.
-/

namespace Zook.Tests

open Zook Zook.Sumcheck

instance : Fact (Nat.Prime 97) := ⟨by norm_num⟩

abbrev K : Type := ZMod 97

def nat (n : ℕ) : K := n

/-- Main message, `2^2 · 2` entries. -/
def wf : Cube 2 × Fin 2 → K := fun bl =>
  3 + 5 * bit K (bl.1 0) + 7 * bit K (bl.1 1) + 11 * nat bl.2 + 2 * bit K (bl.1 0) * nat bl.2

/-- Main constraint vector `sl(st)`. -/
def xv : Cube 2 × Fin 2 → K := fun bl =>
  1 + 2 * bit K (bl.1 1) + 3 * nat bl.2 + 4 * bit K (bl.1 0) * bit K (bl.1 1)

/-- Witness with one input mask `ξ`. -/
def wit (ξ : Fin 3 → K) : Wit K (Cube 2 × Fin 2) (Cube 2 × Fin 1) (Fin 3) (Fin 1) (Fin 1) where
  f := wf
  r := fun _ => 0
  ξ := fun _ => ξ
  ρ := fun _ _ => 0

/-- Instance whose target `μ` is computed honestly, so `(x, y, w)` satisfies the joint constraint. -/
def inst (ξ : Fin 3 → K) : Inst K (Cube 2 × Fin 2) (Fin 3) (Fin 1) (Fin 0) where
  μ := dot wf xv + dot ξ ![2, 4, 6]
  v := xv
  u := fun _ => ![2, 4, 6]
  μc := fun _ τ => τ.elim0
  V := fun _ τ => τ.elim0

def chal : Chals K 2 := ⟨11, ![13, 17]⟩

/-- Do the honest round functions pass all verifier checks, and does the output instance satisfy
its joint constraint with the honest output witness? -/
def passes (W : MaskWeights K 2) (ξ : Fin 3 → K) (coins : Coins K (Fin 1) 2 3) : Bool :=
  let g := honestRound W (inst ξ) (wit ξ) coins chal
  let μ0 := chal.ε * (inst ξ).μ + honestμt coins
  decide (Checks μ0 g chal.γ) &&
    decide ((outInst W (inst ξ) chal (claim μ0 g chal.γ 2)).Joint (outWit (wit ξ) coins chal))

def coins : Coins K (Fin 1) 2 3 := ⟨![![1, 2, 3], ![4, 5, 6]], fun _ _ => 0⟩

def noMasks : Coins K (Fin 1) 2 3 := ⟨fun _ _ => 0, fun _ _ => 0⟩

-- Corrected mask weights: complete.
#guard passes (MaskWeights.fixed K 2) ![3, 5, 7] coins

-- Literal reading of the paper: NOT complete once an input mask contributes to the constraint...
#guard !passes (MaskWeights.paper K 2) ![3, 5, 7] coins

-- ...and fine when the input mask is zero, which isolates the discrepancy to that term.
#guard passes (MaskWeights.paper K 2) ![0, 0, 0] coins

-- With all sumcheck masks zero the first round polynomial still has a non-zero second difference:
-- it has degree 2, so it needs 3 coefficients (the paper's bound `< max{2, ℓ_zk}` allows 2).
#guard
  (let g := honestRound (MaskWeights.fixed K 2) (inst ![3, 5, 7]) (wit ![3, 5, 7]) noMasks chal 0
   g 0 - 2 * g 1 + g 2 ≠ 0)

end Zook.Tests
