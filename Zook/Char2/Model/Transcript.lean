import Zook.Char2.Model.Scheme
import Review.IOPContract

/-! # Structural shape of the bizook IOP transcript

The bizook protocol's prover↔verifier interaction, mapped onto the public-coin
IOP round model of `Review.IOPContract`. In the IOP abstraction the two committed
Reed–Solomon matrices are *oracles* (proof strings the verifier queries at the
end); the Merkle roots and opening paths are the BCS/commitment compilation and
live below this abstraction, so they are not separate rounds here.

Rounds (each = prover sends a proof string, then verifier sends a challenge):
1. commit tree-0 matrix (oracle)      — verifier sends `t` and the `μ` squaring weights
2. batched responses `z_sq, z_k`      — verifier sends the `η` relation weights
3. mask response `c_r`                — verifier sends `λ`
4 … 3+sc0.  stage-0 folding sumcheck   — verifier sends fold challenges `γ`
4+sc0.      commit tree-1 matrix (oracle) — verifier sends tree-0 query indices
5+sc0. empty barrier                 — verifier sends query weights `ζ`
6+sc0 … stage-1 folding sumcheck     — verifier sends fold challenges `γ'`
6+sc0+sc1. terminal vector          — verifier sends tree-1 query indices
followed by the verifier's query phase (read tree-0/tree-1 oracle rows).
The empty barrier separates q0 from ζ; in the Rust compilation the intervening
message consists of authentication data for already committed oracle values.
Those values are read through Query in the ideal IOP, not fresh free inputs.
This is the corrected schedule, not yet an implementation of that Query tree. -/
namespace Zook.Char2.Model
open IOPContract

/-- Structural parameters of a bizook transcript instance, derived from the
circuit and the security level: the sizes the round/challenge shape depends on. -/
structure Params where
  /-- number of squaring triples (one `μ` challenge each) -/
  squarings : Nat
  /-- number of batched relations (one `η` challenge each) -/
  relations : Nat
  /-- stage-0 folding-sumcheck rounds -/
  sc0Rounds : Nat
  /-- stage-1 folding-sumcheck rounds -/
  sc1Rounds : Nat
  /-- tree-0 query count -/
  t0 : Nat
  /-- tree-1 query count -/
  t1 : Nat

namespace Params
variable (P : Params)

/-- Total prover→verifier rounds of the IOP:
`commit + responses + mask + sc0 + commit1 + ζ barrier + sc1 + terminal`. -/
def rounds : Nat := 3 + P.sc0Rounds + 2 + P.sc1Rounds + 1

/-- The round index (1-based) at which the stage-0 sumcheck's folds begin. -/
def sc0Start : Nat := 4

/-- The round index (1-based) of the tree-1 commitment. -/
def commit1Round : Nat := 4 + P.sc0Rounds

/-- Empty prover barrier separating tree-0 query indices from fresh ζ. -/
def queryWeightsRound : Nat := 5 + P.sc0Rounds

/-- The round index (1-based) at which the stage-1 sumcheck's folds begin. -/
def sc1Start : Nat := 6 + P.sc0Rounds

/-- The terminal vector is fixed before tree-1 query indices are sampled. -/
def terminalRound : Nat := 6 + P.sc0Rounds + P.sc1Rounds

end Params
end Zook.Char2.Model
