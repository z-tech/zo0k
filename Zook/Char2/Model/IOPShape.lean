import Zook.Char2.Model.Transcript
import Mathlib.Data.Fintype.Pi

/-! # Type-level shape of the bizook IOP: per-round challenges and prover coins

The verifier's challenge type at each round and the prover's randomness type,
for assembling the Rust backend's IOP. Includes the ζ round and terminal-vector
round omitted by the earlier skeleton. This still supplies types, not the
prover, verifier Query tree, or security theorem. -/
namespace Zook.Char2.Model
open IOPContract

/-- Verifier challenge type at each 1-based round (a total function; rounds
outside the transcript carry the trivial challenge). `D0` and `D1` are the
respective oracle domain sizes. Query tuples allow repeats, matching Rust's
independent calls to `tr.index`; sampling without replacement is not assumed.

round 1: `(t, μ)` · round 2: `η` · round 3: `λ` · stage-0 folds: `γ ∈ F` ·
tree-0 query indices · ζ weights · stage-1 folds · tree-1 query indices.
The backend samples full-field t/lambda/gamma, including zero. -/
def challenge (P : Params) (D0 D1 : Nat) (F : Type) : Nat → Type
  | 0 => PUnit
  | 1 => F × (Fin P.squarings → F)
  | 2 => Fin P.relations → F
  | 3 => F
  | (n + 4) =>
      if n < P.sc0Rounds then F
      else if n = P.sc0Rounds then (Fin P.t0 → Fin D0)
      else if n = P.sc0Rounds + 1 then (Fin P.t0 → F)
      else if n < P.sc0Rounds + 2 + P.sc1Rounds then F
      else if n = P.sc0Rounds + 2 + P.sc1Rounds then (Fin P.t1 → Fin D1)
      else PUnit

instance (P : Params) (D0 D1 : Nat) (F : Type) [Fintype F] (j : Nat) :
    Fintype (challenge P D0 D1 F j) := by
  unfold challenge
  split <;> repeat' first | split | infer_instance

instance (P : Params) (D0 D1 : Nat) [NeZero D0] [NeZero D1]
    (F : Type) [Nonempty F] (j : Nat) : Nonempty (challenge P D0 D1 F j) := by
  unfold challenge
  split <;> repeat' first | split | infer_instance

/-- Prover randomness: `k` field elements (the mask columns, pad coefficients
and blinders `ρ`). -/
abbrev Coins (k : Nat) (F : Type) : Type := Fin k → F

instance (k : Nat) (F : Type) [Fintype F] : Fintype (Coins k F) :=
  inferInstanceAs (Fintype (Fin k → F))

instance (k : Nat) (F : Type) [Nonempty F] : Nonempty (Coins k F) :=
  inferInstanceAs (Nonempty (Fin k → F))

end Zook.Char2.Model
