import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.Pairwise

/-! Exact mathematical relation for the packed Boolean frontend. Source:
rust_kernel/src/r1cs.rs (Affine/Circuit validation and evaluation) and
packed_r1cs.rs (commit_validated/logical_witness).
This is NOT unrestricted-field-witness R1CS. Sparse coefficients and constants
may be arbitrary field elements; witness coordinates must be zero or one.
Finite indices enforce bounds, while canonical sparse serialization is separate.
-/
namespace Zook.Char2.Relation

structure Affine (F : Type) (n : Nat) where
  constant : F
  terms : List (Fin n × F)

structure Row (F : Type) (n : Nat) where
  left : Affine F n
  right : Affine F n
  output : Affine F n

structure Circuit (F : Type) (n m : Nat) where
  rows : Fin m → Row F n

variable {F : Type} [Field F] {n m : Nat}

def Affine.eval (a : Affine F n) (w : Fin n → F) : F :=
  a.terms.foldl (fun acc term => acc + term.2 * w term.1) a.constant

def Affine.canonical (a : Affine F n) : Prop :=
  a.terms.length < 2^32 ∧
  a.terms.Pairwise (fun a b => a.1.val < b.1.val) ∧
  ∀ term ∈ a.terms, term.2 ≠ 0

def Circuit.valid (cs : Circuit F n m) : Prop :=
  1 ≤ n ∧ n ≤ 2^20 ∧ 1 ≤ m ∧ m ≤ 65536 ∧
  ∀ i, (cs.rows i).left.canonical ∧ (cs.rows i).right.canonical ∧
    (cs.rows i).output.canonical

def BooleanWitness (w : Fin n → F) : Prop :=
  ∀ i, w i = 0 ∨ w i = 1

def Circuit.satisfies (cs : Circuit F n m) (w : Fin n → F) : Prop :=
  ∀ i, (cs.rows i).left.eval w * (cs.rows i).right.eval w =
    (cs.rows i).output.eval w

def Holds (cs : Circuit F n m) (w : Fin n → F) : Prop :=
  cs.valid ∧ BooleanWitness w ∧ cs.satisfies w

def ofBits (bits : Fin n → Bool) : Fin n → F := fun i => if bits i then 1 else 0

namespace Targets

/-- B01: API bit conversion meets the mathematical witness restriction. -/
def bits_boolean : Prop := ∀ bits : Fin n → Bool, BooleanWitness (ofBits (F := F) bits)

/-- B02: extraction must output Boolean coordinates, not arbitrary field values. -/
def boolean_iff_bits : Prop := ∀ w : Fin n → F,
  BooleanWitness w ↔ ∃ bits : Fin n → Bool, ofBits bits = w

/-- B03: independent evaluation characterization useful for circuit adapters. -/
def affine_eval_sum : Prop := ∀ (a : Affine F n) (w : Fin n → F),
  a.eval w = a.constant + (a.terms.map fun t => t.2 * w t.1).sum

end Targets
end Zook.Char2.Relation
