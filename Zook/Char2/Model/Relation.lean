import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-! # The efficient relation proved by bizook (`rust/bizook`)

Source: `rust/bizook/DESIGN.md` ("What it proves"). A prover commits to a vector
`w ∈ K^n` (K = GF(2^128)); for a public form `a ∈ K^n` and target `b` it proves

* `⟨a, w⟩ = b`,
* `w[left] · w[right] = w[output]` for every public triple, and
* `w[m] ∈ GF(2^16)` for every public member index `m`.

This is an **internal** relation. The capstone target stays
`Zook.Char2.Relation.Holds` (the Boolean-R1CS frontend); it is reached from this one
via a separately proved protocol reduction. A single randomly batched linear
form does not provide a deterministic `Encoding` of arbitrary R1CS constraints;
`Upstreaming.Lift` alone cannot establish that reduction. No backend security
theorem in this directory is automatically the Boolean-R1CS capstone.

Membership `w[m] ∈ GF(2^16)` is expressed as the Frobenius fixed-point equation
`w[m] ^ (2^16) = w[m]`: in a field of characteristic two, `x ↦ x^(2^16)` fixes
exactly the copy of GF(2^16), which is a subfield of GF(2^128) since `16 ∣ 128`.
-/
namespace Zook.Char2.Model
open scoped BigOperators

/-- A public bizook statement over `Fin n → F`: the linear form and target, the
list of product triples, and the list of GF(2^16)-membership indices. The triples
and members are fixed at commitment time (DESIGN.md). -/
structure Statement (F : Type) (n : Nat) where
  /-- the public form `a` of the linear claim `⟨a, w⟩ = b` -/
  form : Fin n → F
  /-- the public target `b` -/
  target : F
  /-- public product triples `(left, right, output)` -/
  triples : List (Fin n × Fin n × Fin n)
  /-- public indices constrained to lie in GF(2^16) -/
  members : List (Fin n)

variable {F : Type} [Field F] {n : Nat}

/-- `x ∈ GF(2^16)`, as the Frobenius fixed-point equation (characteristic two). -/
def inGF16 (x : F) : Prop := x ^ (2 ^ 16) = x

/-- The efficient relation proved by the bizook construction. -/
def Rel (s : Statement F n) (w : Fin n → F) : Prop :=
  (∑ i, s.form i * w i) = s.target
    ∧ (∀ t ∈ s.triples, w t.1 * w t.2.1 = w t.2.2)
    ∧ (∀ m ∈ s.members, inGF16 (w m))

end Zook.Char2.Model
