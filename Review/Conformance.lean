import Init

/-!
# Conformance: an implementation against the Lean reference

What it means for compiled code to implement a reference argument. Definitions only.
-/

namespace Zook

/-- A non-interactive argument: what a Zook implementation exposes. -/
structure Argument (Stmt Wit Proof Coins : Type) where
  prove : Stmt → Wit → Coins → Option Proof
  verify : Stmt → Proof → Bool

/-- **What an implementation must fulfil.** `impl` works on bytes, `ref` is the Lean reference,
`decode` is the wire format (part of the specification).

* `verify_sound`: anything the implementation accepts, the reference accepts. Every soundness
  theorem about `ref` then transfers to `impl`. This is the security-critical direction.
* `verify_complete`: the implementation rejects nothing the reference accepts.
* `prove_agrees`: on the same coins the implementation produces the reference proof. Zero-knowledge
  is a statement about the *distribution* of reference proofs under uniform coins, so it transfers
  only together with the (non-Lean) requirement that the implementation's coins are uniform,
  fresh and secret. -/
structure Conforms {Stmt Wit Proof Coins Bytes : Type}
    (impl : Argument Stmt Wit Bytes Coins) (ref : Argument Stmt Wit Proof Coins)
    (decode : Bytes → Option Proof) : Prop where
  verify_sound : ∀ s b, impl.verify s b = true → ∃ p, decode b = some p ∧ ref.verify s p = true
  verify_complete : ∀ s b p, decode b = some p → ref.verify s p = true → impl.verify s b = true
  prove_agrees : ∀ s w c, (impl.prove s w c).bind decode = ref.prove s w c

end Zook
