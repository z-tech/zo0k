import IOPKnowledge.Contract

/-!
# The IOP contract

The protocol-neutral ideal-IOP interface and its security predicates (perfect completeness,
round-by-round knowledge soundness, honest-verifier zero knowledge, query complexity) now live in
the reusable z-lean library `IOPKnowledge.Contract` (namespace `IOPContract`). This module
re-exports them so the Zook development keeps importing `Review.IOPContract` unchanged.

The definitions follow Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*
(snargsbook.org); see `IOPKnowledge.Contract` for the specification text.
-/
