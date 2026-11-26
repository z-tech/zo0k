# greenfield_zook

The tree is split in three, and the split is enforced by imports.

| Directory | What it is | Imports |
|---|---|---|
| [`Review/`](Review/) | **What a human must read and approve.** Definitions only. Every claim made about this project is a statement in these terms, so Lean cannot catch an error here. | Mathlib only |
| [`Upstream/`](Upstream/) | **General results to contribute to ArkLib / VCVio.** Proved, protocol-independent, not specific to Zook. | Mathlib, `Review` |
| [`Zook/`](Zook/) | **Everything else.** The model of ePrint 2026/391 and the proofs about it. Checked by Lean; needs no line-by-line review once the final theorems are stated in `Review` terms. | anything |

## Review

- [`Review/IOPContract.lean`](Review/IOPContract.lean) — what any zero-knowledge IOP must satisfy:
  the interface, completeness, round-by-round knowledge soundness, honest-verifier zero-knowledge,
  query complexity. Transcribed from Chiesa–Yogev with the book's numbering.
- [`Review/Encoding.lean`](Review/Encoding.lean) — what an encoding of an application relation into
  the proof system's relation must provide.
- [`Review/R1CS.lean`](Review/R1CS.lean) — the proof system's relation.
- [`Review/EID.lean`](Review/EID.lean) — the "age > 18" statement and the obligations on its circuit.
- [`Review/Conformance.lean`](Review/Conformance.lean) — what it means for compiled code to
  implement the Lean reference.

## Upstream

- [`Upstream/Lift.lean`](Upstream/Lift.lean) — a protocol that fulfils the IOP contract for `R`
  fulfils it for any relation encoded into `R`.

## Zook

One implementation, in progress. Its goal is an `IOP` value together with a proof of
`IOPContract.IOP.Fulfils` for it. See [`Zook.lean`](Zook.lean) for the module table.

Build: `lake build`.
