# Zook — a formally verified characteristic-two instantiation

A Lean 4 formalization of the Zook zero-knowledge IOP, targeting the shared
[IOP contract](Review/IOPContract.lean). This repository proves the **characteristic-two
instantiation** (`Zook.Char2`); it is not a new construction — Zook supports characteristic 2,
so `Zook.Char2` is the concrete, proved specialization of the paper's construction.

## The claim

**Theorem** (`Zook.Char2.Capstone.H04All.corollary_profileAll`, in
[`Zook/Char2/Capstone/Work/H04All.lean`](Zook/Char2/Capstone/Work/H04All.lean)):

> Premise-free, over GF(2^128), for all sizes `2^16 … 2^24`, the named model `zookModel128`
> satisfies the contract capstone **+** round-by-round knowledge soundness (named straight-line
> extractor `E_B`, native state function) **+** HVZK with error 0 (named simulator `zookSim`).

`corollary_profileAll_both` covers both G-4 ledger modes.

## Reproduce the verification

```
lake build
lake env lean -c 'import Zook.Char2.Capstone.Work.H04All
#print axioms Zook.Char2.Capstone.H04All.corollary_profileAll'
```

Expected: build completes (4107 jobs); the axiom report is exactly
`[propext, Classical.choice, Quot.sound]` — no `sorry`, no `native_decide`, no custom axiom.

## Layout

- [`Zook/Char2/`](Zook/Char2/): the proved characteristic-two instantiation (the main development);
  the capstone is under `Zook/Char2/Capstone/`, the backend model under `Zook/Char2/Model/`.
- [`Zook/`](Zook/) (top level): the generic Zook paper scaffold — unproved target propositions, kept
  for reference; it has no `Fulfils`/capstone proof.
- [`Review/IOPContract.lean`](Review/IOPContract.lean): the shared completeness, knowledge-soundness,
  HVZK and query-bound definitions.
- [`Upstreaming/`](Upstreaming/): proved transfer along relation encodings.
- `rust/`: implementations and benchmarks (crate `zook3`; the `bz3_*` C-ABI symbols and BLAKE3 wire
  tags are kept fixed only where protocol/proof-byte compatibility requires it).

## Out of scope of the theorem above

- **Compiled cryptographic security** (Fiat-Shamir / Merkle / BCS): the result is at the ideal-IOP level.
- **Implementation correspondence**: the Rust prover is not tied to the Lean model by a refinement proof.
- **The packed Boolean front-end** used for the Flock benchmark is beyond the Zook paper and is currently
  **unverified engineering** (see `evidence/FLOCK_COMPARE/DESIGN_Q/PACKED_VERIFICATION_PLAN.md`).
- The checked theorem is the **characteristic-two, unique-decoding instantiation**; the paper also covers
  list decoding over any ring/module.

See [STATUS.txt](STATUS.txt) for the full obligation map and historical record, and
[README.txt](README.txt) for build details.
