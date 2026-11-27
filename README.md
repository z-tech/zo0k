# Zook — a formally verified zero-knowledge IOP, with a Flock-competitive implementation

This repository contains three things and nothing else:

1. **The Lean formalization of Zook** (`Zook.Char2`) — a machine-checked proof of the construction.
2. **The Rust implementation of Zook** (`rust/zook`) — the prover/verifier benchmarked against Flock.
3. **The Flock benchmark** (`evidence/FLOCK_COMPARE`) — how the implementation is measured against the
   Flock challenge workload.

The goal is to eventually verify the Rust binary against the Lean formalization.

## The verified claim

**Theorem** `Zook.Char2.Capstone.H04All.corollary_profileAll`
([`Zook/Char2/Capstone/Work/H04All.lean`](Zook/Char2/Capstone/Work/H04All.lean)):

> Premise-free, over GF(2^128), for all sizes `2^16 … 2^24`, the named model `zookModel128`
> satisfies the contract capstone **+** round-by-round knowledge soundness (named straight-line
> extractor `E_B`, native state function) **+** HVZK with error 0 (named simulator `zookSim`).

Reproduce:

```
lake build
lake env lean scripts/CheckAxioms.lean
```

Expected: the build completes, and the axiom report is exactly
`[propext, Classical.choice, Quot.sound]` — no `sorry`, no `native_decide`, no custom axiom.

## Layout

- [`Zook/Char2/`](Zook/Char2/): the Lean formalization (`Capstone/` contains the construction and its proofs). [`Review/`](Review/) and [`Upstreaming/`](Upstreaming/) are its shared dependencies
  (the IOP contract, R1CS relation, transfer lemmas).
- [`rust/zook/`](rust/zook/): the Rust implementation benchmarked against Flock.
- [`evidence/FLOCK_COMPARE/`](evidence/FLOCK_COMPARE/): the benchmark — `DESIGN_Q/e2e/NOTES.md` has the
  end-to-end result, `BAR.md` the measurement bar, `challenge_page/` the Flock reference.

## Reusable proof components

The component diagram maps to the existing formalization as follows:

| Component | Lean implementation |
|---|---|
| Interactive oracle proof and security interfaces | `Review/IOPContract.lean`, `Review/ProofTargets.lean` |
| Relations and constraint systems | `Review/R1CS.lean`, `Capstone/GenericTargets.lean` |
| Linear codes, low-degree bounds and padded sampling | `Upstreaming/NovelBasis*.lean`, `InterleavedDistance.lean`, `CodeSampling.lean` |
| Sumcheck round agreement, folding and mask algebra | `Upstreaming/SumcheckAgreement.lean` (z-lean adapter), `Folding.lean`, `SuffixMask.lean` |
| Uniform masking and privacy laws | `Upstreaming/UniformMask.lean` |
| Binary-field instantiation and concrete security profiles | `Capstone/Field.lean`, `TargetsProfiles.lean`, `Work/V04All.lean` |

The `Upstreaming` modules import no Zook protocol. The capstone modules instantiate
these results at the concrete schedule, prover, verifier and simulator. Compatibility
exports retain the original fold and mask names. Vector/polynomial commitments,
Fiat–Shamir, PCD and DPC are not supplied by this ideal-IOP formalization.

The front sumcheck round bound (`R06.alpha_holds`, at `3 / |F|`) uses z-lean's
`agreement_set_card_le` through the representation adapter in `SumcheckAgreement`.
This reuses the agreement lemma underlying z-lean's per-round soundness proof;
it does not yet reuse its full protocol or provide a protocol-equivalence theorem.
The adapter preserves evaluation and bounds the degree of the difference polynomial.
Zook's prefix conditioning, knowledge extractor and simulator remain local.
`lake env lean scripts/CheckSumcheckReuse.lean` checks that both the live round
bound and the final capstone depend transitively on z-lean's agreement theorem.

## Out of scope of the verified theorem

- Compiled cryptographic security (Fiat-Shamir / Merkle / BCS): the result is at the ideal-IOP level.
- Rust ↔ Lean correspondence: the implementation is not yet tied to the Lean model by a refinement proof.
- The packed Boolean front-end used for the benchmark is an engineering layer beyond the proved IOP.
- The checked theorem is the characteristic-two, unique-decoding instantiation.
