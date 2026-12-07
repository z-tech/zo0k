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

## x86 benchmark results

Workload: the Flock challenge statement, 2^18 (262,144) BLAKE3 compressions. Machine: our AWS c7i.4xlarge
(Sapphire Rapids, 16 vCPUs), 16 threads, matched harness, 2 warm-ups + 3 measured trials per arm, every proof verified.
Flock is the x86 leaderboard leader as of 2026-12-06, pinned at commit `e019293e`.

**Same session, December 6** (all three measured arms side by side; the only session in which they all ran together):

| Prover | Field | Zero knowledge | Prover median | Largest proof | Verifier | Security |
|---|---|---|---|---|---|---|
| Flock `e019293e` (leaderboard pin) | GF(2^128) | **not supported** | 134.79 ms | 437,903 B | not timed | Flock's 100-bit profile |
| Zook `zx9`, ZK | GF(2^128) | yes | 154.29 ms | 470,436 B | 4.6 ms | 100.79 bits (sizing model) |
| Zook `zx9`, no ZK | GF(2^128) | no | 152.76 ms | 439,504 B | 3.9 ms | modeled; no proof for the revealed variant |
| Zook, ZK | Goldilocks (2^64 − 2^32 + 1) | yes | **not measured** | — | — | — |
| Zook, no ZK | Goldilocks | no | **not measured** | — | — | — |
| Flock | Goldilocks | — | **not supported** | — | — | — |

**Best no-ZK build, December 7** (a separate session with the host in its faster state; compare only within this table):

| Prover | Field | Zero knowledge | Prover median | Largest proof | Security |
|---|---|---|---|---|---|
| Flock `e019293e` (leaderboard pin) | GF(2^128) | not supported | 110.72 ms | — | Flock's 100-bit profile |
| Zook `zx11-back`, no ZK | GF(2^128) | no | 124.01 / 124.67 ms (two runs) | < 480,000 B | 101.55 bits (modeled, conditional) |

What Flock does not support:

- **Zero knowledge.** Flock's proofs are not zero knowledge. Every Zook "ZK" row is a zero-knowledge proof. There is no
  Flock ZK baseline. The "no ZK" Zook rows are the like-for-like comparison.
- **Fields other than GF(2^128).** Flock is binary-field only, so a Goldilocks comparison against Flock is impossible.
  `rust/zook` is also char-2 only today. The Zook construction covers every field (ePrint 2026/391), but there is no
  Goldilocks implementation and so no Goldilocks measurement.

Notes: The Zook verifier times come from a separate 3-trial stage run of the same build. Absolute times on this host vary between sessions by up to about 20%. The host has a faster and a slower state.
For reference, `e019293e` timed 104.87 ms on the official leaderboard runner. Ratios are meaningful only within one
session. Security figures for Zook come from the sizing model and are not proved end to end. Sources:
[CURRENT_STATE.md](evidence/FLOCK_COMPARE/CURRENT_STATE.md) (sections "Direct zx9 ZK-off comparison" and "Round 8"),
[ROUND7_STATUS.md](evidence/FLOCK_COMPARE/X86_FULL/ROUND7_STATUS.md), [PARITY.md](evidence/FLOCK_COMPARE/X86_FULL/PARITY.md).

## Reusable proof components

The component diagram maps to the existing formalization as follows:

| Component | Lean implementation |
|---|---|
| Interactive oracle proof and security interfaces | `Review/IOPContract.lean`, `Review/ProofTargets.lean` |
| Relations and constraint systems | `Review/R1CS.lean`, `Capstone/GenericTargets.lean` |
| Linear codes, low-degree bounds and padded sampling | `Upstreaming/NovelBasis*.lean`, `InterleavedDistance.lean`, `CodeSampling.lean` |
| Sumcheck round agreement, folding and mask algebra | `Upstreaming/SumcheckAgreement.lean` (z-lean adapter), `Folding.lean`, `SuffixMask.lean` |
| Authenticated row queries and fixed-transcript completeness | [CommittedVerifier.lean](Zook/Char2/CommittedVerifier.lean), using z-lean’s separated-forest VC contract |
| Uniform masking and privacy laws | `Upstreaming/UniformMask.lean` |
| Binary-field instantiation and concrete security profiles | `Capstone/Field.lean`, `TargetsProfiles.lean`, `Work/V04All.lean` |

The `Upstreaming` modules import no Zook protocol. The capstone modules instantiate
these results at the concrete schedule, prover, verifier and simulator. Compatibility
exports retain the original fold and mask names.

`CommittedVerifier.verifyForest` checks the opened rows of each level and the W2, Ga
and G2 forests before running the existing IOP verifier. `accepts_honest` transfers
Zook’s completeness proof for a fixed challenge transcript given VC completeness and
agreement between the encoding and the honest transcript on the requested cells.
`binding_break_of_verify` turns a conflicting accepted opening under the same root
into the VC contract’s binding-break event. End-to-end security for transcript-derived
challenges and correspondence with Rust require further proofs.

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
