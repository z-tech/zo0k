# Yukon leader optimization audit

Source: [Yukon Flock leaderboard](https://www.yukon.org/flock), checked 18 November
2026. Leader kshitij-hash, promoted source
[`5382d65cbabe2e17df916593eeaebcea2df1f7b3`](https://github.com/Layr-Labs/flock-challenge-multi/tree/5382d65cbabe2e17df916593eeaebcea2df1f7b3),
2,273,514.81 verified BLAKE3 compressions/s on a dedicated 16-vCPU x86 runner,
batch 262,144. This is not a comparable benchmark to one ZK Keccak permutation
on an M1. The exact source archive was downloaded and inspected; this audit
is not based solely on a submission's performance claims.

## Applied transfers

| Source component in leader | Zlock transfer | Validation |
|---|---|---|
| `field/gf2_128.rs`, architecture modules, `frobenius.rs` | Upgrade actual vendored kernels: squaring, fixed inversion chain, x86 GHASH/GFNI | Field oracle and conversion tests; x86 metadata cross-compilation, not execution |
| `field/f128_slice.rs` and architecture modules | Upgrade actual bank-collapse, scaled-add/folding and split-half kernels | Upstream and local differential tests; only kernels used by Zlock affect its speed |
| `lincheck.rs::build_eq_table` | One allocation, half-doubling table, one product and XOR per pair | Direct tensor formula including zero/one challenges |
| Boolean zerocheck/folding in `zerocheck/multilinear.rs` | First-round endpoint products and folds by bit selection | Compare with general field kernel, including invalid rows and non-Boolean fallback |
| Same equality factorization | Contract successive suffix tables by XOR instead of rebuilding them | Compare each contracted suffix with independent construction |
| Public-layout reuse and reduced materialization in `lincheck`, `pcs/elided_z.rs` | Compact row descriptors; borrow gates; eliminate duplicate full witness reconstruction; cache public circuit preparation | Relation/scatter differential tests, malformed shapes, fresh proof randomness |
| Independent-lane and chunk scheduling in `pcs/commit.rs`, NTT and Merkle | Optional Rayon feature in Bizook backend: parallel column encodings and SHA-256 leaf/parent chunks | Whole fixed-seed proofs match the old serial implementation exactly |

The parallel feature preserves the existing code, encoding domain, hashing,
challenge order, query counts and proof bytes. Small jobs remain serial to avoid
scheduling overhead. It is opt-in: `--features parallel`, with
`RAYON_NUM_THREADS` controlling the pool. The default remains single-threaded.

## Other leader mechanisms: applicability and remaining work

This is an explicit inventory, **not a claim that every optimization in the
leader has been ported**. Its winning implementation combines hundreds of
batch/layout/architecture-specific changes. Copying unused code does not confer
its performance.

| Family | Why it is not a direct substitution |
|---|---|
| GFNI bit matrices, ternary logic, baked BLAKE3 projection, cost-44 kernels, B7 constant-lane elision | Hard-coded BLAKE3 layouts and AVX-512 lane geometry; Zlock supports arbitrary circuits and the measured host is ARM. The new arithmetic kernels are retained for x86 builds. |
| Multi-round three-variable lookahead/cascade | Can preserve ZK if each mask is added before its own challenge; requires adapting the arithmetic to Zlock's `A*B+C` tables. Evaluate fused variants against the existing SIMD fold before choosing one. |
| Packed witness/ring switching, univariate skip and skip-C protocol | Changes committed representation and/or reduction. Requires corresponding masking and hidden-terminal argument, not just an implementation transplant. |
| NTT seed/top/deep pass fusion, direct output publication, streamed NTT-to-Merkle | Flock's interleaved unshifted domain and memory layout differ from Bizook's shifted hiding code. Any adapted encoder must retain the padding-rank property and exact codeword. |
| BLAKE3 AVX-512 contiguous leaf/parent hashing and Metal GPU path | Bizook commits with SHA-256, different leaf framing and affine-domain codewords. Swapping hashes would change protocol bytes and security assumptions. |
| Ligerito fold64, precommit pipelines, background dual computation | Different PCS schedule. Only independent arithmetic may cross message boundaries; roots and challenges must remain ordered. |
| Global unsafe uninitialized scratch pools, provenance-tagged buffers | New secret-bearing memory lifecycle. Prefer explicit safe workspaces; no witness/mask/RNG reuse. Public preparation can be cached safely. |
| Low-latency grind teams, PoW pipelines | Zlock uses no grinding. Adding it changes security accounting. |
| Larger warmup counts, thread affinity, non-temporal writes, cacheline realignment | Runner- and batch-dependent. Do not import benchmark-only behavior or claim an x86 result on ARM. |

## Equivalence and security

Two fixed-seed fixtures (small circuit and full Keccak) were generated using an
untouched pre-update source copy. Their complete SHA-256 proof digests are
asserted in the optimized implementation, under both serial and parallel builds.
This checks transcript and commitment equivalence beyond merely verifying new
proofs with the new verifier. Fresh-input correctness, tampering and field tests
remain active.

These implementation optimizations do not close the security obligations in
[THEORY.md](THEORY.md). In particular, they do not prove adaptive joint simulation
of Bizook commitments or Fiat–Shamir security, and they do not establish ML-DSA
integration.

## Measured selection and public preparation

`PreparedCircuit::new(&circuit, &outputs)` caches only the fixed public statement.
Its methods still allocate fresh witness/mask data and obtain fresh OS entropy
for every proof. Outputs are part of the cache key: a different output statement
requires a new prepared value. No commitment or proof randomness is reused.

The leader-style fused fold plus next-message adapter is retained only under
`cfg(test)` as a measured experiment. For 65,536 entries and 100 repetitions,
it took 42.49 ms versus 33.11 ms for separate SIMD folds and message scans on the
M1 Pro (including identical cloning costs). It is therefore **not enabled** in
the production prover. Its field-array and message outputs were checked against
the separate implementation, including degenerate challenges.

Final development measurements, same M1 Pro and Keccak relation, nine runs after
one warmup, run sequentially:

| Configuration | Prove | Verify | Public preparation |
|---|---:|---:|---:|
| Pre-update snapshot, one thread | 21.685 ms | 6.549 ms | included |
| Updated, one thread | 18.139 ms | 4.194 ms | included |
| Updated, six-worker backend, prepared statement | 9.444 ms | 2.050 ms | 2.614 ms once |

All have 244,448-byte proofs. The last row changes both thread count and public
preparation amortization; do not attribute the full difference to arithmetic
optimizations. These are shared-machine development measurements, not official
Yukon scores or full SHAKE/ML-DSA timings.
