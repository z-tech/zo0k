# zook-x86: the prover behind the Flock challenge row

This is the source of the "Zook" row (131.73 ms, zero knowledge on) in the Flock challenge table of the
[top-level README](../../README.md): a zero-knowledge prover and verifier for 2^18 BLAKE3 compressions over
GF(2^128), for x86-64 with AVX-512.

**Research prototype. Unproved, no security review.** The Lean development in this repository does not cover
this code.

The files under `src/` are the ones that were benchmarked. They are not a Cargo crate: they
build as an example inside a patched copy of the Flock challenge tree, whose `flock-core` they use for field
arithmetic, the NTT and the zero-check.

## Contents

| Path | What it is |
|---|---|
| `src/qe2e_x86.rs` | Entry point: prover, verifier, proof format, test and timing modes. It includes the other files. |
| `src/zc.rs` | The x86 layer: the level-0 commitment (fused encode, leaf and Merkle pass), the adapter to `ark-mc` (`zc::mc`) and the zero-check wrappers. |
| `src/zfront.rs`, `src/qe2e_fe_x86.rs` | The front end: prover and the verifier's recomputation, as one stacked zero-check instance. |
| `src/q4_triple.rs`, `src/direct_t.rs`, `src/partial_ab.rs` | Witness generation for the BLAKE3 circuit, its bit-to-field transform, and row pruning in the first zero-check round. |
| `src/ag_code.rs`, `src/ag_code_consts.rs`, `src/ag_kernel.rs`, `src/ag_cert/` | The algebraic-geometry code of ePrint 2026/2494 and its first-round kernel (AVX-512 VBMI, GFNI). |
| `src/pk/` | The opening (prover and verifier). `qverify_merkle.rs` holds the tree layout and multiproof checking; the hashing is `ark-mc`'s. |
| `src/run.sh` | Build, test and timing commands, with the environment the benchmark used. |
| `src/flock_verify_time.rs` | Times Flock's verifier on a proof file (used for the Flock row's verifier time). |
| `flock-tree.patch` | The changes to the Flock tree this build needs. |
| `zook-bench.sh` | Runs the prover under Flock's benchmark harness. |

## Build

The sources refer to each other by absolute path (`/work/zx9-nzmatched/src/...`), so they have to sit there.
They are published as measured, with one mechanical edit: the `ark-mc` build was measured in a directory named
`/work/zx9-mc`, and that prefix is written `/work/zx9-nzmatched` here so the layout stays the same.

```sh
mkdir -p /work/zx9-nzmatched && cd /work/zx9-nzmatched
git clone https://github.com/Layr-Labs/flock-challenge-multi.git tree
git -C tree checkout 4e7f729f
git -C tree apply /path/to/zo0k/rust/zook-x86/flock-tree.patch
git clone https://github.com/arkworks-rs/pq.git /work/pq-mc-fix
git -C /work/pq-mc-fix checkout 47063a9e
cp -R /path/to/zo0k/rust/zook-x86/src src
cd src
./run.sh build        # Rust 1.97.0, -C target-cpu=native, profile "challenge"
./run.sh test         # honest proof, verification, tampering suite
./run.sh false        # false witnesses are rejected
./run.sh time 3       # in-process timing
```

It needs an x86-64 CPU with AVX-512. `run.sh` builds offline: fetch the tree's dependencies first
(`cargo fetch` in `tree`).

## What `flock-tree.patch` changes

A patch against `Layr-Labs/flock-challenge-multi` at `4e7f729f` (MIT OR Apache-2.0, by Succinct Labs,
Benedikt Bunz and William Wang; the licence files are in that tree).

- `flock-core`: hooks the prover uses in the zero-check and NTT (a live-quarters switch, the hook for the
  first-round message, a section timer for diagnostics), and kernel additions.
- `flock-prover`: the dependency on `ark-mc` (a path dependency on `/work/pq-mc-fix`, as in the measured build;
  `Cargo.lock` moves `blake3` to 1.8.9); one method made public (`r1cs_hashes/blake3.rs`); the allocator keeps blocks of 1 MiB and more for
  the next proof and asks for huge pages on blocks of 2 MiB and more (`recycle_alloc.rs`).
- `benchmark-tools/harness`: Flock's trusted driver with one change. The timer, sandbox, seed write, proof
  capture and score arithmetic are Flock's. Verification, which happens after the timed interval, calls this
  prover's own `verify-file` mode instead of Flock's compiled-in verifier.

## Merkle hashing: `ark-mc`

Every leaf and every internal node is hashed by [`ark-mc`](https://github.com/arkworks-rs/pq) (keyed BLAKE3, 28-byte
digests, one key per tree size and level, the node index in every hash). It calls the library's range entries
(`hash_leaf_slots_into_keyed`, `hash_vertex_slots_into_keyed`) on its own storage, builds multiproofs with the
library's `select_siblings` and checks them with its `reconstruct_parents`. This prover keeps its own flat tree
layout and proof format. The earlier hand-written AVX-512 leaf and parent kernels are gone.

No code path uses Flock's Merkle module (`flock_core::merkle`) any more. One unit test in `pk/qopen_merkle.rs`
still names it as a reference.

Measured in one session against the previous code (c7i.4xlarge, 16 threads, zero knowledge on, 2026-12-14, median
of 6 harness trials): 124.33 ms with `ark-mc`, 124.48 ms before. Proofs made before this change do not verify
after it, and the reverse: the node hash is different.

## How the README row was measured

AWS c7i.4xlarge, 16 threads, 2026-12-07. `zook-bench.sh` with this build as the worker (`ZK_OFF=0`), two passes
of 2 warm-ups and 10 trials, run in opposite orders against Flock `e019293e` in the same session. Every proof
was verified. That session ran the code before the switch to `ark-mc` (commit `471740a` of this repository).

## Limits

- The statement does not bind the trial's inputs into the transcript; Flock's does.
- The security level (100.8 bits) is modeled from the parameters, not proved.
- The "Zook (no zk)" row of the README table came from a different build, which is not in this directory.
- Comments in the sources cite design notes and experiment records by path (`X86_FULL/...`, `DESIGN_Q/...`).
  Those records are not published in this repository.
