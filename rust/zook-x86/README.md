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
| `src/zc.rs` | The x86 layer: the level-0 commitment (the encoding pass, which hands finished blocks of rows to `ark-mc`), the wrapper around `ark-mc` (`zc::mc`) and the zero-check wrappers. |
| `src/zfront.rs`, `src/qe2e_fe_x86.rs` | The front end: prover and the verifier's recomputation, as one stacked zero-check instance. |
| `src/q4_triple.rs`, `src/direct_t.rs`, `src/partial_ab.rs` | Witness generation for the BLAKE3 circuit, its bit-to-field transform, and row pruning in the first zero-check round. |
| `src/ag_code.rs`, `src/ag_code_consts.rs`, `src/ag_kernel.rs`, `src/ag_cert/` | The algebraic-geometry code of ePrint 2026/2494 and its first-round kernel (AVX-512 VBMI, GFNI). |
| `src/pk/` | The opening (prover and verifier). The Merkle trees are `ark-mc`'s; `qverify_merkle.rs` only maps opened positions to trees. |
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
git -C /work/pq-mc-fix checkout 2c1c42f8   # branch block-commit-reuse (arkworks-rs/pq PR #18)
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
- `flock-prover`: the dependency on `ark-mc` with its `parallel` feature (a path dependency on `/work/pq-mc-fix`, as in
  the measured build; `Cargo.lock` moves `blake3` to 1.8.9); one method made public (`r1cs_hashes/blake3.rs`); the allocator keeps blocks of 1 MiB and more for
  the next proof and asks for huge pages on blocks of 2 MiB and more (`recycle_alloc.rs`).
- `benchmark-tools/harness`: Flock's trusted driver with one change. The timer, sandbox, seed write, proof
  capture and score arithmetic are Flock's. Verification, which happens after the timed interval, calls this
  prover's own `verify-file` mode instead of Flock's compiled-in verifier.

## Merkle trees: `ark-mc`

Every Merkle tree of this prover is built, opened and checked by [`ark-mc`](https://github.com/arkworks-rs/pq): its
binary BLAKE3 tree over rows of a length set at run time (`Blake3RowsConfig`; keyed BLAKE3, 28-byte digests, one key per
tree size and level, the node index in every hash). The prover calls three things, all through one wrapper (`zc::mc`,
about 130 lines):

- **commit**: `commit_blocks_reusing`. The encoding pass hands each finished block of 256 rows to the library, which hashes
  its leaves and the tree levels inside it while they are in cache. The thread that finishes the sixteenth block of a
  group also hashes the four levels above those blocks, and the few levels above the groups are built when the pass
  returns. The digest storage of the previous proof's trees is handed back to the library instead of being allocated
  and zeroed again.
- **open**: `open_based`.
- **verify**: `verify_based`.

The prover has no tree layout, leaf or node hashing, or multiproof code of its own, and nothing in it names Flock's
Merkle module (`flock_core::merkle`). The proof format is the same as before: the siblings of a tree are the library's
sibling lists, level by level from the leaves, written end to end.

Diagnostic paths that depended on the old tree code are gone: `ZC_COMMIT=old`, `ZC_SUBTREE`, the timing stubs
`ZC_P2_MODE` 1, 3 and 5, and the leaf self-check.

The wrapper uses `unsafe` in two places. The pass's threads reach the library's blocks by index through a raw pointer,
because the pass hands every block over exactly once and a lock per block would cost a second list of 4,096 entries
before the pass can start; the old code reached its tree storage the same way. And the flat salt buffer becomes the
library's list of 16-byte salts without a copy.

Measured against the previous code (hashing through `ark-mc`, tree and multiproofs the prover's own) in one session
(c7i.4xlarge, 16 threads, zero knowledge on, 2026-12-15, in-process, 2 warm-ups and 3 runs per pass, four passes each):
prover 134.4 to 136.4 ms against 134.9 to 136.2 ms; level-0 commitment 27.6 to 27.9 ms against 27.1 to 27.5 ms;
verifier 3.2 to 3.4 ms against 3.7 to 3.8 ms; proof 469 to 472 KB in both; security level unchanged. The 0.5 ms left
in the commitment is the library's two lock operations per block. Proofs made before the move to
`ark-mc` do not verify after it, and the reverse: the node hash is different.
