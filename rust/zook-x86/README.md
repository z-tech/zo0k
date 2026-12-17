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
| `src/zc.rs` | The x86 layer: the code (`zc::code`, from `ark-codes`), the level-0 commitment (the encoding pass, which hands finished blocks of rows to `ark-mc`), the wrapper around `ark-mc` (`zc::mc`) and the zero-check wrappers. |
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
git -C /work/pq-mc-fix fetch origin z-tech/ark-sc
git -C /work/pq-mc-fix checkout b5c454c    # arkworks-rs/pq PR #24 (ark-sc), on main 3c0449b
cp -R /path/to/zo0k/rust/zook-x86/src src
cd src
./run.sh build        # Rust 1.97.0, -C target-cpu=native, profile "challenge"
./run.sh test         # honest proof, verification, tampering suite
./run.sh false        # false witnesses are rejected
./run.sh code-test    # the code's multipliers and encoder against Flock's NTT and against ark-codes
./run.sh time 3       # in-process timing
```

It needs an x86-64 CPU with AVX-512. `run.sh` builds offline: fetch the tree's dependencies first
(`cargo fetch` in `tree`).

## What `flock-tree.patch` changes

A patch against `Layr-Labs/flock-challenge-multi` at `4e7f729f` (MIT OR Apache-2.0, by Succinct Labs,
Benedikt Bunz and William Wang; the licence files are in that tree).

- `flock-core`: what the prover passes to the zero-check (`ZookZc`: the AG skip's fixed coordinates, the hook for
  the first-round message and its two hand-backs, given as an argument to a new entry point
  `prove_packed_padded_capture_s_hat_v_c_with_precomputed_ab_and_identity_c_zook`), a live-quarters switch, a section
  timer for diagnostics, and zero-check kernel additions. Nothing in Flock's NTT is changed.
- `flock-prover`: the dependencies on `ark-sc`, on `ark-mc` with its `parallel` feature, on `ark-transforms`, on `ark-codes`
  with its `reed-solomon` feature and on `ark-hardware` with its `gf2-128` feature (path dependencies on `/work/pq-mc-fix`; the measured build had the PR's branch at `30229f6`
  checked out at `/work/pq-codes`, which differs from `3c0449b` in no code the timed prover runs; `Cargo.lock` moves `blake3` to 1.8.9); one method made public (`r1cs_hashes/blake3.rs`); the allocator keeps blocks of 1 MiB and more for
  the next proof and asks for huge pages on blocks of 2 MiB and more (`recycle_alloc.rs`).
- `benchmark-tools/harness`: Flock's trusted driver with one change. The timer, sandbox, seed write, proof
  capture and score arithmetic are Flock's. Verification, which happens after the timed interval, calls this
  prover's own `verify-file` mode instead of Flock's compiled-in verifier.

## Merkle trees: `ark-mc`

Every Merkle tree of this prover is built, opened and checked by [`ark-mc`](https://github.com/arkworks-rs/pq): its
binary BLAKE3 tree over rows of a length set at run time (keyed BLAKE3, 28-byte digests, one key per tree size and
level, the node index in every hash). One wrapper, `zc::mc` in `src/zc.rs` (about 130 lines), is the only code that
names `ark-mc`. The proof format is the same as before: a tree's siblings are the library's sibling lists, level by
level from the leaves, written end to end.

### What the prover uses from `ark-mc`

The dependency is `ark-mc` with features `blake3`, `hardware`, `parallel` and `std`. Everything used is in
`ark_mc::hashers::blake3_byte_layout`, except the `Opening` struct.

| Interface | What the prover does with it |
|---|---|
| `Blake3RowsConfig::<&[u8], SALT>::new(protocol_id, session_id, Arity::Two, depth, 1, row_len, serial)`, then `.tree()` | Sets up a tree of `2^depth` rows of `row_len` bytes with one root. `SALT` is 16 with zero knowledge on and 0 with it off. The protocol id is a fixed derived key and the session id is zero. |
| `commit_blocks_reusing(n, block_rows, salts, spent_layers, run)` with `RowBlock::hash(rows)` | **Commit**, for every tree of 512 rows or more. The encoding pass hands each finished block of 256 rows to its `RowBlock`, which hashes the leaves and the tree levels inside the block while they are in cache. The thread that finishes the sixteenth block of a group also hashes the four levels above; the few levels above the groups are built when the pass returns. At level 0 that is two trees in one pass (2^20 and 2^17 rows of 512 bytes). `spent_layers` is the digest storage of a tree of the same size from the previous proof, so nothing is allocated or zeroed. |
| `commit_rows(rows, salts)` | **Commit**, for trees under 512 rows. |
| `open_based(rows, &trapdoor, idx)` | **Open**. The proof takes the `coset` of the returned opening (`Layer::Digests` per level). |
| `verify_based(&cap, n, idx, &opening)` with `ark_mc::Opening { values, salts, coset }` | **Verify**. The wrapper cuts the proof's sibling bytes back into one list per level and rejects a digest whose padding bytes are not zero. |
| `Blake3BasedOutput<SALT>` | What a commit returns: `commitment[0]` is the root, `trapdoor.salts` the salts to open, `trapdoor.layers` the digest layers (handed back to the next commit when the tree is dropped). |

Nothing else of the library is called. In particular the prover does not use its lower-level entries
(`hash_leaf_slots_into_keyed`, `hash_vertex_slots_into_keyed`, `select_siblings`, `reconstruct_parents`), which
earlier commits of this work called on the prover's own tree storage.

### What no longer comes from Flock

Before this change the Merkle code was partly Flock's and partly the prover's copy of Flock's layout. All of it is
gone from `src/`:

| Was used | From | Mentions on `main` | Now |
|---|---|---|---|
| `flock_core::merkle::Hash` (the node type) | Flock | 13 | the prover's own `zc::Hash` |
| `flock_core::merkle::merkle_multi_proof` (builds every multiproof) | Flock | 1 | `open_based` |
| `flock_core::merkle::verify_merkle_multi_proof` | Flock | 2 | `verify_based` |
| `flock_core::merkle::merkle_tree`, `hash_leaf`, `hash_pair` (reference trees and hashes in self-checks) | Flock | 7 | removed with the code they checked |
| `flock_blake3_contiguous_512` (Flock's assembly leaf kernel, behind `ZC_LEAF_ASM`) | Flock, `merkle_contiguous.S` | 1 | removed |
| `flock_core::hash::HashKind` in the Merkle files | Flock | 2 of 5 | removed; the 3 left choose the hash of the Fiat-Shamir transcript |
| The flat tree in Flock's layout, the 16-way leaf and parent hashing, the batched multiproof checker | this prover | most of the 1,325 lines removed | `ark-mc` |
| Direct calls into the `blake3` crate's internals (`platform::Platform::hash_many`, `hazmat`) | `blake3` | 10 | none; what is left is plain hashing for transcripts and keys |

`flock_core::merkle` is not named anywhere in `src/`. Two mentions of Flock's Merkle side remain, neither in the
prover's trees: `src/flock_verify_time.rs` times Flock's own verifier and imports `flock_prover::merkle::HashKind` for
it, and two files set the `merkle_hash` field of Flock's set-up parameters.

The prover still depends on Flock for everything that is not a Merkle tree: field arithmetic (`flock_core::field`),
the GF(2^8) transform of the witness generation (`ntt::AdditiveNttGf8`), the zero-check (`zerocheck`), the lincheck (`lincheck`), the Fiat-Shamir challenger and its
proof-of-work (`challenger`), the thread pool and scratch memory (`hot_pool`, `scratch`, and the pool-ownership
calls), and from `flock-prover` the BLAKE3 circuit and witness (`r1cs_hashes`), `pcs`, `prover`, `seed_pipe`,
`proof_io` and the recycling allocator. The code's transform over GF(2^128) no longer comes from Flock, neither its
multipliers nor its AVX-512 kernels (last section).

Diagnostic paths that depended on the old tree code are gone: `ZC_COMMIT=old`, `ZC_SUBTREE`, `ZC_LEAF_ASM`, the timing
stubs `ZC_P2_MODE` 1, 3 and 5, and the leaf self-check.

### Notes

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

## Sumchecks: `ark-sc`

Every sumcheck round the prover sends and the verifier checks goes through
[`ark-sc`](https://github.com/arkworks-rs/pq) (arkworks-rs/pq PR #24): the step rule says how a round message
reduces the claim, and the same rule runs in the prover's transcript and in the verifier.

| Sumcheck | Rule | Where |
|---|---|---|
| Opening folds (every level) | `Round::coefficients(2, Some(1))`: message `(c0, c2)`, `c1` derived from the claim | `pk/qopen_fold.rs` (a `Strategy`, `MaskedRounds`, driven by `prove_step`), `pk/qverify_fold.rs` (`verify_step`) |
| Lincheck rounds | the same rule | `qe2e_fe_x86.rs`, prover and both verifiers |
| Zero-check rounds 2 and on | `Round::coefficients(3, Some(1))`: message `(c0, c2, c3)` | `qe2e_fe_x86.rs` (`emit` and both verifiers) |
| Zero-check round one | `SkipRule`, a `StepRule` of this prover: the Reed-Solomon (64 cells) or AG (158 cells) skip message, its challenge and its linear reduction | `qe2e_fe_x86.rs`, `zfront.rs` |

`zc::sc` (in `src/zc.rs`) holds the rules and two transcript adapters: `Ch` puts a Flock `Challenger` behind
`ark_sc::Transcript`, `Ask` puts the opening's per-round callback behind it. Absorb and squeeze happen in the same order
as before, so the proof bytes are the same.

Flock's zero-check kernels are unchanged and stay in the Flock tree. They still call a `Challenger`: `StackCh` in
`zfront.rs` turns their requests into the stacked instance's rounds. What the zero-check needs from Zook beyond the
challenger (the AG skip's pins and first-round hook, the identity-C capture and the round-two fold weights) is now one
argument, `flock_core::ZookZc`, instead of four process-wide `Mutex`es. Two pieces of shared state are left:
`ZOOK_LIVE_QUARTERS`, read inside four of Flock's kernels, and `StackCh` itself (see "Not done" below).

Measured in one session (c7i.4xlarge, 16 threads, zero knowledge on, 2026-12-17, in-process, 2 warm-ups and 3 runs
per pass, four passes per build in the order B N N B N B B N, under `~/bench-run`, no disturbed run), against `main`
(`a752c2e`, pq `3c0449b`):

| | Prover (pass medians) | Zero-check | Opening | Level-0 commitment | Verifier | Proof |
|---|---|---|---|---|---|---|
| this change | 131.5 to 133.6 ms | 49.7 to 50.1 ms | 18.1 to 19.0 ms | 26.3 to 26.4 ms | 3.2 to 3.4 ms | 469,488 to 471,956 bytes |
| `main` | 131.7 to 134.3 ms | 49.7 to 50.1 ms | 18.5 to 19.7 ms | 26.2 to 26.4 ms | 3.3 to 3.4 ms | 469,480 to 472,320 bytes |

The security level is unchanged: no parameter (code, queries, grinding) is touched.

### Not done

- `StackCh` is not replaced by an `ark_sc::Strategy`. Flock's zero-check is one fused function that owns its round loop
  (it draws each challenge itself, and fuses odd and even rounds). A strategy driven by the caller's loop would need that
  function either split into resumable steps (a rewrite of about 1,100 lines of Flock's code, which this change keeps
  unchanged) or run on its own thread with a hand-off per round (about 30 thread wake-ups per proof, on the timed path).
- `ZOOK_LIVE_QUARTERS` stays a global: it is read in four of Flock's kernels (`lincheck.rs`, `multilinear.rs`,
  `three_var.rs`, `univariate_skip_optimized.rs`), and passing it down changes each of their signatures.

## The code: `ark-codes`

The prover's code is a Reed-Solomon code over GF(2^128), evaluated on the subspace spanned by 1, x, ..., x^(d-1) in
the novel polynomial basis. Its definition now comes from [`ark-transforms` and `ark-codes`](https://github.com/arkworks-rs/pq)
instead of Flock's `AdditiveNttF128`:

- `zc::code::Ntt` replaces `flock_core::ntt::AdditiveNttF128` everywhere in the prover and verifier. It holds the
  butterfly multipliers, read from `ark_transforms::Subspace::twiddle` and kept in one table per dimension.
- `zc::code::encode` is the reference encoder: `ark_codes::ReedSolomon::encode_rows_in_place`.
- `zc::code::El` wraps Flock's field element and implements the library's `RingElement` and `FieldElement`.

- `zc::code::kern` is the AVX-512 arithmetic: the row butterfly, the fused four-layer and eight-layer steps, the
  scaled addition and the sixteen-way fold. They call `ark_hardware::ark_transforms::gf2_128`, on Flock's element
  type, which has the layout of a little-endian `u128`.

The prover calls none of Flock's GF(2^128) transform: `flock-tree.patch` no longer touches `flock-core/src/ntt`, and
the `zook_*` functions it used to add there are gone. What remains of Flock in this path is the element type and its
scalar arithmetic. Two tests still build Flock's `AdditiveNttF128` to compare against. The proof format is unchanged.

`./run.sh code-test` checks the multipliers of dimensions 1, 2, 5, 12 and 21 against Flock's table, and the fast
encoder (which runs on the new kernels) against `ark-codes` on 8 shapes.

Measured in one session each (c7i.4xlarge, 16 threads, zero knowledge on, 2026-12-16, in-process, 2 warm-ups and 3
runs per pass, four passes per build, alternating order, both builds against the same `pq` commit; security level
unchanged, proofs 467 to 473 KB throughout):

| Step | | Prover | Level-0 commitment | Opening | Verifier |
|---|---|---|---|---|---|
| Multipliers from `ark-transforms` | after | 127.2 to 129.1 ms | 24.6 to 25.2 ms | 18.0 to 19.2 ms | 3.2 to 3.3 ms |
| | before | 128.4 to 131.9 ms | 26.3 to 26.9 ms | 18.2 to 19.3 ms | 3.1 to 3.3 ms |
| Kernels from `ark-hardware` | after | 127.6 to 130.6 ms | 25.3 to 25.6 ms | 17.4 to 19.2 ms | 3.2 to 3.3 ms |
| | before | 128.4 to 131.1 ms | 24.7 to 25.1 ms | 18.0 to 18.5 ms | 3.2 to 3.3 ms |
| Both steps, against `main` | after | 125.7 to 131.9 ms | 25.0 to 25.1 ms | 17.8 to 19.2 ms | 3.1 to 3.2 ms |
| | before | 127.0 to 131.3 ms | 26.3 to 26.7 ms | 18.1 to 19.4 ms | 3.2 ms |

The last pair is the final source of this change against `main` directly: the prover's ranges overlap (means 127.8
and 129.5 ms) and the commitment is 1.2 to 1.7 ms faster.

The first step's 1.6 ms in the commitment was not investigated. In the second step the prover's ranges overlap and
the commitment is 0.2 to 0.9 ms slower. On one thread the new four-layer kernel is 0% to 6% slower than Flock's at 32
lanes and 1% to 12% faster at 16 and 17 lanes (same buffer, rows on 64-byte boundaries).
