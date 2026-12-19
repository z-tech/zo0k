# zook-x86: the prover behind the Flock challenge row

This is the source of the "Zook" row (131.73 ms, zero knowledge on) in the Flock challenge table of the
[top-level README](../../README.md): a zero-knowledge prover and verifier for 2^18 BLAKE3 compressions over
GF(2^128), for x86-64 with AVX-512.

**Research prototype. Unproved, no security review.** The Lean development in this repository does not cover
this code.

The files under `src/` are the ones that were benchmarked. They are not a Cargo crate: they
build as an example inside a patched copy of the Flock challenge tree, whose crates they use for field
arithmetic, the Fiat-Shamir challenger, the thread pool and the BLAKE3 witness (the full list is under "What still
comes from Flock").

## Contents

| Path | What it is |
|---|---|
| `src/qe2e_x86.rs` | Entry point: prover, verifier, proof format, test and timing modes. It includes the other files. |
| `src/zc.rs` | The x86 layer: the code (`zc::code`, from `ark-codes`), the level-0 commitment (the encoding pass, which hands finished blocks of rows to `ark-mc`), the wrapper around `ark-mc` (`zc::mc`) and the zero-check wrappers. |
| `src/zfront.rs`, `src/qe2e_fe_x86.rs` | The front end: prover and the verifier's recomputation, as one stacked zero-check instance. The zero-check rounds are `ark-sc`'s `ZeroCheck` (module `zcheck` in `zfront.rs`). |
| `src/q4_triple.rs` | Witness generation for the BLAKE3 circuit. |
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
git -C /work/pq-mc-fix fetch origin z-tech/ark-sc-zerocheck
git -C /work/pq-mc-fix checkout 17d6632    # arkworks-rs/pq PR #30 (ark-sc's ZeroCheck), on PR #24's branch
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

- `flock-core`: a section timer for diagnostics (`zook_util`, off unless `ZC_UTIL` is set; `gaptime::mark` also
  records into it). Nothing else: the patch no longer touches Flock's zero-check, lincheck or NTT.
- `flock-prover`: the dependencies on `ark-sc`, on `ark-mc` with its `parallel` feature, on `ark-transforms`, on `ark-codes`
  with its `reed-solomon` feature, on `ark-hardware` with its `gf2-128` feature and on `ark-interop` (path dependencies
  on `/work/pq-mc-fix`; `Cargo.lock` moves `blake3` to 1.8.9); the allocator keeps blocks of 1 MiB and more for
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

### What still comes from Flock

What `src/` uses from the Flock tree, by module:

- `flock_core::field`: the GF(2^128) element `F128`, `F256Unreduced`, `PHI_8_TABLE`, and two AVX-512 GHASH helpers
  (`gf2_128::x86_64`) in the AG first-round kernel.
- `flock_core::challenger` and `flock_prover::challenger`: the Fiat-Shamir challenger, its proof-of-work and
  `sl1_grind_prewarm`; `flock_core::hash::HashKind` chooses the transcript's hash.
- `flock_core::hot_pool`, `scratch` and the pool-ownership calls (`set_pool_owner`, `in_pool`, `is_pool_owner`,
  `owns_whole_pool`, `ranked_pool_built`), and `flock_prover::init_perf_thread_pool`: the thread pool and scratch memory.
- `flock_core::bits::transpose_8_strided_u64s_to_regs` in the witness generation.
- `flock_core::zook_util`: the diagnostic timer the patch adds.
- `flock_prover::r1cs_hashes::blake3` (the BLAKE3 circuit and compression), `seed_pipe` (the seed's compressions) and
  `recycle_alloc` (the allocator).
- `flock_core::ntt::AdditiveNttF128`: only in two tests, as the reference the code is compared with.
- `src/flock_verify_time.rs` (not part of the prover) uses Flock's verifier and its proof format (`proof_io`,
  `merkle::HashKind`, `Blake3Setup`).

The zero-check, the lincheck, the code's transform over GF(2^128) (multipliers and AVX-512 kernels, last section) and
the Merkle trees no longer come from Flock.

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

### The zero-check

The zero-check is `ark_sc::ZeroCheck` (arkworks-rs/pq PR #30), called from module `zcheck` in `zfront.rs`; no Flock
zero-check or lincheck code runs. The instance is `sum_x eq(r, x) a(x) b(x)` over 26 variables, where `a` and `b` are
the packed bits of A and B folded by the 64 AG weights. After the skip, the rounds run in windows of three
(`ZeroCheckConfig { window: 3, memory: 3 * 2^23 * 16 bytes, parallel: true }`):

- rounds 1 to 3 read the bits, fold the low six variables (`fold_low_bits`) and take the window's 27 products;
- rounds 4 to 6 read the bits again, fold nine variables and store the tables (3 · 2^21 entries each, the three live
  quarters, written with non-temporal stores, `store_values`);
- every later window reads the stored tables, binding the previous window on the way (`fold_values`).

The inner loops are `ark-sc`'s `Hw` kernels (`ark_hardware::ark_transforms::gf2_128_zero_check`: GFNI and VPCLMULQDQ);
`HwEl` in `zfront.rs` forwards them to Flock's element type. A's fourth quarter is zero and is not read. B's fourth
quarter (the public mask, one block repeated) is not in B's table either: A is zero there, so the products vanish while
the two quarter variables are Boolean and rounds 1 to 24 do not depend on it. Bound by rho_1..rho_24 it is one value d
(the 256-word period bound by rho_1..rho_8), so B = B' + d x_25 x_26: `zcheck::Dq` adds its terms to the messages of
rounds 25 and 26 (from A's stored values `ZeroCheck::stored()` gives at round 25) and to b(rho). Neither pass stores or
reads that quarter (`ZC_DQ_TAIL=0`: the periodic table, stored with the others). The rounds run under flock_core's
keep-awake guard (`HotPool`), as main's zero-check does: the pool's other workers spin between the parallel passes
instead of sleeping (`ZC_ROUNDS_HOT=0`: off). The buffers are reused from one proof to the next. The AG skip's
first round stays this prover's `SkipRule`. The shared state of the earlier version (`StackCh`, `ZookZc`,
`ZOOK_LIVE_QUARTERS`) is gone, and `flock-tree.patch` no longer touches any zero-check or lincheck file.

The proof bytes are unchanged: `./run.sh vector` gives the same 471,292-byte proof as `main`.

### Formal acceptance, 2026-12-19 (second run)

The prover medians were **127.35 ms on main** and **132.4 ms on this branch**, a gap of **5.05 ms** (4.0%). The prover
criterion (no slower than main) is not met. Verifier medians were 3.2 ms on main, with no spread across its four passes
at the log's 0.1 ms resolution, and 3.25 ms here. All five gates passed on the committed build, the 471,292-byte
canonical proof matched main byte for byte, and all 24 timed proofs verified. Modeled security is 100.8 bits in both
builds (the same shape and profile id in every pass).

B was main `a752c2e`; N was this branch at `4b241f0` with pq `29956ca`, under the same procedure as the first run.

| Measure | main (B) | Zook (N) |
|---|---:|---:|
| Prover pass medians, ms | 127.8, 126.9, 125.4, 128.7 | 133.5, 130.2, 131.3, 133.7 |
| Median prover, ms | 127.35 | 132.4 |
| Front end without W2, ms | 55.4–55.7 | 59.5–60.5 |
| Projection x3 (round one), ms | included in lockstep | 21.5–22.4 |
| Zero-check lockstep and adapter, ms | 46.9–47.2 | 29.2–30.2 |
| Witness fold x3, ms | 7.0–7.2 | 7.3–7.7 |
| Witness, ms | 26.1–27.7 | 25.9–26.6 |
| Level-0 commitment, ms | 25.0–25.3 | 25.0–25.3 |
| Opening, ms | 17.8–19.2 | 17.7–19.4 |
| Verifier pass medians, ms | 3.2, 3.2, 3.2, 3.2 | 3.2, 3.2, 3.3, 3.3 |
| Timed proof sizes, bytes | 468,000–473,224 | 468,548–472,988 |
| Modeled security, bits | 100.8 | 100.8 |

Since the first run: B's fourth quarter is left out of the zero-check tables (`zcheck::Dq`), and the rounds run under
the keep-awake guard. Section marks (`ZC_UTIL=1`) in the same session put round one level with main (21.3–22.3 ms here,
22.0–22.5 ms on main); the gap is in the two sweeps over the bits: rounds 1–3 14.7–15.4 ms here against 12.15–12.41 ms
on main, rounds 4–6 10.8–11.6 against 9.69–10.02 ms. Main's second sweep reads and stores fewer bytes (it skips B's
four constant lines and A's one constant line per 32-line block and stores compact tables); its first sweep takes the
27-point products at about half our cost.

### Formal acceptance, 2026-12-19 (first run)

The prover medians were **133.2 ms on main** and **139.95 ms on this branch**, a gap of **6.75 ms** (5.1%). Verifier
medians were 3.25 ms and 3.2 ms; main's verifier pass spread was 0.1 ms. The prover criterion (no slower than main) is
not met; the verifier is within tolerance. All five gates passed on the committed build, the 471,292-byte canonical
proof matched main byte for byte, and all 24 timed proofs verified. Modeled security is 100.8 bits in both builds (no
parameter changed).

B was main `a752c2e`; N was this branch at `9cc1460` with pq `213a0d2`. The locked run used
`ZK_OFF=0 ZOOK_WORKER_INPUT=closed Q_WARM=2 ./run.sh time 3` in B N N B N B B N order, two warm-ups and three measured
proofs per pass.

| Measure | main (B) | Zook (N) |
|---|---:|---:|
| Prover pass medians, ms | 133.9, 132.5, 132.5, 134.5 | 141.1, 140.2, 139.5, 139.7 |
| Median prover, ms | 133.2 | 139.95 |
| Front end without W2, ms | 58.2–59.4 | 64.9–65.9 |
| Projection x3 (round one), ms | included in lockstep | 22.4–23.3 |
| Zero-check lockstep and adapter, ms | 49.2–50.9 | 33.5–34.7 |
| Witness fold x3, ms | 7.2–7.6 | 7.4–8.3 |
| Witness, ms | 28.2–28.7 | 27.7–28.7 |
| Level-0 commitment, ms | 25.5–25.8 | 25.6–26.2 |
| Opening, ms | 19.2–20.1 | 19.2–19.4 |
| Verifier pass medians, ms | 3.3, 3.2, 3.3, 3.2 | 3.2, 3.2, 3.3, 3.2 |
| Timed proof sizes, bytes | 468,156–473,076 | 468,320–472,344 |
| Modeled security, bits | 100.8 | 100.8 |

Since the four-group benchmark below (gap 22.35 ms): the first window reads whole blocks with its suffix weights folded
into the affine maps; the stored window (rounds 4 to 6) runs as eight-suffix tiles in one call per run, folds each
word in one assembly block, folds the A and B tiles together (they share the maps), prefetches the next tile but one (a line at a time, as the first window now does: pq `17d6632`),
and builds its tile weights with vector products instead of the portable scalar product; the witness fold and the
identity-C capture work in a plane layout with per-worker sums; the round-one and witness-fold eq weights are built in
parallel from two halves. Stage times in separate single runs of this build: rounds 1–3 15.0–15.3 ms, rounds 4–6
12.4–13.4 ms, rounds 7–9 3.2–3.6 ms, rounds 10–26 0.65 ms in total.

### Four-group production benchmark (previous)

The formal prover medians were **132.75 ms on main** and **155.10 ms on the four-group build**, a gap of **22.35 ms** (16.8%). Verifier medians were 3.20 ms and 3.30 ms. Main’s verifier pass spread was 0.20 ms.

The prover missed the parity criterion. The verifier passed its tolerance. All five gates passed, all 24 timed proofs verified and the 471,292-byte canonical proof matched byte for byte. The formal comparison used main `a752c2e` and zo0k `13ffd87` with pq `1b8be31`. Each build ran four passes under the exclusive lock, with two warmups and three measured proofs per pass.

| Pass medians, ms | Main | Four-group build |
|---|---|---|
| Prover | 133.0, 131.6, 132.5, 133.4 | 154.9, 155.3, 155.8, 154.1 |
| Verifier | 3.2, 3.2, 3.3, 3.1 | 3.3, 3.3, 3.3, 3.3 |

| Stage median, ms | Main | Four-group build |
|---|---:|---:|
| Prover | 132.75 | 155.10 |
| Front end | 59.00 | 80.40 |
| Witness generation | 28.50 | 28.05 |
| Level-0 commitment | 25.70 | 26.05 |
| Projection | 0.00 | 25.55 |
| Zero-check and adapter | 50.20 | 44.15 |
| Witness fold | 7.50 | 9.60 |
| Tail | 1.35 | 1.20 |
| Opening | 18.40 | 19.35 |
| Verifier | 3.20 | 3.30 |

Main includes projection in its zero-check interval. Compare the front-end total across builds. The earlier eight-pass formal gap was 22.75 ms. The same-session comparisons with the previous kernel measured a 2.60 ms and a 0.20 ms saving for the cleaned-up implementation.

### Previous direct-lane benchmark

The prover medians were **127.2 ms on main** and **149.95 ms on this branch**, a gap of **22.75 ms** (17.9%). Main’s four prover passes spanned 2.2 ms. Verifier medians were 3.25 and 3.2 ms, with a 0.1 ms baseline spread.

B was `a752c2e`. N was `52e6170` with pq `96d9d1e`. The locked run used `ZK_OFF=0 ZOOK_WORKER_INPUT=closed Q_WARM=2 ./run.sh time 3` in B N N B N B B N order. Entries are pass medians or their ranges.

| Measure | main (B) | Zook (N) |
|---|---:|---:|
| Prover pass medians, ms | 126.7, 127.2, 127.2, 128.9 | 148.6, 150.6, 150.9, 149.3 |
| Median prover, ms | 127.2 | 149.95 |
| Front end without W2, ms | 55.8–56.2 | 76.9–79.3 |
| Projection x3, ms | included in lockstep | 23.7–24.8 |
| Zero-check lockstep and adapter, ms | 47.0–47.7 | 42.9–44.1 |
| Witness fold x3, ms | 7.0–7.2 | 8.8–9.4 |
| Tail, ms | 1.2–1.5 | 1.1–1.2 |
| Level-0 commitment, ms | 25.0–25.5 | 24.9–25.3 |
| Opening, ms | 18.0–19.7 | 18.0–18.6 |
| Verifier pass medians, ms | 3.3, 3.2, 3.2, 3.3 | 3.2, 3.2, 3.2, 3.1 |
| Timed proof sizes, bytes | 470,096–472,392 | 468,964–472,776 |
| Modeled security, bits | 100.8 | 100.8 |

The diagnostic rows use separate runs, with the first two warm-ups discarded and each group summed before taking its median. Earlier Zook values are from the preceding build.

| Diagnostic stage, ms | main | Earlier Zook | Retained Zook | Remaining gap |
|---|---:|---:|---:|---:|
| Round one with capture | 22.80 | ≈26 | 24.30 | +1.50 |
| Rounds 1–3 | 13.24 | 26.0 | 21.66 | +8.42 |
| Rounds 4–6 | 10.13 | 19.7 | 16.03 | +5.89 |
| Rounds 7–9 | 2.68 | 3.9 | 4.15 | +1.47 |
| Rounds 10–26 | 0.94 | ≈0.6 | 0.87 | -0.07 |
| Witness fold | 7.10 | 9.4–10.8 | 9.10 | +2.00 |

The previous build folded packed inputs directly into the 27 product lanes and reused scratch across four ranges per worker. Its formal prover criterion failed. All five gates passed. The canonical 471,292-byte vector matched the reference, and every timed proof verified. The preceding formal build had a 31.5 ms gap (137.3 vs 168.8 ms).

The direct compact writer and its matching reader reproduced the canonical proof. The replay includes allocation, the live A/B stores and the periodic fourth-quarter B fold.

| Experimental writer/reader | Intermediate A+B, MiB | Full-size replay, ms |
|---|---:|---:|
| Retained | 224 | 25.37 |
| Fused, dense | 224 | 26.15 |
| Fused, compact | 209 | 26.57 |

In the uninstrumented reversed-order whole-prover check, dense fusion took 151.80 ms versus 150.95 ms disabled. Binding the last identity-C coordinate after a 14-bit capture also reversed across two sequences.

The 18-accumulator first sweep passed all five gates and reproduced every checked field and proof byte. Its standalone prover took 149.60 vs 149.25 ms retained in the first clean sequence and 148.80 vs 147.65 ms retained in reverse order. The table above records that earlier formal comparison.

The four-group first sweep keeps 16 suffixes in a tile. Across two uninstrumented comparisons the cleaned-up prover took 152.60 vs 155.20 ms and 153.70 vs 153.90 ms for the previous build. All five gates passed and the canonical proof matched byte for byte.

The earlier step (every sumcheck round through `ark-sc`, Flock's zero-check still running behind `StackCh`) measured
131.5 to 133.6 ms against `main`'s 131.7 to 134.3 ms (2026-12-17, same method).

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
