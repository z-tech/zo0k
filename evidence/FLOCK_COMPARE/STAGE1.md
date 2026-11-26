# FLOCK_COMPARE stage 1: packed Bizook (`B^pk`) versus Flock, measured Flock breakdown plus cost model

Date 2026-11-22. Stage 1 only (no prototype). Writes: this directory, plus scratch copies under `/private/tmp/flock_cmp`. No checkout,
sibling repo, `rust/*`, SPEC, Lean file or `tasks.json` was modified.

**Labels.** **[M]** measurement, run here, raw log in `raw/`. **[E]** estimate (arithmetic in `estimate.py`, output `estimate.out`).
**[C]** computed by the SPEC generator (`profile25.py`, output `profile25.out`). **[S]** read in a source (file:line).
**The packed protocol `B^pk` (PACKING_STUDY §7) is UNPROVED.** The proved protocol is field-valued R1CS at `N <= 2^24`. Every Bizook
number below is an estimate for an unproved design, and "faster/slower than Flock" is claimed only for the two rows measured here.

---

## 0. Summary

Workload: 2^18 BLAKE3 compressions, Flock batch form, `m = 32` bits = **2^25 packed GF(2^128) cells**. Single thread, one Apple M1 Pro,
BLAKE3 for Merkle and Fiat-Shamir in both systems, median of 7 timed runs after one warm-up (two sessions pooled, 14 runs per row).

| | prover (median) [M] | prover (fastest run) [M] | proof bytes | security target and regime |
|---|---|---|---|---|
| **Flock Secure** | 7.22 s | 5.78 s | 650,247 [M] | 120-bit, unique decoding, level-0 rate 1/2 |
| **Flock Fast** | 6.99 s | 5.33 s | 436,559 [M] | 100-bit, Johnson + OOD + fold grinding, level-0 rate 1/2 |
| **Bizook `B^pk`, profile A** (SPEC v3.4 rule, level 0 rate 1/4) | 12.5 s [E] | 9.86 s [E] | ~400,800 [E] | `Sum kappa <= 2^-100` (margin 0.37 bit), unique decoding, no grinding, ZK |
| **Bizook `B^pk`, variant B** (level 0 rate 1/2) | 9.73 s [E] | 7.76 s [E] | ~455,600 [E] | same, `lambda_q = 103` (margin 0.34 bit) |

**Verdicts (ESTIMATES, rule of brief §2: FASTER if >= 10% lower, SIMILAR within 10%, SLOWER above):**

| row | profile A | variant B | proof-size ratio (Bizook/Flock) A / B | security comparison |
|---|---|---|---|---|
| vs **Flock Secure** (like-for-like row) | **SLOWER, 1.73x** (median basis; 1.71x fastest-run basis) | **SLOWER, 1.35x** (1.34x) | 0.62 / 0.70 | **unequal**: Bizook 100-bit target vs Flock 120-bit, both unique decoding |
| vs **Flock Fast** (leaderboard row) | **SLOWER, 1.78x** (1.85x) | **SLOWER, 1.39x** (1.46x) | 0.92 / 1.04 | **unequal**: Bizook unique decoding, no grinding vs Flock Johnson + OOD + grinding, both about 100 bits |

The result is robust to the main assumptions: even with masking free, no salt cost and variant B, the estimate stays SLOWER
(6.7 s against 5.3 s fastest-run Fast, ratio 1.26).

**Recommendation on stage 2: warranted under the brief's gate.** The gate is "stage 2 only if not SLOWER by more than 2x on both rows".
All four ratios are below 2x (worst 1.85x, profile A against Fast on the fastest-run basis; 1.78x on the median basis). Stage 2 would be
a measurement of a design that is at best 1.3x slower than Flock on this workload, at the price of a prototype of an unproved protocol.
Variant B (level 0 at rate 1/2) is the better build target.

Reference point, project's own experimental work (not prior work, not a comparison row): `rust/zlock` `flock_prover::zk` costs **2.64x
plain Flock** at `m = 27` (section 5).

---

## 1. Measurement set-up [M], exact

- **Machine**: Apple M1 Pro, 8 cores, 16 GB RAM (`sysctl`), macOS (Darwin 27.0.0), other sessions running; load average 3 to 5 during runs.
  This is **not** the leaderboard's x86 runner. The leaderboard's 16-thread x86 scores are context only.
- **Compiler**: `rustc 1.100.0-nightly (787af2b8c 2026-08-25)`; `.cargo/config.toml` of the checkout sets `-C target-cpu=native`; `--release`
  (the checkout's `Cargo.toml` has no `[profile.release]` override: opt-level 3, no LTO, 16 codegen units).
- **Code**: scratch copy `/private/tmp/flock_cmp/zlock` of `rust/zlock` (= `Layr-Labs/flock-challenge-multi@5382d65`, with this project's local
  files and 8 modified files per RUST_ADAPT §7.1.2). Scratch additions only: `crates/flock-prover/examples/flock_cmp.rs`, `micro.rs` (copies in `raw/`),
  and timers in the scratch `zk.rs`. The existing benches do not build here (`blake3_proof.rs` declares a `#[global_allocator]` that conflicts
  with `flock-prover/src/lib.rs:34-38`), so a scratch harness drives the ordinary entry point `Blake3Setup::with_profile(n, profile)` then
  `prove_fast` / `verify` (`r1cs_hashes/blake3.rs:4696` area, `prove_fast` 4836, `verify` 5119).
- **Commands** (`raw/run.sh`):
  ```
  cd rust/zlock-scratch && cargo build --release --offline --locked -p flock-prover --example flock_cmp --example micro --example zlock_bench
  export RAYON_NUM_THREADS=1 FLOCK_NO_GPU=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_PHASE_POOLS=1 FLOCK_NO_WITNESS_PHASE_POOL=1 \
         FLOCK_NO_OPEN_POOL=1 FLOCK_NO_SEED_PIPE=1 FLOCK_NO_STASH_HELPER=1 FLOCK_NO_HOT_POOL=1 FLOCK_GAP_TIMING=1
  ./target/release/examples/flock_cmp 18 {secure|fast} 7 blake3 blake3     # 2 sessions per profile, interleaved secure,fast,secure,fast
  ./target/release/examples/micro {field|ntt|merkle}
  ZK_TIMING=1 ./target/release/examples/zlock_bench 8192 5 1 ; ./target/release/examples/flock_cmp 13 secure 7 blake3 blake3
  ```
- **Single thread, verified.** The first attempt with only `RAYON_NUM_THREADS=1` was **not** single-threaded (user time 2.8x wall: macOS-only wide
  pools `pcs/commit.rs:278` `wide_hash_pool`, `prover.rs:246` `phase_pool_widths`, Metal GPU `gpu.rs:232`, seed pipe, extra threads). Those results were
  discarded. With the switches above the harness reports process CPU time per proof: CPU/wall = 0.85 to 1.01 (below 1 from page-fault and swap waits,
  never above). Kill switches cover the paths read; a residual small helper thread (lincheck last-rho overlap, `lincheck.rs:5208`) is not excluded, but CPU/wall <= 1.01 shows no material parallel work.
- **Hash**: Merkle BLAKE3, Fiat-Shamir BLAKE3 (`HashKind::Blake3`), domain `flock-bench-v0`, both Flock rows. The Bizook estimate uses the BLAKE3 Merkle micro-benchmark.
- **Runs**: one untimed warm-up proof, then 7 timed `prove_fast` proofs per session on distinct block sets; two sessions per profile, pooled (n = 14). The timed interval is
  the `prove_fast` call: it includes witness generation, commit, zero-check, lincheck, opening; it excludes block-input generation, verification and `to_bytes` (leaderboard timing also includes
  input expansion and file publication).
- **Raw per-run wall (s)**: Secure session 1: 5.88 5.78 8.12 7.72 6.84 6.13 6.23; session 3: 6.32 7.58 9.15 8.24 9.58 7.82 6.86. Fast session 2: 5.38 5.33 5.85 8.13 6.98 7.10 6.38; session 4: 6.10 6.67 7.99 8.81 7.00 7.46 7.58.
  Medians: Secure 7.22, Fast 6.99; fastest 5.78 / 5.33. **Runs drift upward within a session** (peak footprint 12.7 GB on a 16 GB machine with swap in use, plus heat), so the median is about 1.31x the
  fastest run. Both bases are reported.
- Peak memory footprint 12.7 GB for Flock at this size [M] (`/usr/bin/time -l`).

## 2. Flock regimes actually run [S, M]

| | Secure | Fast |
|---|---|---|
| config | `crates/flock-core/configs/ligerito/m32_secure.toml` | `m32_fast.toml` |
| target, regime | 120-bit, `regime = "udr"`, `proximity_loss = 0` | 100-bit, `johnson_ood`, eta 0.02 |
| level-0 code | 64 interleaved lanes x 2^19 message, **rate 1/2**, codeword 2^26 cells | same |
| queries per level (6 levels) | 290, 177, 145, 132, 126, 124 | 218, 106, 71, 53, 43, 36 |
| OOD samples | 0 | 0, 1, 1, 1, 1, 1 |
| grinding | `grinding_bits = 0` at every level, **but `fold_grinding_bits` = 10, 9, 7, 5, 3, 1 is present** | `fold_grinding_bits` = 19, 14, 11, 8, 6, 4 |
| proof bytes [M] | 650,247 | 436,559 (the leaderboard reports 436 to 438 kB) |

Correction to RUST_ADAPT §7.1.3 / the brief: "Secure = no grinding" holds for query grinding only; the checkout's Secure profile still carries small fold-grinding
(`ligerito.rs:710-715`, `fold_grinding_nonces` `ligerito.rs:1047`). Flock verify: 2.1 to 3.4 ms [M].

## 3. Time breakdown

### 3.1 Flock, single thread, 2^18 compressions [M] (checkout's own timer `FLOCK_GAP_TIMING`, `flock-core/src/gaptime.rs`, marks inside `prove_fast`)

Pooled Secure+Fast, 28 runs; seconds. The marks sum to the wall time of `prove_fast`.

| phase | median | fastest run | note |
|---|---|---|---|
| witness generation + packing (+ buffer prefault) | 1.32 | 0.99 | fused with commit start |
| commitment: additive NTT + Merkle (BLAKE3, 2^20 leaves x 1 KiB) | 1.67 | 1.35 | micro: Merkle alone 0.58 s, generic NTT 0.89 s |
| zero-check (round 1 skip + URM 0.93, round 2 0.89, rounds 3+4 0.78, tail 0.10) | 2.71 | 2.30 | packed A,B,C; `C = I` fold |
| lincheck (XOR-DAG adjoint plan) | 0.18 | 0.18 | exploits `A = I (x) A0` |
| ring switching | about 0 (0.2 to 0.6 ms) | | its tensor was already captured by the zero-check and lincheck |
| opening: combine kernel (`b_combined`, ring-switch kernel) | 0.49 | 0.32 | |
| opening: recursive Ligerito (all 5 recursive levels, fold grinding) | 0.41 | 0.21 | per-level split not exposed by the timers; none added |
| serialization (`to_bytes`, separate micro) | 0.00002 | | |
| **total `prove_fast`** | Secure 7.22 / Fast 6.99 | 5.78 / 5.33 | |

Secure and Fast differ by about 3% in total; the profile changes only the recursive opening and proof size. The checkout's `prove_fast_timed` phases
(commit 3.3, zero-check 2.4 to 3.3 s, total 6.9 to 8.6 s) are a **different, slower code path** (no fused witness/commit) and were not used.

### 3.2 Bizook `B^pk`, estimate [E] (`estimate.py`; fastest-run basis in seconds, "x" = how derived)

Each row names the Flock component it corresponds to and what differs. Where no Flock component corresponds the row is a measured micro-benchmark times a counted work.

| component | profile A | variant B | derivation |
|---|---|---|---|
| witness generation and packing | 0.99 | 0.99 | **same as Flock** (same packed 2^25-cell witness); Flock measured |
| LAY-DP column arrangement (16 columns) | 0.06 | 0.06 | micro: 2 half-passes of a 2^25-cell streaming mul-add (1.887 ns/cell, `raw/micro_field.txt`) |
| level-0 encode | 2.19 | 1.04 | micro: Flock generic interleaved NTT, 16 lanes, k=23 (2.542 s) / k=22 (1.202 s), times 22/23 resp. 21/22 layers (top layer is a copy when K <= n/2), times the production factor 0.884 (Flock's production NTT 0.75 s = fastest commit 1.35 - Merkle 0.58, over generic 0.848) |
| level-0 Merkle, salted leaves | 1.72 | 0.86 | micro: BLAKE3 tree 2^23 / 2^22 leaves x 256 B (1.372 / 0.684 s) x 5/4 for the salt's extra 64-byte block. The salted 272-byte leaf through Flock's tree code took 3.386 / 1.689 s (unbatched kernel): +1.67 / +0.83 s if no tuned kernel is written |
| levels >= 1: encode, Merkle, masked folds, kernel updates | 0.50 | 0.50 | counted: L1 is 16 columns x 2^20 (2^24 cells); encode about 0.2 s + Merkle about 0.2 s + folds/kernels about 0.1 s; replaces Flock's recursive opening (0.21 s). The one least-measured row |
| zero-check (bit level, skip round, 2^32 rows) | 2.30 | 2.30 | **same as Flock** zero-check measured |
| zero-check masking (suffix-selector mask + skip mask) | 0.84 | 0.84 | no Flock counterpart; ratio from the project's masked zero-check at `m = 27`: 97.1 ms vs Flock 71.2 ms (section 5) applied to Flock's 2.30 s |
| lincheck | 0.18 | 0.18 | **same as Flock** measured (adjoint plan) |
| lincheck sum-zero mask | 0.22 | 0.22 | ratio 13.0 / 5.8 ms at `m = 27` (section 5); the masked lincheck used the CSC circuit, not the adjoint plan, so this likely **overstates** |
| `sigma1` dense kernel plus trace-dual link operand | 0.38 | 0.38 | Flock's combine kernel (0.32 s, corresponds to its ring-switch kernel) plus one extra 2^25-cell pass |
| level-0 masked folds `4 K0 (m0 - 1)` = 1.26e8 mul-adds | 0.24 | 0.24 | B01 count (B01 §5.2) x 1.887 ns |
| level-0 kernel update (transposed encode, `(n0/2) log K0`) | 0.15 | 0.08 | B01 count x 1.65 ns/butterfly (NTT micro) |
| fresh pads, masks, 127-square chain, 128 masked responses, salts, queries, serialization | 0.10 | 0.10 | counted: thousands of random cells and about 10,000 field reads; allowance |
| **total, fastest-run basis** | **9.86** | **7.76** | |
| **total, median basis** (Flock-derived rows at median, others x drift 1.31) | **12.48** | **9.73** | |

What replaces what, component by component (brief §3.2):

- **Front end** (masked bit zero-check with skip-round mask, hidden product gadget, masked lincheck, trace-dual link). Zero-check and lincheck **are** Flock's; the differences are
  the masks (rows above), the hidden product gadget (a handful of field cells, in the 0.10 s allowance) and the link, which replaces Flock's ring switching with 128 masked responses plus
  a Horner chain of 127 squares (about 257 cells and `O(128^2)` multiplications, negligible) and an F2-linear operand folded into `sigma1`. PACKING_STUDY §7 lists open points that could change
  this cost: skip-mask interplay, whether friendly (pinned) challenges are adopted, and `sigma1` being built densely (`Theta(N/128)`, which is the 0.38 s row).
- **Back end** (code switching with pads, auxiliary word, fold masks, blinded terminal, unique decoding): corresponds to Flock's commit and recursive Ligerito. It differs in: 16 columns at rate 1/4
  (profile A: oracle 134,217,728 cells at level 0, 2.0x Flock's 67,108,864) or rate 1/2 (B: 67,108,864, equal to Flock's), 2^23 / 2^22 Merkle leaves of 256 B instead of 2^20 of 1 KiB (8x / 4x more
  internal nodes), a salt per leaf, and masked folds.
- **Not in the estimate**: Bizook verifier (not asked), side channels, secret wiping, anything x86-specific.

## 4. Packed profile at 2^25 cells [C] (`profile25.py`, `profile25.out`)

Generator: `evidence/G03/checks/g03_params.py`, rule `dpmu`, `p = 64`, `N = 2^25` (so `q = 2^25 - 64`), imported read-only. A local copy of its level builder with a separate level-0 rate reproduces the
generator exactly at rate 1/4 (asserted in the script). PACKING_STUDY §5's row restated: `lambda_q 104, S 5, reads 10,103, oracle 152,117,248, explicit 762, margins 1.380 / 0.370 bits`: **reproduced**.

| profile A (SPEC rule) | `(mu, m, B, kappa, C, K, n, t)` | rate `K/n` (body `B/n`) |
|---|---|---|
| L0 | 4, 16, 2,097,152, 154, 1, 2,097,307, 8,388,608, 154 | 0.2500 (0.2500) |
| L1 | 4, 16, 131,072, 126, 10, 131,208, 1,048,576, 126 | 0.1251 |
| L2 | 4, 16, 8,192, 126, 9, 8,327, 65,536, 126 | 0.1271 |
| L3 | 4, 16, 512, 133, 9, 654, 4,096, 133 | 0.1597 |
| L4 | 1, 2, 256, 149, 71, 476, 2,048, 149 | 0.2324 |

`W2`: `K2 = 173`, `n2 = 1024`, `t2 = 135`. `lambda_q = 104`, rounds 52, reads 10,103, explicit 762, `N_S = 476`, oracle 152,117,248 cells (2^27.18).
**Error budget**: `Sum kappa * 2^100` = 0.384 (factor 1, margin 1.380 bits) and 0.774 (column union, margin 0.370 bits). Delta at level 0 is 0.375 (radius 0.375 of `n0`).

| variant B (level 0 body rate 1/2) | L0 | L1..L4 |
|---|---|---|
| shape | 4, 16, 2,097,152, **249**, 1, 2,097,402, **4,194,304**, **249**; rate 0.5001, delta 0.2500 | as A with t = 125, 125, 131, 148 |

`lambda_q = 103`, reads 11,548, explicit 758, oracle 85,008,384 cells (2^26.34), `Sum kappa * 2^100` = 0.572 (factor 1, margin 0.805) and 0.790 (column union, margin 0.340 bits). Level-0 queries rise from 154 to 249.
Both are **[C] computed only**: no Lean shape at 2^25, and the packed front end adds a few hundred `/2^128` terms (PACKING_STUDY §5 note), not priced in the generator.

**Proof size [E]** (`byte_model`: opened cells x 16 B + 16-byte salt per opened leaf + simulated Merkle multi-proof siblings x 32 B + explicit cells; framing excluded): profile A about **400,800 B**
(9,341 opened cells, 762 explicit, 6,913 siblings), variant B about **455,600 B**. The model counts BLAKE3 hashes and salts but not any extra framing; accuracy about +-10% [U].

## 5. Reference point: the project's masked prover `flock_prover::zk` (`rust/zlock`) [M]

Project's own experimental work, unproved, not prior work, **not a comparison row**. Its ZK and hiding code is local-only (RUST_ADAPT §7.1.2); `ZLOCK_STATUS.md` says its security proof is open.
Supported sizes are `13 <= m <= 27`, so the largest workload is **2^13 compressions (`m = 27`)**, not 2^18. Same env as section 1; `zlock_bench 8192 5 1` (`raw/zlock_8192.txt`), Secure profile, BLAKE3 Merkle, 5 runs after one warm-up:

| | plain Flock (zlock_bench's native path) | `zk::prove` | ratio |
|---|---|---|---|
| prove, median | 164.1 ms | 433.3 ms | **2.64x** |
| verify | 2.46 ms | 64.9 ms | 26x |
| proof bytes (with commitment) | 475,128 | 543,200 | 1.14x |

Scratch timers in `zk.rs` (`prove_inner`, median-ish of 5): mask generation + hiding commit 231 ms; masked zero-check 96 ms; masked lincheck 13.0 ms; ring vectors 7.4 ms; links + aggregation 16 ms; hiding opening 66 ms. Flock's own phases at `m = 27`
(`raw/f13_secure.txt`, prove_fast 169.7 ms): commit 65 ms, zero-check 71 ms, lincheck 5.8 ms, opening 17 ms. So at this scale masking costs about 3.8x in commit, 1.37x in zero-check, 2.2x in lincheck, and about 3.9x in the opening;
the earlier project run at `m = 22` (`rust/zlock/results/...native-20261118.csv`) gave 3.12x. Used in section 3.2 only for the zero-check and lincheck mask ratios; it is a different (not Bizook) back end and **is not** evidence for B^pk's back end.
Cross-check: my profile-A estimate over plain Flock is 1.7x to 1.85x for the whole proof, below zlock's 2.64x, consistent with a non-hiding-PCS-dominated design but not validated.

## 6. Required statements

- **Proved vs unproved**: packed Bizook is **unproved**; the proved protocol is field-valued R1CS at `N <= 2^24` (unpacked 2^32 cells would be 256x that, PACKING_STUDY §5).
- **Does the Bizook estimate exploit Flock's batch structure (`A = I (x) A0`, `C = I`)?** **Yes.** The witness, zero-check, lincheck and combine-kernel rows are Flock's own measured costs, which use `C = I` (round-1 identity-C fold),
  the XOR-DAG adjoint plan for `A0`, and block-major folds. A general R1CS would replace them. The packed sparse matrix-vector work alone is `3 nnz` per B01 over at least 2^32 bit rows (`nnz >= rows`),
  at least 1.3e10 operations, with no measured estimate made here; the Flock numbers therefore do not transfer to a general circuit. The lincheck and zero-check rows would not stay at 0.18 s and 2.3 s.
- **Leaderboard optimisations in the pinned checkout**: the checkout *is* the bot-validated leaderboard submission `5382d65` (RUST_ADAPT §7.1.3), so it contains the optimisations of that submission and of everything before it. Present in source (about 250 `FLOCK_NO_*` kill switches):
  Metal GPU Merkle/URM pipelines (`gpu.rs`, **disabled** here), phase pools and wide hash/open pools (macOS, `prover.rs:246`, `pcs.rs:112`, **disabled**), speculative seed pipeline with closed-form block generation (`seed_pipe.rs`, ranked worker only, **disabled**),
  eleven extra untimed warm-up proofs at `m >= 29` (`blake3.rs` `prove_fast`, **disabled**), x86 topology-pinned pool and AVX-512/VPCLMUL/GFNI kernels (x86 only, **inactive on this aarch64 host**), fused witness-generation-and-commit,
  XOR-DAG adjoint lincheck plan, ranked identity-C zero-check fold, additive-NTT layer fusion and low-twiddle variants, recycling global allocator (`recycle_alloc`, active), NEON kernels (active). **Active in my runs**: the architecture-independent algorithmic ones, the NEON paths, the allocator.
  **Not in the checkout**: any later leaderboard submission; the paper artifact `succinctlabs/flock` was not run. Flock's numbers here are therefore an *optimised* baseline, which makes Bizook look slower than against paper-artifact Flock.
- **Threads, CPU, flags, hash, commands**: sections 1 (M1 Pro, 1 thread verified by CPU/wall, `target-cpu=native`, release, BLAKE3 both, commands listed).

## 7. The three largest uncertainties

1. **Machine noise and single-thread validity.** Runs drift upward within a session (peak memory 12.7 GB on 16 GB, swap used, shared machine); the median is 1.31x the fastest run. The Bizook estimate is built from Flock components at both bases and the verdict ratio moves by
   under 10% between bases (1.71 to 1.85 for A, 1.34 to 1.46 for B), but absolute seconds are not portable, and this is an Apple-silicon, not an x86, result.
2. **Masking cost transfer.** The 0.84 s + 0.22 s of front-end masking comes from the project's own `m = 27` masked prover, a different protocol than B^pk's masks (the zero-check mask there is a different construction, and its lincheck used the slower CSC circuit). Range: masks free -> A 8.8 s / B 6.7 s, ratios 1.52 to 1.65 / 1.16 to 1.26 (against fastest-run Flock rows), still SLOWER.
   If B^pk needs an extra full pass over the 2^32-row bit table for the skip round, it would be worse.
3. **Back-end micro-benchmark transfer and rate choice.** Level-0 NTT and Merkle are scaled from Flock's kernels to a 16-lane, 2^23 shape (production factor measured only at Flock's own shape), the salted 272-byte leaf kernel is assumed tunable (+1.67 s for A if not), and the levels >= 1 row (0.50 s) is counted, not measured.
   Profile A versus variant B differ by 2.1 s; the level-0 rate is the dominant design lever, and variant B's lower security margin (0.34 bit) and 249 level-0 queries are [C] only.

## 8. Failures and unresolved points

- The checkout's own benches (`blake3_proof`) do not compile on this host (allocator conflict); scratch harness used.
- First single-thread attempt invalid (multi-threaded through macOS pools); re-run with kill switches (section 1).
- `zlock` cannot run 2^18 (limit `m <= 27`); the reference is at 2^13 compressions.
- Per-level PCS-opening time and Flock's per-level ring-switch time are not exposed by the checkout's timers; not instrumented (checkout unmodified).
- Flock `Secure` is described in RUST_ADAPT/brief as "no grinding"; the config has fold grinding (section 2).
- Stage 2 not started.

Files: `STAGE1.md`, `profile25.py/.out`, `estimate.py/.out`, `raw/` (Flock runs, micro-benchmarks, zlock, harness sources, `run.sh`).
