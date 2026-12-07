# Round 8, worker D: Zook's back end with zero knowledge off (z-fold and opening), 2026-12-07

Labels: **[M n]** measured on the bench server, n proofs per arm, under `~/bench-run`; **[C]** counted from source;
**[E]** estimate. All runs: `ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18`, 16 threads, 2 warm-ups + 3 proofs.
The host is faster today than on Dec 6 (zx10-pruned 127 ms, not 148 ms), so compare only inside a session.

## Result

- **Whole proof, Flock's harness, one session: zx10-pruned 127.70 and 126.83 ms, zx11-back 124.01 and 124.67 ms,
  Flock e019293e 110.72 ms [M 3 each; order pruned, back, Flock, back, pruned].** Gain 2.9 ms (mean of the two medians);
  the arms do not overlap. Zook is still 13.6 ms behind Flock in this session. Proofs 478,500 to 479,980 B, all verified.
- **Opening stage, in process, A/B/B/A: 17.5 and 17.2 ms -> 14.6 and 14.8 ms [M 3 each].** z-fold unchanged (7.1 to 7.4 ms).
  In-process totals of that session (128.4, 125.7 against 127.5, 126.3 ms) do not resolve the gain; the harness session does.
- Gates [M]: fixed-input proof byte-identical to zx10-pruned in mode 3 (sha256 `67e48179...8032f33`, 477,040 B) and with
  zero knowledge on (`e916b0ca...d0cd75`); `test`, `false`, `sparse-test` PASS in mode 3; `test`, `false` PASS with ZK on.
- Only implementation changes. No protocol change was built.

## Which change carries the gain (ablation, one session, in process, [M 3] per arm)

| Arm (switch set to 0) | Total ms | Opening ms | Verdict under the coordinator's rule |
|---|---:|---:|---|
| full build (first, last) | 123.3, 123.9 | 14.8, 14.1 | |
| `ZC_KFOLD_ZMM=0` | 127.6 | 16.6 | **proven end to end** (+3.7 to +4.3 ms total, +1.8 to +2.5 opening) |
| `ZC_L0_MAP_REUSE=0 ZC_L0_MAP_TABLE=0` | 124.6 | 14.6 | inside the spread; not proven |
| `ZC_BAS_BLOCKED=0` | 125.7 | 14.9 | total +1.8 to +2.4, opening inside the spread; not proven |
| `ZC_DENSE_FUSE=0 ZC_DENSE_VEC=0 ZC_KUPD_FUSE=0` | 124.9 | 15.6 | opening +0.8 to +1.5; marginal |

Run-to-run spread of a 3-proof median is about 1 ms. Only the kernel-lookup change clears it alone. The others are
kept behind their switches (same proof bytes either way) on stage evidence; drop any of them with its switch.

## Steps: before, after, floor (stage marks `ZC_UTIL=1`, median of 3 proofs [M 3]; single sessions)

| Step | Before ms | After ms | Floor | Note |
|---|---:|---:|---|---|
| z-fold x3 (361 MiB of witness bits) | 7.1 | 7.3 | 3.9 memory [C: 361 MiB at 97 GB/s read, `~/hostdiag`]; about 3.7 compute [E: 4 GFNI affine per cell, 23.7 M cells, one 512-bit affine per core-cycle] | unchanged; see below |
| tail (comb, lincheck, statistics, link) | 1.4 | 1.4 | | two attempts, no gain |
| L0 Gram (section incl. adapter) | 0.68 | 0.33 | | branch-free bit transpose, vector dot |
| L0 witness fold beside folded kernel | 6.7 | 5.2 | 4.2 [C: 384 MiB at 97 GB/s]; witness fold alone 4.5 [M 3] | within about 20% of the floor now |
| - folded kernel, lookups alone (`ZC_L0_OVERLAP=0`) | 2.05 | 0.70 | | 16 x 512-bit loads per (claim, block) |
| - folded kernel, generator images, alone | 0.34 | about 0.2 (serial inside the join) | | lane maps reused |
| L1 LAY-DP columns | 0.34 | 0.32 | | not touched |
| L1 encode + leaves + parents | 2.5 | 2.4 | | not touched |
| L1 kernel update + layout | 2.7 | 2.3 | | blocked low layers; layout takes `+ kp` |
| L1 fold stage (4 rounds) | 1.6 | 1.3 | | one pass per round |
| L2 (all steps) | 1.9 | 1.6 | | |
| Opening, tm line | 18.0 to 19.4 | 14.1 to 15.4 | | |

## What was changed (all in `src/pk/` plus two defaults)

1. **Folded-kernel lookups** (`kernel_fold_h`, `ZC_KFOLD_ZMM`). Removes [C]: 128 scalar 16-byte XORs per (claim, block),
   6.3 M table visits of 64 B that straddled cache lines. Now each table starts on a 64-byte boundary and a visit is one
   512-bit load. Moves nothing. Implied [E] 1.3 ms of the 2.05 ms; measured 1.35 ms alone, 1.4 ms in the join.
2. **Lane maps reused for the folded kernel** (defaults `ZC_L0_MAP_REUSE=1`, `ZC_L0_MAP_TABLE=1` in `run.sh` and
   `set_default_env`). Removes [C] 2 x 16,384 bit-serial map applications (about 1.6 ms CPU each, which ran almost
   serially because the witness fold holds the pool); adds 4,096 products. Join 5.4 -> 5.1 ms [M 3], inside the spread.
3. **Gram** (`bit_transpose`, `vdot`). Removes [C] 64 x 16,384 branchy bit steps and 262,144 scalar products; the dot is
   4 cells per VPCLMULQDQ vector with one reduction. 0.5 -> 0.2 ms on the tm line [M 3].
4. **Dense fold stage** (`DenseStage::fold`, `ZC_DENSE_FUSE`, `ZC_DENSE_VEC`). Removes [C] three of the four separate
   message passes (12 + 6 + 3 MiB re-read) by taking the next round's sums on the folded chunk; folds through the
   vector scaled add. 1.6 -> 1.3 ms [M 3]. The stage is bound by memory traffic, not by multiplications: vectorising
   alone gave nothing.
5. **Kernel layout takes `kvec + kp`** (`lay_dp_add`, `ZC_KUPD_FUSE`). Removes one 24 MiB read + 12 MiB write pass.
   Measured 0.47 -> 0.39 ms [M 3].
6. **Blocked transposed transform** (`bas_combination_blocked`, `tr_fused_lim`, `ZC_BAS_BLOCKED`). Fourteen bottom
   layers per 256 KiB chunk in one region (was a 32 MiB zero fill plus eight regions), then the existing fused passes.
   2.2 -> 1.9 ms [M 3].

## What failed or was rejected

- **z-fold hypotheses (a), all measured [M 3]:** three calls in sequence 7.4 ms (same); `ZC_TAIL_PRE=0` 7.1 (same);
  fixed tiles (`FLOCK_NO_LC_DYNAMIC_TILES=1`) 8.3 (worse); GFNI arm off 16.2, so the GFNI arm IS taken. The "1.8x per
  bit" premise is wrong [C]: Flock folds only its 11,313 root columns per block (2^18 x 11,313 bits = 353 MiB),
  Zook folds 3 x 2^16 x 15,409 bits = 361 MiB, the same volume. Zook's 4-in-3 packing already has no XOR-derived
  columns to skip. What Flock has in addition is root tiles written by its witness generator (pre-transposed input);
  the equivalent for Zook was the rejected "contiguous witness writes". No change made.
- **Hypothesis (c):** the kernel update was already sparse in its low layers. The query points cover all 128 chunks of
  the ambient domain, not a prefix. All top layers in one scratch pass: 1.24 ms against 1.05 ms; removed.
  `ZC_BAS_HALF=1`: 1.39 against 1.19 ms; rejected.
- **Tail lincheck through the vector kernels:** serial 1.0 ms, parallel 0.70 against 0.63 to 0.77 ms; reverted.
  Lane-bank statistics over three threads: 0.26 -> about 0.18 ms, inside the spread; reverted to keep the patch small.
- **`ZC_L0_FACTORED=1`:** join 5.4 ms, no gain.
- **Hypothesis (e) [C, M]:** in mode 3 pads, salts, W2 and masks cost 0.00 to 0.01 ms per step (`pads (XOF)`, `salts`).
  Nothing to remove.

## Leads not taken (estimates, not built)

- **Huge pages per buffer.** `ZC_HUGE=1` on this build, 0/1/1/0 [M 3 each]: zero-check 49.0 -> 47.8 ms, witness
  27.0 -> 26.0, z-fold 7.35 -> 7.0, commitment 24.3 -> 25.8; total 124.1 against 123.4 (inside the spread). Huge pages
  for the witness buffers only, 4 KiB for the commitment's, might keep about 2 ms [E]. Outside this task.
- **Region overhead.** Small parallel regions cost about 0.05 ms each regardless of size [M, stage marks]; the opening
  still has about 40. Merging regions is where the remaining sub-millisecond items are.
- **Protocol change, not built:** Flock's query-induced term needs no materialised kernel. For Zook the L1 round
  messages need partial sums over column halves, which the openings do not give; a transfer needs a verifier change.
  Upper bound of the saving: L1 kernel update + layout, 2.3 ms [M].

## Files

- Note: `X86_FULL/BACK_END.md`
- Patch: `X86_FULL/src/zx11-back/zx11-back-vs-zx10-pruned.patch` (462 lines; five files: `pk/qopen_fold.rs`,
  `pk/qopen_code.rs`, `pk/qopen_prover.rs`, two default switches in `qe2e_x86.rs` and `run.sh`; nothing under `tree/`,
  nothing in `ag_kernel.rs` or `zfront.rs`). The changed files beside it carry zx10-pruned paths.
- Logs: `X86_FULL/logs/round8/back/` (`abba-*`, `harness-114111/`, `abl-*`, `huge-*`, `gate-*`, `t1..t8-*`, `d*-*`;
  driver scripts in `scripts/`).
- Server: `~/zx11-back` (built, equal to the patch), logs `~/zx11-back-logs`.
