# T12 — thread-utilization audit and fixes (worker G, Round 5, 2026-11-30)

Labels: **[M]** measured on the benchmark host (container `bench`, every heavy step under `~/bench-run`); **[C]** counted
from source; **[D]** derived from measured numbers; **[E]** estimate.

**STATUS: CHECKPOINT, not final.** The server stopped answering SSH (connection closed, then "connection refused") at about
22:10 UTC, in the middle of timing session `var4`; I did not reboot or stop anything. Missing because of that: the timing of
the last three fixes (section 3, items 6-8), `test` and `false` on the final build, the three A/B/B/A sessions of the
combined build, and the copies of the server-side session logs (`~/util/logs/var1..var4`, `f3-*`). Everything marked [M]
below was read from those logs before the connection dropped. See section 6 for the exact resume steps.

## Result so far

| Build (one binary, switches) | Total, ms [M] | Opening | Tail | Adapter | Session |
|---|---|---|---|---|---|
| `/work/zx7-small` (base) | 159.4 / 159.1 | 24.0 / 24.1 | 2.5 | 0.7 | var3 |
| + prover on a pool worker, parallel generic leaves | 157.0 / 155.4 | 21.7 / 21.4 | 2.5 | 0.7 | var3 (arm L) |
| + parallel 2^16 eq tables | 155.7 / 155.5 | 21.0 / 20.5 | 2.5 | 0.1 | var3 (arm E) |
| + tail work beside the z-fold | 154.2 / 154.7 | 20.8 / 20.6 | 1.5 | 0.1 | var3 (arm P) |
| + parallel lincheck rounds | 154.7 / 154.2 | 21.0 / 20.7 | 1.3 | 0.1 | var3 (arm T) |

- **−4.8 ms (159.25 → 154.45 ms) in one session of 21-proof arms, every proof verified [M].** This is one A/L/E/P/T/T/P/E/L/A
  pass, not yet the three A/B/B/A sessions the work order asks for.
- Fixed-input proof (`run.sh vector`) byte-identical to zx7-small's (sha256 e916b0ca…) after every step, including the last
  build with all eight fixes [M]. `sparse-test` PASS on the last build [M]. `test` and `false` not yet run on it.
- Idle-thread time, in wall-ms equivalents ((16 − working threads) × wall / 16, summed over sections): **16.9 → 11.2 ms**
  after the first five fixes [M, D] (`logs/util/base-prof/table.txt`, `logs/util/f3-prof/table.txt`).

## 1. Method

- `ZC_UTIL=1` (new, `flock_core::zook_util`, hooked into Flock's `gaptime::mark` and called from the Zook sources) records
  section marks with CLOCK_MONOTONIC. Disabled it is one cached-bool load; the proof bytes do not depend on it [M, vector].
- Wall time per section: median over 21 proofs of an unprofiled run (`perf_run.sh` with `PERF_F=0`).
- Threads: `perf record -p <prover> -e cpu-clock -F 4001 -k CLOCK_MONOTONIC` (per-thread software clock, so idle CPUs are
  not woken by the profiler), 21-31 proofs; each sample is assigned to its section by timestamp. "busy" = samples /
  (rate × wall); "work" = the same without scheduler code (rayon-core, crossbeam, futex, yield, kernel scheduler).
  Profiler overhead 3.7% on the total [M] (166.0 vs 160.0 ms), so wall is taken from the unprofiled run.
- Two measurement errors found and corrected on the way:
  - System-wide hardware sampling (`perf record -a -e cycles`) slowed the prover by 31% on this VM [M]; not used.
  - `cpu/wall` from the process CPU clock is wrong for sections shorter than a few ms: the kernel accounts a running
    thread's time at ticks and switches, so the time lands in a neighbouring section (values up to 280 "threads").
    The first table and my first reading of the grinds (1.2-4 threads) were wrong for that reason. `FLOCK_GRIND_TRACE=1`
    shows 14-16 workers joining a grind within 40 µs and 1.2 G nonces/s [M]: grinding is compute-bound, not idle.

## 2. Serial and under-parallel sections of zx7-small [M]

Sections with at least 0.12 wall-ms of idle equivalent; the full table (115 sections) is `logs/util/base-prof/table.txt`.

| Section | Wall ms | Threads working | Idle-eq ms | Why |
|---|---|---|---|---|
| Witness generator + commitment pass 1 | 32.75 | 15.29 | 1.45 | one region; ramp-up and uneven tail of the last tasks |
| Commitment pass 2 (transform, leaves, hot subtrees) | 31.23 | 15.58 | 0.83 | join of two regions; same |
| Tail: comb table (transpose of eqq) | 1.20 | 0.99 | 1.13 | serial on the calling thread; no challenge after the zero-check enters the transpose |
| L0 witness fold ‖ folded kernel | 6.91 | 14.37 | 0.71 | region entered from outside the pool; serial table build inside |
| Tail: lincheck, 9 rounds | 0.73 | 0.99 | 0.68 | serial loops, transcript-serial between rounds |
| L3 leaves + tree | 0.66 | 1.01 | 0.62 | 17-lane rows (272 B) are not whole 64-byte blocks, so 2,048 leaves took the one-leaf scalar hash, serially |
| Opening adapter | 0.65 | 1.02 | 0.61 | two serial 2^16 eq tables (one per claim) |
| Zero-check tail rounds (n23 and below) | 2.97 | 13.02 | 0.55 | Flock's code; small levels, fork/join-bound |
| L0 Gram matrices | 0.88 | 7.19 | 0.49 | 32 tasks per claim entered from outside the pool |
| z-fold x3 | 7.76 | 15.11 | 0.43 | one region |
| L1 kernel update, layers with blocks ≥ 2^13 | 1.07 | 9.51 | 0.43 | one region per layer, each entered from outside the pool |
| L1 fold stage, folds | 1.29 | 10.92 | 0.41 | 8 regions |
| L2 encode | 0.52 | 4.34 | 0.38 | small data, several regions |
| r1: C arm (first 7.7 ms of round one) | 7.71 | 15.26 | 0.36 | join start |
| rand: coins + 21 MB salts | 0.63 | 7.64 | 0.33 | region from outside the pool, 0.6 ms long |
| L1 kernel update, layers with blocks 2^8..2^12 | 0.49 | 6.33 | 0.30 | 5 regions of about 40 µs of work each |
| L1 salts (2 MB) | 0.34 | 2.27 | 0.29 | serial zero fill of the buffer, then a short region |
| L1 tree parents | 0.44 | 5.70 | 0.28 | one region per level (7), serial top |
| L2 fold stage, folds | 0.34 | 2.64 | 0.28 | 8 regions on 0.8 MB |
| L1 kernel update, layers with blocks < 2^8 | 0.29 | 1.04 | 0.27 | 7 layers in a serial loop |
| Tail: link frob_sum x4 | 0.28 | 0.93 | 0.26 | serial; two of the four need no later challenge |
| L1 fold stage, round messages | 0.67 | 9.77 | 0.26 | 4 regions |
| Publish (write + rename) | 0.27 | 0.83 | 0.26 | kernel file write; outside the prover |
| Tail: lane-bank statistics | 0.27 | 1.05 | 0.25 | serial |
| L2 leaves + tree | 0.35 | 5.58 | 0.23 | region per level |
| W2: salts + 2,048 leaves + tree | 0.23 | 1.06 | 0.21 | 2-lane rows: scalar one-leaf hash, serial |
| Serialisation | 0.20 | 1.08 | 0.18 | serial copy of the proof |
| **All sections** | **158.0** | | **16.9** | |

By stage [D]: opening 7.6 ms, tail + adapter + W2 3.6 ms, zero-check 1.7 ms, witness 1.5 ms, commitment 0.9 ms,
z-fold 0.5 ms, rand 0.4 ms, publish + serialisation 0.4 ms.

Structural cause behind most opening rows [C]: `prove_source` ran on the main thread, which is not a pool worker. Each of
its roughly 150 parallel steps was a top-level region: the main thread parks on a latch, a sleeping worker is woken to start
the region, and the main thread is woken at the end. Flock's ranked prover runs the whole proof on a pool worker
(`seed_pipe::on_hot_worker`) for this reason.

## 3. Fixes (all implementation-only; switch in brackets, default on unless noted)

| # | Fix | Measured effect [M] | Session |
|---|---|---|---|
| 1 | **Whole prover on one pool worker** [`ZC_ON_WORKER`]: `prove_source` runs inside `flock_core::in_pool`; parallel steps become nested joins | total 159.2/159.3 → 156.0/156.4 ms (−3.0); opening 24.0 → 21.8/22.1 | var1 |
| 2 | **Generic leaf hash in parallel** [`ZC_LEAF_PAR`] (17-lane L3, 2-lane W2) | L3 leaves + tree 0.7 → 0.1 ms; total 156.9/156.8 → 156.0/156.1 (−0.8) | var2 |
| 3 | **2^16 eq tables as a parallel outer product** [`ZC_EQ_PAR`] | adapter 0.7 → 0.1 ms; total −0.6 | var3 |
| 4 | **Tail work beside the z-fold** [`ZC_TAIL_PRE`]: transpose of eqq, C bit weights and their Frobenius sum run on one worker during the z-fold; alpha-combination parallel; the three remaining Frobenius sums joined | tail 2.5 → 1.5 ms; total −1.1 | var3 |
| 5 | **Parallel lincheck rounds** [`ZC_LC_PAR`] (rounds with ≥ 16 row pairs) | tail 1.5 → 1.3 ms; total within noise (154.45 vs 154.45) | var3 |
| 6 | Bottom seven kernel-update layers in one region over the active 128-cell blocks [`ZC_BAS_LOW`] | **not yet timed** (server down); vector identical, `sparse-test` PASS | — |
| 7 | Opening tree parents by 1,024-leaf subtrees, one region [`ZC_TREE_SUB`] | **not yet timed**; vector identical | — |
| 8 | Salt buffers without the zero fill | **not yet timed**; vector identical | — |

Tried and not adopted [M]:

- Flock's keep-awake guard (`hot_pool::HotPool`) across the tail and opening [`ZC_HOT=1`, off]: 156.6/156.6 with re-arming,
  156.1/156.9 without, 156.9/156.3 with `FLOCK_HOT_POOL_SPINS=1000000`, against 156.0/156.4 without the guard (var1). No
  gain; the opening's cpu/wall did not rise, so the spinners probably did not stay up. Not investigated further.
- Grind pre-warm (`sl1_grind_prewarm`) [`ZC_GRIND_WARM_US`, 0 = off]: 150/400/1500 µs gave 156.7/156.0, 156.1/155.9,
  155.9/156.1 against 156.0/156.1 (var2). Helper start moved from about 37 to 3 µs, which is below the session noise.

Why the proof bytes cannot change [C]: no fix moves a transcript operation. Fix 4 moves computations that read only the
zero-check's finished challenges (rho, r, the round-one point) ahead of `lam`; the values are the same and they are
absorbed nowhere. Fixes 3, 5 and 6 regroup exact field sums and products. Fixes 2 and 7 call the same leaf and parent
functions on the same inputs. Checked by `run.sh vector` after each step [M].

## 4. What remains idle after fixes 1-5 [M] (`logs/util/f3-prof/table.txt`, 11.2 ms idle-eq)

Witness 1.06, commitment pass 2 0.71, tail lincheck 0.53, L0 fold ‖ kernel 0.52, zero-check tail rounds 0.51,
z-fold 0.37, L2 encode 0.30, publish 0.28, round-one start 0.28, L1 bottom layers 0.27 (fix 6), tail statistics 0.26,
L1 folds 0.26, L1 salts 0.25 (fix 8), L2 folds 0.23, L1 large layers 0.22, L2 leaves + tree 0.21 (fix 7).
Not attempted: parallel lane-bank statistics (≤ 0.2 ms [E]), fused fold + next message in `DenseStage` (traffic, not
utilization), the witness and commitment region tails (1.8 ms together; these are Worker F's functions in `zc.rs`).

## 5. Files

- Patch against zx7-small: `src/util/zx7-small_to_zx8-util.patch` (8 files); flock-core additions (marks only):
  `src/util/flock-core_zook_util.patch`.
- Sources: `src/util/zx8-util/` (paths `/work/zx8-util`), `src/util/flock-core/` (`lib.rs`, `gaptime.rs`; originals in
  `flock-core-base/`), tools `src/util/tools/` (`perf_run.sh`, `util_table.py`, `util_session.sh`).
- Logs: `logs/util/base-marks/run.log`, `logs/util/base-prof/{run.log,table.txt}`, `logs/util/f3-prof/table.txt`.
  Still only on the server: `~/util/logs/var1`, `var2`, `var3`, `var4` (partial), `f3-marks`, `f3-prof`.
- Conflict note for Worker F: `zc.rs` gains two new functions (`um`/`uctx`, `tree_fill_parents_sub`); no existing function
  in it is edited. `commit_l0` in `qe2e_x86.rs` gains one mark line.
- Not edited: CURRENT_STATE.md, IDEA_LOG.md, CHECKPOINT.md, ROUND5_STATUS.md.

## 6. Resume steps (when the server answers again)

1. Check `~/bench-lock.log`, `docker ps` (container `bench` may need `docker start bench`), and that `~/zx8-util` holds
   binary sha256 13d44e52… (the build with all eight fixes).
2. `~/bench-run ~/util/check.sh zx8-util all` (vector identity, `test`, `false`, `sparse-test`).
3. `~/bench-run ~/util/util_session.sh var4 A=zx7-small T=zx8-util,ZC_BAS_LOW=0,ZC_TREE_SUB=0 B=zx8-util,ZC_TREE_SUB=0
   S=zx8-util S=zx8-util B=… T=… A=zx7-small` for fixes 6 and 7.
4. Three sessions `~/bench-run ~/util/util_session.sh abba-sN A=zx7-small U=zx8-util U=zx8-util A=zx7-small`.
5. Copy `~/util/logs/` to `logs/util/` and replace this checkpoint by the final numbers.
