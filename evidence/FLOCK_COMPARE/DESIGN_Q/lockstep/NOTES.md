# Lockstep front end: memory fix (2026-11-23)

Scope: the scratch Apple-silicon Flock tree and `q_lock.rs` only. Kernel timing of three `m = 30`
`prove_fast_core` runs on one transcript; no opening, no masks, no verifier. Machine: M1 Pro, 16 GB, one
thread, other jobs running (load average 5 to 27 during the session).

## Result

Final binary, three alternating rounds of 10 timed runs each (`raw/after2_*.txt`), after two untimed warm-up runs:

| round | load avg | `seq` median / min | `seq` faults per run | `lock` median / min | `lock` faults per run |
|---|---:|---:|---:|---:|---:|
| 1 | 6.9 / 6.5 | 0.908 / 0.858 s | 0 to 11,117 (disturbed) | 0.866 / 0.856 s | 6 to 19 |
| 2 | 6.1 / 6.1 | 0.860 / 0.857 s | 0 to 1 | 0.859 / 0.855 s | 5 to 8 |
| 3 | 5.7 / 5.0 | 0.857 / 0.854 s | 0 to 2 | 0.861 / 0.857 s | 6 to 9 |

Before (`raw/before_*.txt`, same session): `seq` median 0.874 s, 0 to 22,000 faults; `lock` median 1.446 s,
best 0.988 s, 15,000 to 122,000 faults.

`check`: PASS (38 shared challenges, 0 mismatches, 74 identical messages per instance; `raw/after_check.txt`).

The remaining 5 to 9 faults per lockstep run were not traced. No remaining time gap is visible in the quiet
rounds (lock minus seq: -0.001 s and +0.004 s).

## What was faulting (found by tracing pool misses and system allocations)

1. **The packed witness `z` (256 MiB per instance) was never returned to the pool.** `prove_fast_core` hands it
   back inside `ProveCore`; Flock's opening recycles it, `q_lock` just dropped it. Each run unmapped 3 x 256 MiB
   and took 3 x 256 MiB fresh. Run sequentially, the allocator handed the same region back and it cost nothing
   visible; in lockstep three were live at once and each was re-faulted (`raw/t_lock_arena.txt`: 3 misses of
   `n = 16777216` and 779 MiB of system allocations per run, against 267 MiB for `seq`).
2. **One shared smallest-fit pool for three live instances** (the cause already suspected): buffers migrate
   between instances and between size classes, so the set never settles.
3. **Flock's recycling allocator was not switched on.** Flock's own prove calls `recycle_alloc::open_classes()`;
   `prove_fast_core` alone does not. About 45 blocks of 64 KiB to 1 MiB (11 MiB) per run went to libmalloc;
   that matched the 400 to 800 faults per run left after fixes 1 and 2.
4. **The setup's pre-warm set (1.4 GiB, sized for one instance) sat unused in the shared pool** once arenas
   were on, and under memory pressure pushed the machine into reclaiming pages (runs with 100,000 to 276,000
   faults after a clean warm-up).

## Changes

Flock source, `crates/flock-core/src/scratch.rs` only (`lockstep.patch`):

- Opt-in per-thread arenas: `set_thread_arena(id)`, `thread_arena()`, `clear_arenas()`, `MAX_ARENAS = 8`.
  Arena 0 (the default for every thread) is the existing global pool set. A private arena has its own F128
  pool, byte pool and the four lincheck / sparse-NTT singletons. Pinned slots, staged tokens and the hash-tree
  pool stay global.
- `touch_parked()`: faults in every page of every parked buffer without changing a byte.
- `FLOCK_SCRATCH_TRACE` (any value; `bt` adds a backtrace): prints pool misses, and the parked list inside
  `touch_parked`.

Inert for stock runs: nothing in the tree calls the new functions except `q_lock.rs`, so every thread stays in
arena 0 and uses the same statics as before. The added cost is one thread-local read per take or give, and one
`LazyLock<bool>` read on a pool miss. `flock_cmp 14 secure 2 blake3 blake3` proves and verifies with the
change (`raw/flock_cmp_lg14_after.txt`); no timing comparison of `flock_cmp` was made.

`q_lock.rs` (copy here):

- `lock` / `check`: witness `s` is generated with arena `s+1` selected on the main thread; pool thread `s`
  selects the same arena in its start handler; the shared pool is cleared after setup. `Q_NO_ARENA=1` undoes this.
- `seq` / `seqp` / `lock`: `z` goes back to the pool after each front end, and `open_classes()` is called.
  `Q_NO_RECYCLE=1` undoes both.
- Warm-up is `Q_WARM` untimed runs (default 2, was 1), then `touch_parked()` (`Q_NO_TOUCH=1` skips it).

## Not established

- **Ablations are not clean.** `raw/ablation.txt` was taken while the load average rose to 11; the first two
  rows are unusable (wall time 2 to 6 s against 1 to 3 s of CPU). Readable rows: with one warm-up and no
  touch, lockstep still reached 0.863 to 0.882 s at 6 to 8 faults after a first run with 695 faults, so the
  second warm-up and `touch_parked` matter little once arenas and recycling are on.
- **The earlier "0.05 to 0.09 s not explained by page faults" was not isolated.** It is gone, and the likely
  source is item 1 (mapping and unmapping 768 MiB per run, which the minor-fault count does not fully
  reflect), but no run separates it from the others.
- **Staged round-two state (`STAGED_R2_EQ`)**: `seq` with `FLOCK_NO_R2_EQ_REUSE=1` gave 0.862 to 0.895 s
  against 0.853 to 0.916 s in the neighbouring default run, six runs each under load. No effect is visible;
  whether the stash is ever filled in this configuration (GPU commit off) was not checked.
- **Memory footprint is higher in lockstep**: peak resident 3.4 GiB against 2.6 GiB, 1.6 GiB parked against
  0.5 GiB. On this 16 GB machine under pressure, lockstep runs are more exposed to page reclaim than
  sequential ones; the first row of `raw/ablation.txt` shows it (265,000 faults in one run).
- **No unit test for the arenas.** The `flock-core` test build fails in this tree for an unrelated reason
  (`fold2_compact_and_round45_chunk_neon_8_fused_r1` called with 3 of 4 generic arguments in test code), so a
  test written for the arenas could not be run and was left out.
- Each run still has 3 misses of the 256 KiB lincheck `z_vec` singleton per run in both modes (served by the
  recycling allocator). Not changed.
