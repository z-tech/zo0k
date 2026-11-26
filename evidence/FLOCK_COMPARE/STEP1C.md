# STEP 1c: the Apple Silicon track as the baseline

Date 2026-11-23. Measurement and estimate only (no protocol code). Scratch: `/private/tmp/flock_apple` (clone of `Layr-Labs/flock-challenge`, build copy without `.git`; the repository was never edited). Writes: this note, `step1c_parse.py`, `step1c_estimate.py` + `.out`, `raw/` (`a18_*`, `b_*` runs, `apple_flock_cmp.rs`, run scripts, `apple_benchmark_record.json`, `yukon_flock_benchmarks.json`). Labels: **[S]** read in a source, **[M]** measured, **[E]** estimate. Packed Bizook, the tight layout, the zero-column commitment and the masked-C opening are UNPROVED.

## 0. Gap to the new threshold first

The Apple-silicon tree on the same M1 Pro, single thread, no GPU, is **2.5x faster than the x86-track tree I used as the baseline**. New 0.80x thresholds (single thread, 2^18 compressions, same harness and kill-switch rules as stage 1):

| | old x86-tree baseline | Apple-tree baseline [M] | 0.80x threshold (old -> new) |
|---|---:|---:|---|
| Flock Fast, fastest run | 5.33 s | **2.12 s** | 4.26 s -> **1.70 s** |
| Flock Secure, fastest run | 5.78 s | **2.08 s** | 4.62 s -> **1.66 s** |
| Flock Fast, median | 6.99 s | 2.36 s (stable 7-run session; pooled 21 runs 2.85 s, noisy) | 5.59 s -> 1.89 s |
| Flock Secure, median | 7.22 s | 2.11 s (stable session; pooled 2.18 s) | 5.78 s -> 1.69 s |
| proof bytes | 436,559 / 650,247 | identical, 436,559 / 650,247 | |

**Estimate [E] for packed Bizook T44/T88 (ZK on, lever) on this baseline** (`step1c_estimate.out`): central **2.25 s (T44) / 2.17 s (T88)** = 1.09 / 1.05 of Flock Secure and 1.06 / 1.02 of Flock Fast on the fastest-run basis: **SLOWER by 5 to 9%; the gap to 0.80x is about 0.55 to 0.60 s (T44: 2.25 s vs 1.66 / 1.70 s).** Optimistic **1.66 s (T44) / 1.62 s (T88)** (0.80 / 0.78 of Secure; 0.78 / 0.76 of Fast) reaches the line only if every component is rewritten to Apple-tree efficiency; pessimistic 2.49 s / 2.41 s (1.20 / 1.16). The hypothetical Flock (Apple tree) with the same tight circuit and its own layout is 1.76 s (0.85 of Flock Apple), so Bizook's own advantage over a re-arithmetized Flock would be at most about 6% in the optimistic case and negative in the central one.
Security targets unequal: Bizook 2^-100 unique decoding without grinding; Flock Fast 100-bit Johnson + OOD + grinding; Flock Secure 120-bit unique decoding.

## 1. The track (read from the page's API and the repository) [S]

- **The page** `https://www.yukon.org/flock?benchmark=apple-silicon` is a Next.js page whose static HTML embeds the *x86* track's data (benchmark `eigenlabs/flock-challenge-multi/x86`, id `8abde9cf-...`: baseline 400,569 /s, best 2,297,540 /s, 16 threads). The Apple data is loaded client-side from `https://www.yukon.org/api/benchmarks` (list), `/api/benchmarks/{id}` (record) and `/api/benchmarks/{id}/submissions` (all submissions); the JS chunks name these endpoints. The Apple track is **`eigenlabs/flock-challenge`, id `8806afb8-8dfa-4a9d-8f11-4735c5fde7c9`** (the benchmark whose source is `https://github.com/Layr-Labs/flock-challenge`, workflow `benchmark-blake3-mac.yml`). I infer that the page's `apple-silicon` parameter selects this record; the page itself does not say so in the static HTML.
- **Ranked machine**: dedicated Apple M3 Max, 14 CPU cores, 36 GB unified memory, runner label `m3-max-36gb`, 10 performance cores used by default thread selection, arm64 macOS, Rust 1.97.0, `-C target-cpu=native` (`README.md`, `docs/BLAKE3_MAC_BENCHMARK.md`). Threads recorded in the scores: **10**.
- **Workload**: 2^18 = 262,144 BLAKE3 compressions (`block_len = 64`, `flags = 11`), one `prove_fast`, fresh worker process per trial under a Seatbelt sandbox; 20 machine warm-up trials discarded, 100 measured; every proof verified by a prebuilt trusted verifier (committed arm64 binary, reviewed commit `6b033a9c`, matching upstream Flock `85fc0e7c`).
- **Scoring**: `262,144 / median(100 measured trial seconds)` verified compressions per second, higher is better; timed interval = seed write to the harness through safe capture of the published proof (input expansion, witness, commit, proof, serialization, file publication included; setup, the per-worker warm-up proof and verification excluded). **Proof limit: 500,000 bytes** (secondary metric, enforced by the verifier).
- **Baseline** (record `baselineScore`): **516,419.997 /s** = median 0.5076 s, 10 threads, proof 439,311 B.
- **Current best** (record `currentBestScore`): **2,970,272.517 /s** = median **0.088256 s**, 10 threads, proof 438,895 B. It is promoted submission `ac651c0d-f095-46d9-8760-515cc903658c` by `terrapinelf`, source commit **`13f9c4b20f0b3c30338641ef2d5d1dd12d314560`** (the repository's `main` HEAD), published 2026-11-18T22:42Z. Two higher raw scores exist in the submission list (2,973,358 and 2,972,043, solver `fkiene`) with status `failed`, not promoted.
- **Not determined**: how the page labels the track (title text is client-rendered); the exact GPU core count of the ranked M3 Max (not in the repository); whether the 0.088 s median includes work overlapped with the idle start-up pause and seed pipelining described below (the code says it can).

What the leader's tree does that matters for interpreting 0.088 s [S, read in the repository]: it uses the Metal GPU (`gpu_commit.rs`, 34k lines, kill switch `FLOCK_NO_GPU_COMMIT=1` "disables everything"), efficiency-core helper pools (`epool.rs`), a **2.1 s idle start-up pause in every ranked worker** whose stated purpose is to spread trials over wall time and avoid a slow window on the runner (`lib.rs`, `RANKED_START_PAUSE`), seed pipelining (`seed_pipe.rs`, ranked worker only), a recycling allocator, and NEON kernels. None of the ranked-worker-only paths run in my harness (it is not the `flock-benchmark-worker` binary), so my numbers are "prove_fast cost" figures, not ranked-score reproductions.

## 2. Flock from the Apple tree, re-measured [M]

Build: `cargo build --release --locked -p flock-prover --example flock_cmp` (scratch harness `raw/apple_flock_cmp.rs` = the stage-1 harness plus `tmark` reset/dump), `-C target-cpu=native`, rustc 1.100.0-nightly (the track uses 1.97.0), same M1 Pro, BLAKE3 Merkle and Fiat-Shamir, `Blake3Setup::with_profile`, 2^18 compressions, medians of 7 timed proofs after one warm-up, CPU/wall checked.
Single thread (`RAYON_NUM_THREADS=1 FLOCK_NO_GPU_COMMIT=1 FLOCK_NO_GPU_METALLIB=1 FLOCK_NO_READY_PAUSE=1 FLOCK_NO_SEED_PIPE=1 FLOCK_NO_EPOOL_{RELAY,HOT,LINGER}=1 FLOCK_NO_EXTRA_WARMUP=1 FLOCK_NO_{PHASE,OPEN,HOT}_POOL(S)=1 FLOCK_NO_HOT_PROVE=1`; process CPU/wall 0.77 to 1.00, <= 1.00 in all stable sessions): `raw/run1.sh` / `apple_run2.sh`.

| configuration | Secure median (fastest) | Fast median (fastest) | proof Secure / Fast |
|---|---:|---:|---|
| **1 thread, no GPU** (session `b_1t`, stable) | **2.114 s (2.087)** | **2.360 s (2.120)** | 650,247 / 436,559 B |
| 1 thread, no GPU, earlier 2 sessions (`a18`, machine contended) | 2.125 s stable session; up to 5.7 s in the other | 2.61-3.50 s; up to 6.2 s | same |
| **6 performance threads, no GPU** | 0.402 s (0.389) | 0.489 s (0.380; first runs warm-up) | same |
| **default: 6 performance threads + Metal GPU** (the track's configuration on this machine) | 0.461 s (0.387) | **0.314 s (0.296)** | same |
| x86-track tree, same machine, 1 thread (stage 1) | 7.22 s median (5.78 fastest) | 6.99 s (5.33) | same |

The x86-track tree on this machine was also memory-starved (12.7 GB peak footprint, swap in use); the Apple tree peaks at 7.4 GB, so part of the old drift is gone. Runs inside the unstable sessions are 1.5x to 3x slower in a few proofs (other load on the shared machine); the single-thread fastest runs (2.08 / 2.12 s) agree across sessions and are the basis for the thresholds, the stable-session median the second basis.

Per-component breakdown, single thread, Secure, medians of 7 (`FLOCK_TMARK` marks, `step1c_parse.py`; Fast within noise) [M]:
- before the commit join (witness generation and setup): **0.131 s**
- commit join **1.218 s** = commit arm (encode + Merkle) **0.860 s** + round-1 AB projection arm **0.358 s** (these two run in parallel threads in the multi-thread case; in one thread they add)
- zero-check **0.553 s**; lincheck **0.119 s**; opening **0.097 s**; total 2.114 s.
x86-track tree for comparison: witness phase 0.986 s (generator + AB projection), commit 1.346, zero-check 2.297, lincheck 0.176, open 0.52. The Apple tree is 4.2x faster in the zero-check, 2.7x in the AB projection, 5x in the opening, 1.6x in commit, and its witness generator is 7x faster than the x86-tree phase. Mechanism not audited here: the notes name NEON fold cadence, the NTT-to-Merkle pipeline (`7d14581`), and the seed pipeline (`b631737`).

How this machine differs from the track's ranked machine: M1 Pro (8 cores = 6 performance + 2 efficiency, 14-core GPU, 16 GB) against M3 Max (14 cores = 10 performance + 4 efficiency, 36 GB, larger GPU); default threads 6 against 10; different microarchitecture generation. My default-GPU Fast result (0.314 s) is not comparable with the leader's 0.088 s (different machine, ranked-worker-only paths, pause and pipelining), and I do not extrapolate it.
Like-for-like rows: the Apple tree has the same `fast`, `slim` and `secure` Ligerito configs (`crates/flock-core/configs/ligerito/m32_*.toml`). The ranked benchmark runs `Blake3Setup::new` = the Fast profile (proof about 439 kB). Flock Secure (120-bit unique decoding) remains the like-for-like row for the unique-decoding target; both are shown.

## 3. What this does to the T44/T88 estimates (`step1c_estimate.py`) [E]

Method: take the measured Apple-tree Secure components above and apply the ratios measured against the x86-track tree in STEP1B and PROTO: zero-check 0.708 (basic path; 0.854 production-fallback), commit 0.874 (PROTO: measured level-0 commit 1.177 s vs Flock 1.346 s), bytes 0.688, dead-line skip 21/32 for the AB arm, my scalar generator 0.234 s, and the counted open-side rows of STEP1B (0.559 s T44, 0.498 s T88 at generic mul-add units). "Optimistic" scales the open side by the measured Apple/x86 Flock open ratio (0.186) and the generator by 0.688.

| T44, fastest-run basis | witness | AB arm | commit | zero-check | lincheck | open side | total | vs Secure 2.076 / Fast 2.120 |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| central | 0.234 | 0.235 | 0.752 | 0.392 | 0.082 | 0.559 | **2.253** | 1.085 / 1.063 |
| mixed (NEON generator) | 0.090 | 0.235 | 0.752 | 0.392 | 0.082 | 0.559 | 2.109 | 1.016 / 0.995 |
| optimistic | 0.090 | 0.235 | 0.752 | 0.392 | 0.082 | 0.104 | **1.655** | 0.797 / 0.781 |
| pessimistic | 0.234 | 0.358 | 0.752 | 0.472 | 0.119 | 0.559 | 2.494 | 1.201 / 1.177 |

T88: central 2.170 s (1.045 / 1.023), mixed 2.026 (0.976), optimistic 1.621 (0.781 / 0.764), pessimistic 2.411 (1.161). On the stable-session-median basis (Secure 2.114 s, Fast 2.360 s) the central rows are 1.07 / 0.95 (T44) and 1.03 / 0.92 (T88) against Secure / Fast. Fast's median is 12% above its fastest run in my sessions, so the Fast median ratio flatters Bizook.

What changed against STEP1B: the unit costs of the *shared* components fell by 2.5x to 5x, so the shared floor (witness + AB + zero-check + lincheck + commit of a Flock-shaped proof, 2.1 s in total) is now dominated by commit (0.86 s, 41%) and zero-check (0.55 s, 26%) instead of zero-check (43%). The tight-layout savings are therefore a smaller absolute amount (the lever, the dead-row skipping and the 0.688 byte ratio save about 0.5 s of 2.1 s) while Bizook's own rows (level-0 pads and salts, folds, sigma1 and masked-C kernels, later levels, about 0.56 s at the units I measured on the x86 tree) have not been re-measured against NEON kernels and are now 25% of the total. The estimate is therefore most sensitive to one unmeasured thing: whether Bizook's open-side kernels can be made as cheap per operation as the Apple tree's (central 0.559 s vs optimistic 0.104 s).

## 4. Consequences for the prototype

- `rust/bizook-pk` vendors the x86-track `flock-core`. Its zero-check (1.92 s on the tight witness) is 3.5x slower than the Apple tree's (about 0.39 s estimated). Any further measurement against the Apple baseline needs the vendored kernels replaced by the Apple tree's `flock-core` (NEON zero-check, pipelined NTT-to-Merkle commit, AB projection arm). Until that is done the prototype's measured kernels (witness 0.234 s, zero-check 1.92 s, commit 1.18 s) are not comparable with the new baseline; the mixed sum in `PROTO/PROGRESS.md` (4.0 s) is against the old baseline only.
- With the Apple baseline the 0.80x target is **not met by the central estimate and needs the optimistic assumptions** (kernels at Apple-tree efficiency across the board, NEON witness generator, a rewritten dead-line-skipping AB arm). Gap in the central case: 0.55 s (T44) to 0.51 s (T88). Per the standing stop rule I did not continue to the full zero-knowledge prover; see `PROTO/PROGRESS.md` ("Apple baseline" section) for the state and the precise restart list.
