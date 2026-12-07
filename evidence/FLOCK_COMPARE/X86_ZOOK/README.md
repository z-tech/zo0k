# Zook on x86 (c7i.4xlarge) against the top x86 Flock: port, optimization, measurement (2026-11-29)

Status: **measured, not at the requested target.** Zook proves 2^18 BLAKE3 compressions in a median
**0.2102 s**; the top leaderboard Flock takes **0.1162 s** on the same machine in the same session.
Zook is 1.81x slower. The requirement "Zook 50% faster" was read as "50% faster than top Flock"
(<= about 0.077 s); that is not met. The weaker reading (50% faster than the 0.490 s Zook had when
the requirement was given) is met: 0.2102 s is 2.33x faster.

Protocol, parameters, proof format and verifier are unchanged from the Apple end-to-end build
(Design Q, merged blinders, 19-bit grinding x 4). No new security claim is made here.

## Result (same session, back to back)

| | Top x86 Flock (`4e7f729f`) | Zook x86 (this directory) |
|---|---|---|
| Prover time, median | 0.1162 s (20 trials, 5 warm-ups, official harness, pinned verifier) | 0.2102 s (20 proofs, 3 warm-ups; min 0.2057, max 0.2161) |
| Timed span | private seed written -> proof file published | fresh seed -> proof file published (same input generator) |
| Throughput | 2,256,035 compressions/s | about 1,247,000 compressions/s |
| Proof size | largest 438,927 B | 427,376 to 431,104 B |
| Verifier time | 2.6 ms (0.4 parse + 2.2 verify; `Blake3Setup::verify` only) | 3.7 ms (factored verifier) |
| Security target | 100 bits, Johnson regime, 19-bit fold grinding at level 0 (`m32_fast.toml`) | 100 bits by Zook's own sizing script (historically reported 100.88); the implemented profile uses unique-decoding query counts at every level, with 4 x 19-bit proof of work |
| Zero knowledge | no | yes (HVZK masking) |
| Security status | Flock's own parameter analysis | sizing script only; packed Zook has no security proof (root README) |

Machine: AWS c7i.4xlarge (Xeon Platinum 8488C, 8 cores / 16 threads, 30 GiB), Amazon Linux 2023 host,
everything run inside an Ubuntu 24.04 container (the pinned Flock verifier needs glibc 2.39). Rust 1.97.0,
`--profile challenge`, `-C target-cpu=native`, 16 threads (`RAYON_NUM_THREADS=16`; the harness sets it for Flock;
Flock at 8 threads takes 153 ms).

Differences that remain between the two measurements: Flock runs one fresh sandboxed worker process per trial
(12 untimed proofs inside each worker before the timed one); Zook runs 3 untimed then 20 timed proofs in one
process. Flock's proof is checked by the pinned challenge verifier, Zook's by Zook's own verifier. Zook's
statement is its own (it does not bind the challenge's public inputs; see CURRENT_STATE.md).

Audit correction (November 29, follow-up): the hybrid list-decoding profile in the design notes was not implemented
in this benchmark's `qopen_params.rs` / `qverify_params.rs`. The earlier table incorrectly described later levels
as list-decoded. This correction does not change measured times, sizes, or the absence of a packed-protocol security proof.

## Steps (each: full-size `test` PASS; `false` PASS where the witness path changed; all timed proofs verified)

| Step | Median |
|---|---|
| First port (compat layer over the x86 tree, portable fallbacks) | 1.926 s |
| Parallel triple generation, 8x8-transpose stripe, AVX-512 salted leaves in the opening | 0.742 s |
| Fused strip NTT passes, closed-form lower quarter | 0.605 s |
| x86 tree's AVX-512 row-pair butterfly | 0.565 s |
| Parallel L0 fold, folded kernel, basis-combination layers | 0.490 s |
| One stacked m = 32 zero-check instead of three serialized m = 30 runs; block-major z-fold (no stripes) | 0.421 s |
| Allocator retains blocks >= 1 MiB; uninitialized Merkle/encode buffers; parallel LAY-DP, sparse layers, dense fold | 0.306 s |
| AVX-512 witness generator (8 triples per vector) fused with Flock's streaming round-one AB projection | 0.254 s |
| NTT on the x86 tree's fused four-layer row kernel | 0.242 s |
| Witness read in place by commitment and opening (no message copy) | 0.228 s |
| Leaf hashing inside the NTT's cache-resident stage, 16-way salt block | 0.222 s |
| Parallel salt stream; vector L0 fold (`fold16_banked`) and transposed butterflies (`add_scaled`); parallel Gram and kernel tables | 0.210 s |

The stacked zero-check: PROTOCOL_Q's zero-check is the zero-check of the three sub-instances stacked into one
instance of 2^32 slots whose fourth quarter is zero (the last two point coordinates select the sub-instance,
messages are the eq-weighted combinations, the last two rounds run over the sub-instance index). One run of
Flock's kernels at Flock's own shape therefore yields the protocol's messages; the transcript is the one the
lockstep hub produced, and the unchanged verifier accepts it (`src/zfront.rs`).

## Where the 0.210 s goes, and Flock's 0.116 s

Zook: witness + AB projection 42 ms, level-0 commitment 67 ms (transform + leaves 59), zero-check 53 ms,
z-fold 7 ms, opening 31 ms; about 2.9 CPU-seconds per proof at 14 of 16 threads busy.
Flock: witness + first NTT pass 31.5 ms, deep NTT + Merkle 32.9 ms, zero-check 40 ms, lincheck 4.7 ms,
opening 6.6 ms; about 1.9 CPU-seconds.

Per unit of work Flock's kernels are 1.5x to 2.5x cheaper (perf, same machine): NTT about 2.1 against 3.7 cycles
per butterfly; AB projection about 0.2 against 0.5 CPU-seconds; zero-check rounds about 0.5 against 0.85;
Merkle about 51 against 81 cycles per compression. Those kernels are specific to Flock's circuit layout and
64-lane shape (static-B row elision, the three-round "c3" pass, compact AB storage, plane-layout hashing).
The static-row elisions cannot simply be switched on for Zook: they assume the static B rows hold in every
block, which the zero quarter of the stacked instance violates once folding crosses sub-instances.

Estimate, not a measurement: with the same kernel quality Zook's smaller witness (3/4) and codeword (about 0.63)
would put it near 0.08 to 0.09 s, i.e. 25 to 30% faster than Flock, not 50%. Proof-size headroom (428 KB of
500 KB) buys little: 9 instead of 10 sixteenths at level 0 costs about +54 KB for about -10% of the commitment.

Not done: zero-quarter skipping inside the zero-check kernels (about 10 ms), 8 layers per memory pass in the
NTT, more of the opening, any parameter change.

## Files

- `src/`: the port as built on the server at `/work/zx` (container path; absolute `#[path]`/`include!` lines
  point there). `qe2e_x86.rs` (program; copy to `crates/flock-prover/examples/`), `qe2e_fe_x86.rs` (front end),
  `zfront.rs` (stacked zero-check), `zc.rs` (compat layer, NTT driver, leaf hashing), `q4_triple.rs` (witness
  generators, `fast8` is the AVX-512 one), `pk/` (opening and verifier modules), `flock_verify_time.rs`,
  `run.sh` (build / test / false / time).
- `flock-tree.patch`: `diff -ruN` of the Zook tree copy against pristine `Layr-Labs/flock-challenge-multi`
  `4e7f729f` (`crates/` only): public seams for NTT and slice kernels, `lincheck_circuit` made public, the
  recycling allocator retaining blocks >= 1 MiB, and the two example files. The Flock benchmark tree itself was
  never modified.
- `logs/`: `final-time.log` (20 proofs, per-stage medians), `final-test.log`, `final-false.log`,
  `final-flock.log` and `flock-score.json` (official harness, 5 + 20 trials).
- `tools/`: `membw.c` (memory bandwidth: about 90 GB/s read, 70 write, 155 non-temporal write),
  `wtime.py` (manual worker timing).

## Reproduce

Ubuntu 24.04 (container), Rust 1.97.0, bubblewrap. Pristine tree at `/work/fcm` (commit `4e7f729f`), a copy at
`/work/zxtree` with `flock-tree.patch` applied, `src/` at `/work/zx`.

    /work/zx/run.sh build && /work/zx/run.sh test && /work/zx/run.sh false
    Q_WARM=3 FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1 RAYON_NUM_THREADS=16 /work/zxtree/target/challenge/examples/qe2e_x86 time 20
    cd /work/fcm && BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh

`ZC_MATCHED=0` restores the old timed span (pre-generated inputs, no proof file); `ZC_PLAIN_WIT=1` the scalar
witness generator; `ZC_STAGE_CPU=1` prints per-stage CPU/wall.
