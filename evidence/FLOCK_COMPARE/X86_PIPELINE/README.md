# Zook x86 pipeline rework: 0.196 s -> 0.158 s; top Flock 0.117 s (2026-11-29, third pass)

Status: **measured; the 50% target is not met.** Same machine (c7i.4xlarge), same session, 16 threads.

| | Top x86 Flock (`4e7f729f`) | Zook, previous build (X86_REASSESS) | Zook, this build |
|---|---|---|---|
| Prover time, median | 0.1166 s (20 trials, 5 warm-ups, official harness, pinned verifier; min 0.1149, max 0.1502) | 0.1975 / 0.1951 s (two sessions of 21 proofs) | **0.1585 / 0.1577 s** (two sessions of 21 proofs) |
| Throughput | 2,248,191 compressions/s (harness score) | about 1,335,000 /s | about 1,658,000 /s |
| Proof size | largest 439,087 B | 471,968 to 478,000 B | 472,240 to 477,552 B |
| Verifier time | 2.6 ms (measured in the first x86 session, not re-measured) | 3.8 to 3.9 ms | 3.9 ms |
| Security target | 100 bits, Johnson regime, no ZK | 100.78-bit sizing-model target, HVZK | unchanged (same profile, same proof bytes) |

Order of the Zook sessions: previous, this, this, previous (5 warm-ups + 21 measured proofs each, timed from a fresh input
seed to the published proof file). All 42 proofs per build verified. This build takes **19.7% / 19.2% less time** than the
previous one. Against Flock it is **1.36x slower** (the previous build in this session: 1.68x). The requested target, 1.5x Flock's
throughput, is about 0.0777 s; this build would need another 51% reduction.

Nothing about the protocol changed. With fixed inputs and fixed prover randomness this build writes the same 475,712 bytes
as the previous build (`logs/final-vector.log`, BLAKE3 `93b2a777...`, `cmp` against the previous build's file): same circuit
(canonical dummy quarter), same parameters (level-0 rate 2/3, 320 queries), same proof format, same verifier. No new security
claim: the 100.78-bit figure is the previous build's sizing-model target, and packed Zook still has no security proof.

Validation of the final binary: full-size `test` PASS (honest proof accepted by the factored and the dense verifier, every
tampering and every other statement rejected), `false` PASS (four false witnesses rejected), `sparse-test` PASS, fixed-vector
identity as above.

## What changed (all prover-side)

Measured one at a time on the way (medians of 7 proofs unless noted; each step verified and, where the transcript could be
affected, compared byte for byte with the reference proof):

| Step | Total |
|---|---|
| Previous build, rebuilt here | 0.1970 s |
| Level-0 commitment in two passes instead of four (pass 1 from memory) | 0.1823 s |
| Pass 1 moved into the witness generator | 0.1733 s |
| Zero-check passes skip the dummy quarter | 0.1636 s |
| Salt buffer no longer zero-filled before it is overwritten; smaller items | 0.157 to 0.158 s |

1. **Level-0 commitment, two passes over memory.** It was memory-bound: four sweeps over the 576 MiB codeword. Pass 1 now
   applies layers 1 to 8 on groups of 64 witness blocks per quarter that are closed under those layers, in cache, and
   publishes every row once with non-temporal stores. Pass 2 finishes each 2 MiB block depth-first (three fused four-layer
   steps) and hashes each 16 rows while they are in the first-level cache. Commitment 63.5 -> 48.5 ms.
2. **Pass 1 inside the witness generator.** The generator emits those groups directly (its z staging is the pass-1 staging),
   so the rows are transformed before they ever leave the cache. Witness stage 40.6 -> 53.2 ms, commitment 48.5 -> 28.5 ms.
   The pad and carried rows are drawn before the witness for this (they do not depend on it; same random stream).
3. **Dummy quarter skipped in the zero-check.** For an honestly generated witness the fourth quarter has A = z = 0 and the
   same public B in every block, so every sum of round one (AB and identity-C arms), round two and the rounds 3+4+5 pass gets
   zero from it. Those passes now stop at three quarters; the rounds 3+4+5 pass computes one chunk of the quarter and
   replicates its folded output, so later rounds see the same tables. Zero-check 47.7 -> 38.7 ms (round one 14.0 -> 11.0,
   round two 17.5 -> 12.4, rounds 3+4+5 13.3 -> 11.1). The dummy B and the dummy AB projection are no longer rewritten per
   proof. The false-witness path keeps the full passes (its dummy B depends on the pinned slots).
4. Smaller: the 18.9 MB salt buffer was zero-filled serially before being overwritten (2.2 -> 0.4 ms); the three
   sub-instance z-folds run side by side; the opening's second-level oracle is encoded and hashed in one pass structure; the
   dense layers of the opening's transposed transform go four per sweep.

Tree copy changes (`flock-tree.patch`, against pristine `4e7f729f`; includes the two earlier sessions' seams):
the fixed-register NTT kernel is dispatched at 32 lanes; a live-quarter setting (`ZOOK_LIVE_QUARTERS`) read by the four
zero-check pass drivers; an optional huge-page advice in the allocator (off by default). `tree-patches/*.py` are the three
scripts that made this session's edits. The Flock benchmark tree itself (`~/fcm`) was not modified.

## Where the 0.158 s goes

Final build, session medians: input generation 3.0 ms, randomness 0.4, witness + AB projection + commitment pass 1 49.7,
commitment pass 2 and trees 28.6, zero-check 37.5, z-fold 6.8, tail 2.6, opening 27.2, publication 0.2.

Witness stage split, measured by switching parts off (`logs/gen-diag*.log`, group order, pass 1 off): trace generation
12.4 ms, round-one AB projection 22.6 ms, non-temporal copy-out of z, a, b 7.8 ms. Those diagnostics predate step 3, which
removed about 3.6 ms of dummy-quarter writes from the 12.4 ms figure; in the final build, trace generation and commitment
pass 1 together are 19.3 ms by difference (49.7 - 22.6 - 7.8), not separately measured.

## Why this does not reach 0.078 s

Measured facts:
- The AB projection is the largest single item (16% of all CPU samples, about 22 ms). It costs 16 table applies per
  512-row window and every window of the tight circuit is dense. It is Flock's own kernel. (From reading Flock's source,
  not measured: its ranked path skips table applies for B bytes that are fixed ones in its layout; the tight circuit has no
  such bytes inside its carry windows.)
- The zero-check is memory-bound: 8 pinned threads take 51.4 ms where 16 take 47.8 ms. After the dummy skip it reads what
  the protocol needs once per pass.
- Two things that looked promising made no difference: the hand-written NTT kernel at 32 lanes (commitment unchanged while
  it was memory-bound), and transparent huge pages (2.97 GB confirmed huge, 175.1 against 173.5 ms).
- Flock's top entry already has the structure built here (generation fused with the first transform layers, one finishing
  pass with hashing); in the first x86 session it used about 1.9 CPU-seconds per proof, 16 threads busy throughout.

Estimate, not a measurement: the remaining identified items (partial windows 2, 29 and 30 in the AB projection, the
opening's serial pieces, a closed-form input source, Flock's round-one leaf layout) are worth roughly 1 to 3 ms each, about
0.145 s in total. Nothing identified gets below Flock's 0.117 s, let alone to 0.078 s, without a different protocol for the
first zero-check round or a different circuit trade-off.

## Scope of the comparison (unchanged)

Flock runs one fresh sandboxed worker per trial and is checked by the pinned challenge verifier; Zook runs its proofs in one
process and is checked by its own verifier. Zook's statement does not bind the challenge's inputs or digests. Both timers
start at a fresh seed and include publication. No challenge submission and no new AWS instance.

## Files and reproduction

- `src/`: sources as built at `/work/zx3/src` (container path; `qe2e_x86.rs` is the program). `src/run.sh`:
  `build | test | false | sparse-test | vector [file] | time [N]`. `run-paired.sh`: the four alternating sessions.
- `flock-tree.patch`, `tree-patches/`: see above. Server tree `~/zx3/tree`; measured binary `~/zx3/final-bin`
  (`machine-and-builds.txt` has the hashes).
- `logs/` (also `raw-logs.tar.gz`, because `*.log` is ignored by git): `paired-{A1,B1,B2,A2}.log`, `paired-console.log`,
  `final-flock.log`, `final-{test,false,sparse,vector}.log`, the diagnostics named above.
- Flock reference: `cd /work/fcm && BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh`.
- Switches (same binary): `ZC_COMMIT=old`, `ZC_P1_FUSED=0`, `ZC_P1_SB=4..7`, `ZC_LIVE3=0`, `ZC_L1_FUSED=0`,
  `ZC_BAS_FUSE=0`, `ZC_ZFOLD_SEQ=1`, `ZC_HUGE=1`; `ZC_GEN_DIAG` and `ZC_P1_MODE=9` are timing diagnostics that produce
  invalid proofs.
