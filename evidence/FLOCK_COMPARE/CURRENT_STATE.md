# Flock / Zook: established results and remaining questions

Updated 2026-11-30. Read this before proposing more work or drafting claims.

## Established: local end-to-end speedup has been measured

On the user's M1 Pro, one effective thread, the merged-blinder build (A) measured
Zook at **1.803 s** versus ranked Flock at **2.189 s**, medians of undisturbed runs
in the same session: **17.6% less proving time**. Zook already used the tighter
four-in-three circuit and its privacy mechanisms. It is an implemented end-to-end
prover/verifier, not merely an estimated circuit optimization.

The session was not a fully controlled official benchmark. This build's proofs
were 440,496–445,232 bytes versus Flock's 436,559 bytes.

The later build (A+B), adding 19-bit grinding and fewer queries, produced smaller
proofs (426,576–430,912 bytes in the final timing attempt) and clean Zook runs at
approximately 1.89 s. Its simultaneous Flock runs were all disturbed, so there is
no clean paired ratio for that final build. This limitation does NOT erase the
earlier measured speedup. Do not combine the two builds into one measured row.

Source: [end-to-end notes](DESIGN_Q/e2e/NOTES.md), addenda of November 25–26 and
their linked raw logs.

## The three comparisons

1. Existing Flock: already benchmarked locally.
2. Flock with the tighter circuit integrated while retaining its proof backend:
   NOT built and benchmarked in the evidence reviewed for this conversation.
3. Zook with the tighter circuit and privacy mechanisms: ALREADY built and
   benchmarked locally. Do not propose this as missing work.

The missing #2 would help separate transferable circuit gains from protocol
differences. Its performance is unknown. Old predictions of parity are estimates.

## Current plan and article

The user selected AWS c7i.4xlarge (Sapphire Rapids, 16 vCPUs, 32 GiB).
On November 29 the user required a local three-way comparison first (normal Flock,
challenge-compatible compact-internal Flock, and existing Zook), before deciding
whether AWS is worthwhile. No AWS resources are authorized by this local task. This supersedes
the older Apple-only plan in BAR.md. AWS provides replication on different hardware
and an opportunity for a clean final-build comparison; it is not the first test of
whether the implemented Zook prover can be faster.

The user wants a concise Substack article (roughly 900–1,100 words) and 1–3 LinkedIn
posts. The longer temporary draft and its graphs use explicitly invented AWS data;
2.00 s versus 1.70 s is NOT measured evidence. Temporary assets are under
`/private/tmp/zook-article-draft-2026-11-29` and may not persist.

Useful article claim: the challenge fixes a construction; Zook changes the circuit
and protocol around reused Flock machinery, and has shown a local end-to-end gain.
Do not claim a globally optimal circuit or attribute the entire gain to one change.

## Transferability and challenge eligibility

The four-in-three arithmetization could in principle be integrated into Flock;
it is not exclusive to Zook. Integration must handle cross-block constraints.
Source: [design notes](DESIGN_Q/DESIGN_Q.md), 'Against a Flock that adopts the same packing'.

The challenge's pinned verifier reconstructs the ORIGINAL packed witness and
requires its commitment root and PCS parameters. A proof committing directly to
the tighter witness is therefore not eligible under that fixed verifier. Faster
implementation techniques preserving its expectations may be eligible. Research
comparison #2 and a challenge-compatible submission are distinct tasks.
Checked 2026-11-29: https://github.com/Layr-Labs/flock-challenge-multi#final-verification

### Selected route: compact internal representation, unchanged external proof

The user explicitly selected using the tighter representation INTERNALLY while
producing the original Flock proof. Do not confuse this with submitting a new
circuit plus an equivalence certificate, or with comparison #2's changed circuit.

On 2026-11-29 a [compatibility bridge](FLOCK_COMPAT/README.md) was implemented:
actual Design Q four-in-three witnesses reconstructed stock Flock `z/Az/Bz`
bit-for-bit on 320 compressions. At 256 compressions, the original Flock verifier
accepted and commitment/parameters/claims/proof bytes matched stock `prove_fast`.
The snapshot was `94eb4bef25079764297c564a76c7afe608c4634b`, tested on Apple Silicon.

This establishes concrete compatibility at the tested sizes, NOT a speedup or
official challenge acceptance. The first adapter expands full buffers; a useful
speedup still requires avoiding/fusing intermediate work while preserving the
original commitment and all proof checks. No AWS launch or submission was made.

## Security and statement boundaries

The ideal IOP core has a Lean theorem. The packed benchmark protocol, Fiat–Shamir /
Merkle compilation, and Rust refinement are not covered by it. Privacy mechanisms
enabled is not a completed end-to-end security proof. See the root README.

The current Zook benchmark does not bind public compression inputs/digests and does
not reproduce the challenge harness's exact-private-input binding. Preserve that
distinction without treating already completed performance work as nonexistent.

## Local three-way attempt, November 29

Restored Apple Flock `13f9c4b2` and the saved Design Q patches. Added
[FLOCK_COMPAT/local_bench.rs](FLOCK_COMPAT/local_bench.rs) and reproducible build/run
scripts. Compact generation is actual Rust NEON code and is inside the timer,
followed by replay, original Flock proving, and serialization.

All three paths produced verified proofs for **262,144 compressions**. The compact
bridge's original Flock proof was 436,488 serialized bytes (proof object only);
Zook's full wire proof was 428,416 bytes, with all self-checks passing. This extends
bridge correctness testing to ranked workload size, but does not establish official
challenge acceptance or full-size byte-for-byte equality to the stock proof.

**No valid performance ranking obtained.** The corrected stock timing sweep was
aborted: four measured runs ranged 19.41–39.14 s, with CPU/wall below 0.51 and roughly
one million minor faults each. Other Lean builds and browser CPU activity were
observed; they were not stopped. Single cold correctness runs took compact 12.18 s
and Zook 3.32 s, also disturbed. Do not quote these as a fair speed comparison or
mix them with the earlier clean measurements. Existing 17.6% local speedup remains
established for the earlier build. Next step: rerun the saved local three-way script
when competing builds/activity have settled. No AWS instance was launched.

Logs and method: [bridge README](FLOCK_COMPAT/README.md), `FLOCK_COMPAT/raw/`.

## Apple challenge acceptance tested: PASS (November 29)

The user corrected the focus to the Apple Silicon challenge. Tested the actual
checksum-pinned ARM verifier from `Layr-Labs/flock-challenge` at
`13f9c4b20f0b3c30338641ef2d5d1dd12d314560`, not a rebuilt library verifier.
A fresh isolated candidate changes only two permitted prover source files and
routes the unchanged worker through a portable correctness-first compact generator,
checked reconstruction, and the unchanged original proof backend.

**Two private-input trials at 256 compressions and two at 262,144 compressions
passed the pinned verifier with the challenge's worker sandbox enabled.** The judge
independently reconstructs the original witness commitment; this is stronger than
the earlier proof-only local verification. Largest full-size proof bundle:
438,095 bytes, below 500,000. Protected files are all byte-identical
to the pinned source. Evidence, candidate patch, source audit, logs and reproduction:
[FLOCK_COMPAT/README.md](FLOCK_COMPAT/README.md), `FLOCK_COMPAT/submission/`.

This establishes concrete compatibility with the pinned Apple challenge judge.
Do not keep describing Apple judge acceptance as untested. It does NOT establish
speedup, x86 judge acceptance, a full ranked 20+100-trial session, or publication.
Candidate built with installed Rust 1.100 nightly release profile; official Rust
1.97/challenge-profile build remains untested. Correctness-first portable candidate
is not the earlier NEON timing harness. Full-size smoke timings 36.15 and 43.04 s
are disturbed diagnostics, not evidence of a useful optimization. No submission
or AWS launch occurred. Next decision still depends on optimizing/measuring cost.

## Flock-only optimization investigation (November 29)

User narrowed the task to optimizing Flock alone. Two new permitted-source
candidates were implemented in isolated pristine Apple checkouts, built with the
actual Rust1.97 challenge profile and checked using the pinned ARM judge/sandbox.
Memory-fed z evaluator: 8/8 private full-size trials accepted plus two differential
tests. Four-lane bank fold + thread gate: 7/7 accepted plus eight-case scalar oracle.
Protected files were byte-identical. No AWS or external submission.

**No reproducible performance improvement established; do not submit either yet.**
Final medians: stock before 1.033s, z-memory 0.729s, bank4 0.702s, stock after 0.343s.
Stock-before had 20 machine warmups; later invocations zero extra machine warmups
(all workers retained mandatory fixed-seed warmup). Severe spread and drift prevent
a clean gain claim. The earlier preview's apparent 29% improvement did not hold up
against closing stock. Unmodified stock remains the recommendation, not a claim
of global optimality. Full evidence and patches: ../FLOCK_OPTIMIZE/RESULTS.txt.

Audit correction: the pinned harness clears worker environment. Previously exported
FLOCK_NO_* flags did not reach judged workers; acceptance results remain valid.
Future comparisons must preserve true stock orchestration and match warmup history.

## Matched Flock-only repeats completed (November 29)

Repeated stock,zmem,bank4,bank4,zmem,stock, every session with 5 private warmups
and 10 measured private trials, same pinned Rust1.97 challenge binaries and six
threads. All90 private full-size proofs accepted;20 measured trials per version.
Round medians: stock0.872845/0.901574s; zmem0.858480/0.819986s;
bank4 0.807961/0.967404s. Zmem lower in both rounds by1.65%/9.05%; bank4 changes
sign (+7.43% faster then7.30% slower). Zmem is the more promising candidate, but
no confident official-challenge speedup or statistical significance is claimed.

Critical diagnosis: CPU builds were paused but all sessions actively paged.
The pinned verifier is documented as built from reviewed de427ad44a3ebd2ea16dedaac0794bb79c30c19f;
that source retains10.5GiB pool capacity, versus ~6GiB worker prewarm capacity.
Combined allocation capacity exceeds this16GiB host before other buffers/apps.
Actual simultaneous residency is not measured; parent RSS observed~8.8GiB.
Verifier CPU runs outside timer after killing worker; retained parent memory
can remain during subsequent workers. The official36GiB machine has more headroom.
Do not keep suggesting that merely pausing builds resolves this local limitation.

Evidence: ../FLOCK_OPTIMIZE/repeat-20261129/RESULTS.txt, analysis.txt/json,
verifier-memory-note.txt, raw score/log/VM files. No external submission or AWS.

## Zook multithreading tested (November 29)

User explicitly requested returning to Zook for a multithread test. Made private
front-end pool size configurable in an isolated example (previously hardcoded1),
with matching global Rayon count. No protocol changes. Full262144 compressions,
CPU-only; two warmups+five measured per session. All35 proofs verified/selfchecked.
Clean medians:1 thread1.8449s;3 threads0.8174s;6 threads0.7105s and repeat0.7004s.
Initial1-thread session1.9879s was disturbed; retained separately. Stable six-thread
runs imply~2.6x speedup (~62% less time) versus clean single-thread rerun.
No fair multithreaded Flock comparison has been made; do not reuse historical18%
claim here. Source, reproduction and all logs: DESIGN_Q/e2e/multithread/RESULTS.txt.

## Matching Zook to stock Flock defaults (November 29, in progress)

User explicitly corrected the direction: preserve stock GPU/helper defaults and
bring Zook to those settings, rather than restricting both to CPU-only. Prepared
Rust1.97/challenge/native workers with six primary threads, exact challenge input
generation, fresh process and fixed warmup, seed-to-proof-capture timing. Local
diagnostic verification runs separately after timing to avoid retained-parent
memory. This is not pinned-judge scoring; Zook's statement remains its own.

Enabling all shared GPU paths exposed a real Zook integration bug: process-global
K-pass GPU outputs are overwritten across its three interleaved subinstances.
CPU configuration passes; K-only disabled passes full proof verification; C-fold,
R2 or K-premap individually disabled do not fix it. GPU witness-fold CPU oracle
passes. A targeted prefix-materialization fix is prepared and peer-reviewed;
Fullsize GPU-enabled proof verification now PASSES after the fix, including all six GPU witness-fold CPU-oracle checks across warmup and measured proof. No completed speed comparison claimed yet.
Evidence and reproduction: MATCHED_DEFAULTS/EXPERIMENTS.txt.

User requested a break: benchmark driver and worker stopped and absence confirmed.
The paired-defaults batch was interrupted after two discarded pairs and two
measured pairs; its saved proofs have NOT undergone deferred verification. Browser
CPU activity was observed. Treat these timings as incomplete diagnostics, not a
speedup result. Resume with a fresh quiet batch, keeping stock defaults intact.

## x86 leaderboard Flock measured on the user's c7i.4xlarge (November 29)

User-launched bench server (Xeon Platinum 8488C, 16 vCPU, 30 GiB; Amazon Linux 2023 host,
official harness run inside an Ubuntu 24.04 container because the pinned verifier needs
glibc 2.39). Tree: upstream `Layr-Labs/flock-challenge-multi` head `4e7f729f` (newest validated
submission, Nov 21, dcbd5b61). Rust 1.97.0, challenge profile, target-cpu=native, bwrap sandbox,
16 threads, official benchmark.sh. **Partial run, stopped by the user after 20 warm-ups + 22
measured trials, all verified by the pinned verifier**: measured median 0.1163 s
(min 0.1153, max 0.1220) = ~2.25M compressions/s, ~5.9x the README's 381,080/s stock baseline.
Not a full 100-trial ranked score. Whether 4e7f729f is the current x86 #1 was NOT confirmed
(live leaderboard unreachable; it is the newest promoted submission on main).
Security: Fast profile, 100-bit target, Johnson-regime analysis (m32_fast.toml), no ZK.
Flock verifier time and proof sizes for this run were not yet collected.
Zook x86 port: started (compat layer staged in ~/zx on the server), not built or measured.

### Zook x86 first port measured (November 29, same server)

Zook (Design Q e2e, merged blinders + 19-bit grinding) ported onto x86 tree 4e7f729f via a
compat layer (server ~/zx, ~/zxtree): x86 zerocheck identity-C route (fold8 capture), x86
z-fold, portable NTT range routine, AVX-512 blake3 salted leaves for level 0. No protocol change.
Full-size `test` PASS (honest verifies, all tamperings/other statements rejected).
`time 7` (2 warm, 16 threads, Rust 1.97 challenge profile, native): median **1.926 s**
(witness 1.193 [scalar generate_plain fallback], L0 commit 0.284, front 0.127, opening 0.274),
cpu/wall ~3.2; proofs 427,376-430,256 B; factored verifier 3.6 ms. Zook timer starts from
generated inputs (Flock's includes seed->inputs). ~16x slower than top Flock's 0.116 s.
Context: Apple 6-thread Zook 0.70 s vs top Apple-track Flock ~0.123 s (2.13M/s) — the 17.6%
win was single-thread only. Next: port witness generator (expected ~1.1 s saving), fused NTT,
AVX-512 opening leaves.

### Zook x86 low-hanging optimizations (November 29, same server)

Each step: full-size `test` PASS and `time 7` (2 warm, 16 threads) with all proofs verified.
1.926 s -> 0.742 s: parallel triple generation + 8x8-transpose lincheck stripe (checked vs naive),
  AVX-512 salted leaves + parallel parents in the opening.
-> 0.605 s: fused 5-layer strip NTT passes, upper-half message load fused into first pass,
  closed-form lower quarter (only sixteenths 6-7 read).
-> 0.565 s: x86 tree's AVX-512 VPCLMULQDQ row-pair butterfly (exposed as
  AdditiveNttF128::zook_butterfly in the Zook tree copy only).
-> **0.490 s**: parallel L0 witness fold, folded kernel, dense bas_combination layers.
Breakdown at 0.490: witness 0.073, msg assembly 0.040, L0 commit 0.119 (transform 0.060,
leaves+trees 0.054), front end 0.123 (zerocheck lockstep 0.058, z-fold 0.033, projection 0.029),
opening 0.127 (L1 encode 0.035, L1 kernel update 0.034, L1 fold 0.010). Proofs 427,392-428,992 B;
verifier 3.7 ms. Still ~4.2x top Flock's 0.116 s; Zook timer excludes seed->inputs.

### Zook x86 restructuring toward the Flock comparison (November 29, later; same server)

User requirement (2026-11-29): Zook must be 50% faster at the same proof size (< 500,000 B) and security provably > 100 bits;
circuit/parameters may change. Read as "50% faster than top Flock" (<= ~0.077 s vs 0.116 s); weaker reading (50% faster than the
0.490 s Zook of that moment, <= 0.327 s) passed on the way. NOT yet at the Flock target.
Flock reference details measured: harness sets RAYON_NUM_THREADS=16 (8 threads -> 153 ms, 16 -> 116 ms). Stage split at 116 ms:
witness+top NTT fused 31.5, deep NTT+Merkle 32.9, zerocheck 40, lincheck 4.7, opening 6.6 ms. Memory bandwidth of the box:
~90 GB/s read, ~70 regular write, ~155 non-temporal write.
Zook steps (each: full-size `test` PASS, `false` PASS where the witness path changed, `time 7` all proofs verified):
0.490 -> 0.421 s: ONE stacked m=32 zero-check instance instead of three serialized m=30 runs (PROTOCOL_Q's zero-check is the
  zero-check of the stacked instance: last two point coordinates select the sub-instance); same transcript, unchanged verifier;
  block-major z-fold (no stripes); parallel message copy.
-> 0.306 s: allocator retains blocks >= 1 MiB (Zook tree copy only), uninit Merkle/encode buffers, parallel LAY-DP, sparse basis
  layers, dense fold stage (page faults 53k -> ~300 per proof).
-> 0.254 s: AVX-512 witness generator (8 triples per vector, bit-for-bit self-check vs plain_triple) fused with Flock's streaming
  round-one AB projection and non-temporal output.
-> **0.242 s**: NTT rebuilt on the x86 tree's fused four-layer row kernel.
Breakdown at 0.242: witness+AB 42, message copy 10, L0 commit 76 (transform 48, leaves+trees 22), zero-check 54, z-fold 7,
opening 44 ms. Proofs 426,192-430,912 B; verifier 3.6 ms; parameters and protocol unchanged (security analysis unchanged).
Zook tree copy edits to Flock sources: public seams for the NTT butterfly kernels, `lincheck_circuit` pub, allocator retention.
Still 2.1x slower than top Flock (0.116 s). Zook timer still starts from generated inputs.

## x86 comparison measured: Zook 0.210 s vs top Flock 0.116 s (November 29, final of that session)

Completed measurement, same machine, same session, back to back (source: [X86_ZOOK/README.md](X86_ZOOK/README.md),
logs in `X86_ZOOK/logs/`):
- Top x86 Flock `4e7f729f`, official harness, 5 warm-ups + 20 trials, pinned verifier: median **0.1162 s**
  (2,256,035 compressions/s), largest proof 438,927 B, verifier 2.6 ms, 100-bit target, no ZK.
- Zook x86 port, 3 warm-ups + 20 proofs, timed from a fresh input seed (challenge input generator) to the published
  proof file: median **0.2102 s** (min 0.2057, max 0.2161), proofs 427,376-431,104 B, verifier 3.7 ms; full-size
  `test` and `false` PASS; protocol, parameters and verifier unchanged (100-bit target by Zook's own sizing script, HVZK).
Zook is 1.81x SLOWER than top Flock on x86 at 16 threads. Do not describe Zook as faster than Flock on x86 or in any
multithreaded setting; the 17.6% result remains a single-thread Apple measurement of an earlier build.
The user's requirement of this session ("MUST make Zook 50% faster ... proof under 500, security provably > 100 bits;
circuit and parameters may change") was read as 50% faster than top Flock (<= ~0.077 s): NOT met. Weaker reading
(50% faster than the 0.490 s Zook at that moment): met (2.33x faster; 9.2x faster than the first port's 1.926 s).
The user has not confirmed which reading was meant.
Why the gap remains (measured with perf on both): Flock's circuit-specific kernels cost 1.5-2.5x less per unit of work
(NTT 2.1 vs 3.7 cycles/butterfly, AB projection 0.2 vs 0.5 CPU-s, zero-check rounds 0.5 vs 0.85 CPU-s, Merkle 51 vs 81
cycles/compression). Estimate only: equal kernel quality would put Zook near 0.08-0.09 s (25-30% faster than Flock).
No parameter or circuit change was made; "security provably > 100 bits" is not established for packed Zook by any
artifact (sizing script only; see root README).
Server state: user's c7i.4xlarge left running with the container `bench`, trees `~/fcm` (pristine), `~/zxtree`
(patched copy), sources `~/zx`. Not done: zero-quarter skipping in the zero-check kernels, 8-layer NTT passes, more
opening work, any re-parameterization.
Side effect to remember: on the user's Mac, 6 uncommitted bench/example edits in `~/Documents/GitHub/flock-challenge-multi`
were overwritten by an agent mistake early in this session (checkout restored to `94eb4be`); Time Machine may have them.

## x86 follow-up: circuit/parameter improvement measured (November 29, completed)

The user explicitly requested connecting to the existing bench server and optimizing Zook for its multicore hardware,
and clarified that the target is relative to Flock, with code parameters and circuit shape open to change.
Working target remains 1.5x Flock throughput (about 0.0775 s at the recorded 0.1162 s Flock reference).
This authorizes benchmarks on the existing server; no new AWS resources or challenge submission were requested.
The earlier source and binary are preserved at server `~/zx-reassess/baseline-src` and `baseline-bin`.
Experimental sources/builds are isolated under `~/zx-reassess/` and local `X86_REASSESS/`.

Completed thread-count screen: 2 warmups + 7 measured proofs each, medians 8 threads 0.2342 s,
12 threads 0.2213 s, 16 threads 0.2145 s, 24 threads 0.2248 s; all proofs verified.
This supports retaining 16 threads, not a speedup claim over the earlier 0.2102 s session.
Witness buffers were measured 64-byte aligned: the proposed 16-byte streaming-store fallback is a no-op for these runs.

Documentation correction: the implemented Zook parameters use unique-decoding query counts at all levels;
the hybrid list-decoding design exists in notes, not in the benchmarked proof format. The earlier X86_ZOOK table's
later-level Johnson-regime description was incorrect and has been corrected. Security remains a sizing-model target,
not a packed-protocol security proof. No completed performance result is withdrawn by this correction.

Completed isolated candidate and alternating A/B/B/A comparison: each session has 5 warmups and 21 measured
proofs, 16 threads, fresh seed to published proof. Prior executable A: medians **0.2106 / 0.2097 s**.
New candidate B: **0.1973 / 0.1957 s**. All 42 measured proofs per build verified. Corresponding repeats
give **6.32% / 6.68% less proving time**. The mean of session medians is 0.21015 vs 0.19650 s (not a pooled
median). B proofs were **473,520–477,760 B**, versus A's 426,384–431,248 B. This uses more of the 500,000 B budget.

Flock `4e7f729f` was remeasured immediately afterwards using the official harness and pinned verifier:
5 warmups + 20 measured private trials, all accepted; median **0.115966721 s**, largest proof **438,543 B**.
Some Flock samples reached 0.1371 s; this is a partial 20-trial reference, not a full ranked 100-trial score.
Zook remains about **1.69x slower**. The roughly 0.077 s target is NOT met; another roughly 61% latency reduction
would be required from the new Zook build. The earlier 17.6% single-thread Apple result remains unchanged.

Changes: a satisfying dummy fourth quarter (A=C=0, B derived from each triple's pinned-one slot) with matching
verifier transpose and circuit-digest binding enables narrow canonical AB/c3/B7 kernels; checked compact residual
AB storage (464 MiB vs 512 MiB); L0 rate 0.6 -> 2/3 with queries 262 -> 320 and consistently retuned pads/W2;
sparse opening parallelism and vector lower-prefix transform. Privacy mechanisms remain enabled. This changes
both circuit and parameters and needs the matching verifier; it is not an unchanged-verifier optimization.

Full-size honest, dense/factored, tampering, false-witness and changed-statement checks PASS. Omitting the dummy
transpose or using the old circuit binding is rejected. Generic and compact implementations of the same new
circuit/profile produce byte-identical fixed-input/fixed-randomness 475,712 B proofs. Scalar differential oracles
also pass. Eight-layer NTT tiles tested slower (212–221 ms in their screen) and remain disabled. Do not propose
the exact tested tile implementation as unmeasured. No general impossibility result for other NTT kernels follows.

The retained independent sizing model gives the new profile a **100.7847-bit target**, about 475,412 B expected
and 496,192 B maximum in its serializer model. These are modeled quantities, not a cryptographic security proof
or a measured worst-case guarantee. Packed-protocol, compilation and refinement proof gaps remain. Zook still
does not bind the challenge's exact private inputs/digests; its persistent-process timing and own verifier differ
from Flock's sandboxed fresh-worker harness. No challenge submission was made.

Evidence, selected sources, full archived logs, model and reproduction: [X86_REASSESS/RESULTS.txt](X86_REASSESS/RESULTS.txt),
[summary](X86_REASSESS/final-summary.json), [reproduce script](X86_REASSESS/reproduce.sh).
Selected source is `X86_REASSESS/compact-rate-src/`; server binary is
`~/zx-reassess/tree/target/challenge/examples/qe2e_rate_compact`. Original `~/zx` sources and original executable
remain intact. Server left running and idle; no benchmark, compiler or proof worker remains active.
Exact larger opportunities still unimplemented: specialized 32-lane commitment/witness-first-pass fusion and
skipping physical dummy-quarter work while handling its B contribution analytically. Parameter/thread tuning
alone has not established a route to 1.5x Flock throughput.

## x86 pipeline rework measured: Zook 0.158 s vs top Flock 0.117 s (November 29, third pass, completed)

The user asked whether the 50%-faster-than-Flock target (about 0.0777 s) can be reached from the 0.196 s build above.
Result: **no; measured 0.1585 / 0.1577 s** (two sessions of 21 proofs, 5 warm-ups each, fresh seed to published proof,
16 threads), alternated with the previous build at **0.1975 / 0.1951 s**: 19.7% / 19.2% less time. All 42 proofs per
build verified; proofs 472,240-477,552 B; verifier 3.9 ms. Flock `4e7f729f` remeasured right after with the official
harness and pinned verifier (5 warm-ups + 20 trials): median **0.116602 s**, largest proof 439,087 B. Zook is now
**1.36x slower** than top Flock (was 1.68x in this session). The 1.5x-throughput target is NOT met; another 51% latency
reduction would be needed. Source: [X86_PIPELINE/README.md](X86_PIPELINE/README.md), logs in `X86_PIPELINE/logs/`
(archived in `raw-logs.tar.gz`).

Protocol, circuit, parameters, proof format and verifier are those of the X86_REASSESS build: with fixed inputs and fixed
prover randomness both builds write the same 475,712 bytes. Security status unchanged (100.78-bit sizing-model target,
HVZK, no packed-protocol proof). Full-size `test`, `false`, `sparse-test` PASS on the measured binary.

Changes (prover-side only): level-0 commitment in two memory passes with the first one inside the witness generator
(commitment 63.5 -> 28.5 ms, witness stage 40.6 -> 49.7 ms); the big zero-check passes skip the uniform dummy quarter
(47.7 -> 37.5 ms); salt buffer zero-fill removed; smaller opening items. Tree-copy edits: 32-lane dispatch of Flock's
fixed-register NTT kernel, a live-quarter setting read by four zero-check pass drivers, optional huge-page advice.

Completed negative results, do not re-propose as untested: transparent huge pages for Zook's buffers (2.97 GB confirmed
huge, no gain); the hand-written NTT kernel at 32 lanes on its own (no change while the commitment was memory-bound);
prefetch hints in commitment pass 2; larger inverse-table image counts for the AB projection.

Measured cost structure of the final build: round-one AB projection 22.6 ms (16% of all CPU samples; 16 table applies per
512-row window, every window dense), z/a/b copy-out 7.8 ms, trace generation plus commitment pass 1 19.3 ms (by difference,
not separately measured), pass 2 and trees 28.6 ms, zero-check 37.5 ms (round one 11.0, round two 12.4, rounds 3-5 11.1),
z-fold 6.8 ms, tail 2.6 ms, opening 27.2 ms, input generation 3.0 ms.
Estimate only: remaining identified items (partial AB windows 2/29/30, opening serial pieces, closed-form inputs, Flock's
round-one leaf layout) total roughly 10 ms, about 0.145 s. Nothing identified reaches Flock's 0.117 s with this protocol
and circuit; do not describe 0.078 s as an engineering backlog item.

Server state: instance left running and idle; this session's work is under `~/zx3` (sources `src`, tree copy `tree`,
measured binary `final-bin`); `~/zx`, `~/zxtree`, `~/zx-reassess`, `~/fcm` untouched. No challenge submission, no new
AWS resources.


## x86 fourth pass: 1.9% improvement; target still unmet (November 30, completed)

The user supplied the new address `ec2-3-121-211-105.eu-central-1.compute.amazonaws.com`
and explicitly requested continuing optimization against Fable's latest build, including
circuit/parameter changes. The address matched the previously trusted SSH host key.
The server had rebooted; the existing Docker container was restarted. No new instance
or challenge submission. New work is isolated in `~/zx4`; prior sources/binaries preserved.

**Selected candidate: 0.1837 / 0.1832 s versus unchanged Fable 0.1872 / 0.1869 s**, in
A/B/B/A sessions with five warmups and 31 measured proofs each, 16 threads, fresh seed
through proof-file publication. All 124 measured proofs verified. Corresponding reductions
are 1.87% / 1.98%; mean session medians 0.18345 versus 0.18705 s (not pooled medians).
Candidate proofs 471,904–478,128 B; verifier medians 4.2 / 4.3 ms.

**The previous 0.1585 / 0.1577 s result remains established.** Both unchanged references
were slower after the reboot: Fable initially 0.1867 s, Flock official harness 0.142059225 s
(five warmups, 20 measured trials, pinned verifier accepted all; largest proof 438,927 B).
Cause of the host-wide difference is unassigned. Do not compare the new build directly
with old 0.158 s, call this a code regression, or turn normalization into a measured result.
Fresh Flock was run earlier in the same session, not interleaved with the final Zook runs.
Zook remains 1.29x slower than current Flock. The corresponding 1.5x-throughput target is
0.09470615 s, another 48.4% reduction. The historical 0.0777 s target is also unmet.

Selected changes: closed-form inputs generated inside witness batches (no separate 28 MiB
input vector); guarded fixed-zero-A pruning in projection windows 2/29 with original
field weights. Full input sequences and full proofs match materialization. No circuit,
parameter, transcript, proof-format, verifier or privacy change. The fixed 475,712-byte
proof matches Fable exactly. The 100.7847-bit model target remains unproved for the packed
protocol; input/digest binding and harness distinctions remain as previously documented.

Completed new experiments: direct 11-stage projection was much slower; batched affine
GFNI slower; 27-GFNI Karatsuba variants and an exact factored-Gram opening showed no clear
end-to-end gain and remain disabled. All these implementations passed scalar/linear-map
oracles and fixed-proof equality. All eight opening switch combinations matched. This is
negative experimental evidence, not a theorem that the incumbent projection cost is inherent.
This pass's earlier candidate screen at 8/12/16 threads again favored 16; it is not an untested tuning idea.

KS5/6/7 synthetic dense projection screen: 4.9140 /6.1954 /24.9012 ms for 64 MiB per arm,
16 threads, nine measurements, all scalar/direct-NTT/production-KS6 oracles passed.
KS7's tested kernel is rejected; its larger skip does not halve packed reads or AB storage.
KS5's stage gain is not a whole-prover gain; its full adapter remains unbuilt. Retained
parameter models fit both below the modeled 500 KB cap, with no new security proof.

A concrete 32-bit carry-aligned circuit fits the current body but only saves an estimated
18–25% of projection lookups before extra work, without reducing commitment size. Even
deleting both 22.6 ms projection and 37.5 ms zerocheck from the saved 0.158 s budget leaves
about 98 ms. A front-only redesign cannot meet 78 ms; commitment/opening must improve too.
The reviewed naive GKR/lookup replacements fail proof-size or auxiliary-memory budgets;
no complete costed design reaching the target has been established.

Final selected binary passes full honest/dense/factored/tamper/changed-statement checks,
four false witnesses, sparse-map checks, 1,606 partial-projection differential cases,
opening factor/byte-map oracles and input-source equivalence. Evidence and reproduction:
[X86_REDESIGN/README.md](X86_REDESIGN/README.md), [summary](X86_REDESIGN/summary.json),
[circuit assessment](X86_REDESIGN/circuit-assessment.txt). Selected source is
`X86_REDESIGN/src`, binary `~/zx4/final-bin`, runner `~/zx4/src/run.sh`; experiments are
retained but disabled. No commit or publication. Server left running and idle.

### Literature lead identified after the third pass (November 30; NOT measured, no decision taken)

The first zero-check round (AB projection plus round one, about 34 of 158 ms) is the cost that the paper "Speeding up
Sumcheck using Algebraic Geometry" (Dalal, Bünz, Hemo, Rothblum, ePrint 2026/2494, October 2026) replaces: a
binary-preserving multiplication code ("AG skip", 64-bit messages, 222-bit binary product message, 158-bit suffix) instead
of the Reed-Solomon skip. Paper's own numbers, inside the research Flock on an M4 Max, 2^32 constraints: skip round
102.9 -> 43.6 ms, whole zero-check 162.8 -> 98.5 ms. It changes the first-round message and the verifier, so the challenge's
Flock (pinned verifier) cannot use it and Zook could. Open questions before any claim: the paper's baseline skip round is
several times slower than the challenge-tuned one measured here, and the AG suffix is about 2.5 bits per constraint against
1 bit per constraint for Flock's packed Reed-Solomon message, so the effect on this memory-bound x86 pipeline is unknown.
Exact missing experiment: an x86 kernel microbenchmark of the AG product message plus its weighted fold against the current
22.6 ms projection and round-one AB arm. Concurrent alternative cited there: Soukhanov's RMFE-skip.
Also noted, not read in full: BinarySpartan (ePrint 2026/1656; Spartan + Ligerito, unique decoding), the Flock paper
(ePrint 2026/1329; its 100-bit Johnson-regime parameters are stated as unconditional).

### Prioritized research backlog (November 30; proposed, no new measurements)

At the user's request, a ranked task list with concrete first deliverables and rejection/adoption criteria is saved in
[X86_REDESIGN/PRIORITIES.txt](X86_REDESIGN/PRIORITIES.txt). First tracks: a complete AG-skip replacement screen (with
RMFE operation counts), a hiding opening design, and a Johnson-regime query/proof-budget audit. No implementation
has been selected by this planning step, and no benchmark was run to prepare the list.

Refinements from source review: AG's 158-bit suffix per 64-bit block describes intermediate binary product data;
the weighted first message has 158 GF(2^128) elements before masking/framing. The relevant performance boundary
includes projection and the first-round work, historically about 33.6 ms, with all adapters and displaced work.
The [authors' paper](https://raw.githubusercontent.com/succinctlabs/AG-skip-Verification-Certificate/main/F2_human_audit/paper.pdf)
warns that the simple bit-count comparison omits Flock's two-layer packing. Its certificate's 116-bit distance bound
does not establish the entire packed Zook protocol's soundness or privacy.

Later-round symbolic lookahead and the fused R3-5 packed-source pass already exist. The precise untested question is
whether retaining or recomputing information across the R2-to-R345 challenge boundary costs less than the remaining
reread; generic pass fusion is not an untouched opportunity. For the hiding-opening reading track, Flock itself cites
[VEIL](https://eprint.iacr.org/2026/683) and [ZK IOPPs for constrained interleaved codes](https://eprint.iacr.org/2026/391).
Their abstracts were checked; full concrete applicability to this packed binary construction remains unestablished.
The 110-115 ms and 30 KB suggestions remain scenarios/estimates, not measured gains. Historical and latest-session
baselines remain separately recorded above.

### Review notes on the backlog (Fable, November 30; corrections and opinions, no new measurements)

Correction of fact: ePrint 2026/391, "Zero-Knowledge IOPPs for Constrained Interleaved Codes" (Chiesa, Fenzi, Weissenberg),
is the Zook paper itself, not outside literature (`Review/R1CS.lean` takes its R1CS from that paper's Def. 11.2). Per the
user, its current revision (2026-11-16) covers every field including characteristic 2 and has list decoding. The opening
benchmarked here is this repository's instantiation of that construction; the root README's verified claim is its
characteristic-two, unique-decoding instantiation. Do not write that Zook's zero knowledge needs char(F) != 2: that
described the February version and is retired. No local copy of the paper remains in the repository.

Consequences for [X86_REDESIGN/PRIORITIES.txt](X86_REDESIGN/PRIORITIES.txt), offered as review, not as decisions:
- Task 2 ("hiding Flock-style opening"): VEIL is outside literature; 2026/391 is not. The missing first step is an
  item-by-item attribution of the 27.2 ms opening against Flock's 6.6 ms (masking, query counts, level structure, folds
  Flock reuses from earlier passes, implementation). Replacing the opening by a different IOPP leaves the construction the
  Lean capstone verifies; that is a user decision, not an engineering step.
- Task 3 (Johnson-regime queries): start from the Zook paper's own list-decoding statements. The machine-checked capstone
  is the unique-decoding instantiation, and whether the packed profile may use list decoding was left open by the user on
  2026-11-25. The audit needs that scope decision.
- Before any new screen: the unexplained post-reboot slowdown (Fable build 0.158 -> 0.187 s, Flock 0.1166 -> 0.1421 s;
  witness stage +28%, zero-check +21%, commitment +11%, opening +13%) is larger than the effects being screened.
- AG skip, unmeasured count (Fable): a stored suffix would be about 0.9 GB against today's 0.365 GB table, so a drop-in
  with a stored table may gain little; computing the product message in round one directly from packed a and b, with all
  seven fixed coordinates chosen so the weights are C*gamma^j in the field's own basis (packing 128 words of binary suffix
  bits is then a reinterpretation), is the variant worth screening. Rough count for that variant: 10-15 ms of the 33.6 ms.
- The earlier 110-115 ms scenario assumed Flock's non-hiding opening time. Staying inside Zook's opening, the comparable
  scenario is roughly 125-135 ms on the November 29 scale. Neither is a forecast; neither reaches the target.


### Parameter sweep of the sizing model and the work order for the backlog (Fable, November 30; arithmetic, no benchmark)

Model arithmetic, not a measurement and not a security proof: [X86_TASKS/B1-sweep.md](X86_TASKS/B1-sweep.md) sweeps the
retained sizing model (functions unchanged) over lane counts 8 to 128, level-0 domains of 7 to 12 sixteenths, later-level
domains and 17 to 22 grinding bits, 990 combinations ([X86_TASKS/src/sweep.py](X86_TASKS/src/sweep.py)). Result: no swept
profile makes the prover encode less data and keeps the modeled maximum proof under 500,000 B at 19 or 20 grinding bits.
Today's profile has 3,808 B of room (496,192 B). Level-0 rate 3/4 at 32 lanes is 593,328 B (561,552 B in the best swept
case); at 16 lanes it fits with 20-bit grinding (498,768 B) but doubles level 1, 42.53 M encoded cells in total against
42.24 M today. Halving the level-1 domain fits only with 22-bit grinding. Measured input to the trade: 188 logged 19-bit
grinding rounds average 0.48 ms, about 1.9 ms per proof; the doubling per bit is an estimate. Conclusion: within this
model the proof-size cap binds, and a parameter gain needs proof bytes freed by a change to the security argument (another
decoding regime, a different opening, or shorter digests, none of which is modeled or proposed here).

Work order for a smaller model: [X86_TASKS/PROMPT.md](X86_TASKS/PROMPT.md). Stage A (T0 to T5) measures, counts and builds
stand-alone screens for backlog tasks 1 to 5. Stage B allows circuit or parameter changes only when the sizing model can
check them and no new soundness or zero-knowledge argument is needed. Nothing in it has been run yet.

## X86_TASKS work order run (November 30, same session; Zook zx5 = zx4 build; notes in [X86_TASKS/](X86_TASKS/STATUS.md))

- **T0 host** ([T0-host.md](X86_TASKS/T0-host.md)): cause of the post-restart slowdown not found. Measured now: Zook zx5
  0.1847 s, zx3 0.1866 s (all proofs verified), Flock 0.143072 s (20/20 verified, largest 439,023 B); memory bandwidth
  unchanged (96/71/157 GB/s), steal 0, clock under load 2.7-3.25 GHz (no November 29 reading to compare).
- **T1 AG skip** ([T1-ag-skip.md](X86_TASKS/T1-ag-skip.md)): stage screen PASSES the 10 ms filter. A GFNI kernel computing the
  158-coordinate AG suffix and its weighted sum over 50.3 M word pairs takes 25.6-26.6 ms (16 threads) against a same-session
  control of 38.6-39.0 ms (AB projection 31.6-32.1 + 9/16 of round-one AB 12.3): saving 12.4-13.0 ms. Equal to a bit-by-bit
  reference on 4,096 groups. Suffix only: eq-weight structure, later-round folds, C arm, masks, verifier and security not
  included; not integrated (protocol change, owner's decision). First byte-table kernel: 99.5 ms.
- **AG Step 0** ([X86_FULL/AG_STEP0.md](X86_FULL/AG_STEP0.md), November 30): code constants (generated from the certificate,
  commit 84f045a0), point sampler, `psi`/`phi` evaluators in `~/zx6-ag/src/ag_code.rs`; all oracles PASS (product rule over
  F2 and F128 at 64 sampled points, direct base evaluator, reference sampler replay). Measured single thread: sampler 8.2 us,
  psi 26.3 us, phi 2.4 us (median of 1000), below the design's 0.1-0.3 ms estimate. Not integrated into the prover.
- **T2 opening** ([T2-opening.md](X86_TASKS/T2-opening.md)): Zook 29.8 ms vs Flock 15.1 ms (instrumented worker, 39 proofs);
  the gap is ~15 ms, not 20.6. Zook: whole level-0 message 9.4, query answers + kernel updates 8.8, level-1 oracle 6.6 ms;
  Zook's level-1 oracle has 4.19 M cells vs Flock's largest later oracle 2.10 M.
- **T3 queries** ([T3-queries.md](X86_TASKS/T3-queries.md)): arithmetic what-if, no theorem matched. At rate 2/3,
  sqrt(rate)+0.02 needs 327 level-0 queries (model 320) and exceeds the cap; eta 0 gives 288 (max 469,056 B).
- **T4 reread** ([T4-reread.md](X86_TASKS/T4-reread.md)): rejected by count (keeping costs 32 B per word vs an 8 B reread).
- **T5** ([T5-small.md](X86_TASKS/T5-small.md)): KS5 ≤ 6.6 ms, carry-aligned ≤ 5.7-8.0 ms before added work; parked.
- **Stage B**: no qualifying parameter change ([B1-sweep.md](X86_TASKS/B1-sweep.md) plus grinding cost); B2 not run.

### Opening design note (November 30; design only, no benchmark, no code change)

[X86_FULL/OPENING_DESIGN.md](X86_FULL/OPENING_DESIGN.md) maps the opening and attributes T2's measured 29.8 ms:
privacy machinery ~0.5 ms and ~40 KB of the modeled 496 KB (estimate/model), parameters forced by the byte cap
under UD ~5-6 ms, implementation ~4-7 ms (estimates). Code findings (not timed): a serial 786,758-cell `kp` add in
the L1 kernel update; wide transposed-transform layers never take the fused path (queries cover 9/16 of the
ambient space). Same-construction, byte-identical items S1-S6 estimated 3-7 ms (S1, the L0 fold/kernel overlap, measured
concurrently at -0.6 ms, IDEA_LOG 3a). Best alternative: Zook's own IOPP
with Johnson-regime queries at levels >= 1 plus L1 domain 2^17 (model: max 458,080 B, L1 2.10 M cells,
~3.5-4.5 ms estimated); needs the owner's list-decoding decision. VEIL-style and Binius64 mask-codeword
openings rejected by count. ePrint PDFs (2026/391, 683, 1656, 2025/1187) returned 403; not read in full.

## List-decoding query bounds derived (November 30, modeled bound, not a proof)

Source revision of the Zook paper is in hand: the user's local copy `~/Desktop/2026-391.pdf` (PDF dated 2026-11-16,
matching the ePrint abstract page's revision date; the ePrint PDF endpoint answers 403 to automated clients).
[X86_FULL/LIST_DECODING.md](X86_FULL/LIST_DECODING.md) and `X86_FULL/ld_model.py` (extends model.py; all-UD rows
reproduce it exactly) use Zook Thms 8.1/9.12/10.2/12.2, Lemmas 9.1/9.4/9.11, BCHKS25 Thm 4.6 (ECCC TR25-169) and the
Johnson list bound. Modeled results: level 0 gains nothing at rate 2/3; list-decoded later levels need OOD samples
(t_ood 2), r_ood >= t_ood pads and up to 19-bit fold grinding, and give 320/77/78/70 queries with max 442,568 B
(today 496,192 B) at today's shape; with list decoding the halved level-1/2 domains (later cells 4.49 M -> 2.26 M) fit
at 19-bit query grinding (497,016 B printed constant; 486,648 B with Flock's m reading). 32 lanes at 8/16 stays over
the cap. Composition steps for the packed implementation (W2, front end, fold grinding, sum ledger) are ours and
unproved; no implementation change or measurement was made. Whether to adopt list decoding is the owner's decision.

### AG skip integrated end to end (November 30, X86_FULL; experimental, security argued not proved)
Measured, same session, paired A/B/B/A (5 warm-ups + 21 proofs each, all proofs verified): RS build `~/zx6` 0.1823 / 0.1818 s,
AG build `~/zx6-ag` 0.1710 / 0.1715 s (-10.8 ms, -5.9%); proofs <= 479,264 B; verifier 4.4 ms. Full-size `test`, `false` and
`sparse-test` PASS. The round-one message grows to 158 masked cells (proof +1,504 B). Round error per the AG certificate < 2^-116
(certificate not re-run); C embedding, masking and the ledger for K0+3 are argued, not proved. Details:
[X86_FULL/IDEA_LOG.md](X86_FULL/IDEA_LOG.md), [X86_FULL/AG_DESIGN.md](X86_FULL/AG_DESIGN.md). Today's Flock: 0.1431 s; target 0.0954 s: not met.

## Subfield-twiddle (Cantor) encoding domain: measured, rejected (November 30, X86_FULL)

[X86_FULL/NTT_DOMAIN.md](X86_FULL/NTT_DOMAIN.md) tests STRUCTURAL.md's S3 proposal on the server (`~/zx6-ntt`).

- **Correctness.** A Cantor basis β_0..β_20 ⊂ GF(2^32) gives twiddles in GF(2^8), GF(2^16) and GF(2^32) for layers
  1-7, 8-15 and 16-20. The planar GFNI encode matches a scalar reference on all 1,179,648 committed rows.
- **Per butterfly [M].** L1-resident: GF(2^8) is 3.7× faster than the clmul kernel, GF(2^16) 2.0×, GF(2^32) 1.0-1.2×.
  At the 128 KiB working set the planar kernels hit the XOR-only data-movement floor (1.1-1.4×).
- **16-thread stage screen, pass 1 + pass 2 without hashing [M].** Production 48.4 / 48.7 ms. Planar with the
  GHASH→tower conversion 49.0 / 50.6 ms: no gain, because the conversion alone costs 10-11 ms. Planar with input
  already in tower form 39.2 / 40.2 ms, saving 8.6-9.2 ms; that needs a witness packing-basis change and is under the
  10 ms bar.
- STRUCTURAL's 15-30 ms estimate is superseded. Not integrated.


### DQ-tail measured (November 30, X86_FULL; same protocol, byte-identical proofs)
`~/zx6-dq` removes the rounds 3-5 pass's 62 MB copy of the dummy quarter, and level 1 skips 127 of its 512
quarter chunks. Fixed-vector proof: identical to `zx4/final.proof`. `test`, `false` and `sparse-test`: PASS.
Full-size differential oracle (`ZOOK_DQ_CHECK`): OK.

Measured, same session, 3 A/B/B/A sessions:
- zero-check "rounds 3+ tail" 16.64 -> 15.39 ms (-1.25 ms; n26 -0.87, n23 -0.39);
- end to end about -0.8 ms in the stable session, at the noise floor.

Default is now on (`ZOOK_DQ_TAIL=0` turns it off). Source: [X86_FULL/DUMMY_TAIL.md](X86_FULL/DUMMY_TAIL.md).

### Best combined build, fresh same-session comparison (November 30, X86_FULL; experimental)
Measured in one session (Flock official harness before and after; Zook A/B/B/A, 5 warm-ups + 21 proofs each, all verified):
Flock 0.142700 / 0.142798 s (20/20 verified each, largest proof 439,535 B). Accepted Zook baseline `~/zx4` 0.1846 / 0.1843 s
(proofs <= 477,600 B, verifier 4.3 ms). Best Zook `~/zx6-ag` = AG skip + opening overlap + parallel kernel add + dummy-tail:
0.1701 / 0.1696 s (-14.6 ms, -7.9%; proofs <= 479,760 B, verifier 4.4-4.5 ms). Zook is 1.19x slower than Flock; the session
target Flock/1.5 = 0.0952 s is NOT met (needs about -44% more); historical 0.0777 s also not met. Security: 100.78-bit sizing
model (unchanged for the AG profile, model only); AG round error < 2^-116 per its certificate (not re-run); AG masking and C
embedding argued, not proved; Lean capstone does not cover the packed front end. Logs: [X86_FULL/logs/final/](X86_FULL/logs/final/).

### Host diagnostic authorization (November 30; user decision, no new measurement)

The user explicitly stated that the worker is allowed to stop/start the benchmark instance. This supersedes the earlier
stop/start prohibition and resolves that authorization blocker in X86_FULL. Coordinate with the active worker, finish or
checkpoint its jobs, preserve sources/results, and record the instance ID before stopping; the public address may change.
Remeasure both unchanged Zook and Flock after restart. A common host speedup does not itself improve their ratio.
No stop/start was performed in the turn recording this authorization; new instances, resize and termination are not
authorized by this decision. CONTINUE_ALL.txt, X86_FULL/CHECKPOINT.md and IDEA_LOG.md have been updated accordingly.

### Additional ideas after integrated AG (November 30; source review/model only)

[X86_FULL/NEXT_IDEAS.txt](X86_FULL/NEXT_IDEAS.txt) records newly identified tests: specialize the fixed AG map and
accumulation; justify 28-byte Merkle digests and use the saved proof bytes for a smaller UD L1; jointly retune lanes,
later domains and finer L0 fractions; re-cost A/B regeneration after AG changed the pass schedule; and cost a nonbinary
sparse-sketch code rather than reopening the rejected binary XOR-code profile. No server experiment was run for this review.

Reproducible model arithmetic ([script](X86_FULL/src/proposed_hash_budget.py), [output](X86_FULL/src/proposed_hash_budget.json)):
AG with only L1 halved is 517,856 B maximum at 32-byte digests, or **489,884 B at 28 bytes**, removing 2,097,152 L1 cells
without new LD fold grinding. The reported model bits exclude the changed hash/commitment obligation. A consistent
shortened-node construction needs justification; truncating serialized paths alone is invalid. Joint 16-lane/LD and
35/64-domain candidates are detailed in NEXT_IDEAS; their cell/byte savings are not wall-time measurements.

### List-decoding opening profile implemented and measured (November 30, X86_FULL; modeled security, not proved)
`~/zx6-ld` = `~/zx6-ag` plus Johnson-regime levels 1-3 (eta 0.035; queries 320/135/142/70). It halves the L1/L2 domains
(2^17, 2^13; later cells 4.49 M -> 2.26 M), adds 1 OOD sample per switch (eq zero-evader; slack cells of the carried block
as r_ood pads), and fold grinding of 19/17/14 bits (level 3 also before gamma). Modeled 100.651 bits (100.530 with
ld_model's univariate OOD bound); modeled maximum 498,520 B. `test` (including OOD/nonce tampers and a cheating OOD
prover), `false` and `sparse-test`: PASS; a runtime OOD simulability rank check passes. Measured in 3 A/B/B/A sessions on
the final build (5 warm-ups + 21 proofs per arm, 0 disturbed): total 170.07 -> 169.78 ms (-0.17%, within noise); opening
-0.53 ms; verifier 4.40 -> 4.53 ms; largest proof 480,760 B. Encode/hash savings of about 3.8 ms are eaten by fold
grinding (+2.2 ms) and the OOD work (+0.85 ms). **No end-to-end gain**; `zx6-ag` stays the best build. Details:
[X86_FULL/LD_IMPL.md](X86_FULL/LD_IMPL.md).

### Host stop/start diagnostic and sparse-sketch costing (November 30, X86_FULL)
Stop/start of i-055520254513ff63f (authorized, done by the user; new address ec2-35-159-231-99): same binaries before -> after,
Zook zx4 0.1848/0.1854 -> 0.1840/0.1855 s, Flock 0.142893 -> 0.143444 s; bandwidth unchanged; no throttling. The slow state
persists on a new host; the ratio is unchanged. Sparse-sketch commitment (track 5): rejected by count (queries 3-6x today's
under the cap; see X86_FULL/SPARSE_SKETCH.md). List-decoding profile (4b): integrated and tested, -0.28 ms (rejected; LD_IMPL.md).
AG validation (November 30): the AG certificate ran and passed with SageMath 10.8 ("PASS: equation-level certificate, 116-bit
bound"; 119-bit bound not certified); a whole-round scalar oracle matched the definitions and rejected false witnesses
(X86_FULL/AG_VALIDATION.md). The C embedding, the masking argument and the ledger composition remain unproved.

### Best build zx6-comb, fresh same-session comparison (November 30, after host restart; X86_FULL/logs/final2)
Measured (Flock official harness before/after; Zook A/B/B/A, 5 warm-ups + 21 proofs, all verified): Flock 0.143756 / 0.143525 s
(largest proof 439,503 B); accepted Zook zx4 0.1852 / 0.1846 s; best Zook zx6-comb 0.1602 / 0.1597 s (-13.5%; proofs <= 473,576 B;
verifier 4.5-4.6 ms). zx6-comb = AG skip (certificate passed, 2^-116) + specialized AG kernel + 28-byte Merkle nodes with
halved L1 + opening overlap/parallel add + dummy-tail. Zook is 1.11x slower than Flock; target Flock/1.5 = 0.0957 s NOT met.
Security: sizing model 100.789 bits (model only); AG round certified at the equation level; AG masking/C embedding and the
28-byte-node argument are ours and unproved; Lean capstone does not cover the packed front end.

### Next research priorities and GKR scope (November 30; user decision, review/counts only)

The user explicitly allows GKR if it helps. [X86_FULL/ROUND4_PRIORITIES.txt](X86_FULL/ROUND4_PRIORITIES.txt)
records the next experiments; no server access, new measurement or implementation was performed in this review.
The leading structural candidate is **committed round checkpoints with GKR batched over (compression, round)**.
This differs from STRUCTURAL.md S2's full-chain GKR: the layer depth covers one round, while the copy axis remains
in every nonlinear layer. Preliminary counts are 7*512+896 = 4,480 useful witness bits/compression versus 11,312,
and about 100 KB of sumcheck messages using S2's counting convention, versus its 629 KB. These are screening counts,
not a complete circuit, proof-size budget, security argument or speed estimate. Smaller witness does not imply
proportionally smaller opening; jointly retune geometry and count masks/boundary bindings under 500,000 B.

Other priorities: derive a deferred-C/fused-z-fold implementation that may remove one witness reread; map the new
[affine-combiner theorem](https://arxiv.org/html/2611.15128v2) to a complete
opening/query ledger; compare the front-end link with [Sumcheck bit packing](https://eprint.iacr.org/2026/2770).
The latter needs a full-paper review. Current final2 measurements and completed rejection results remain unchanged.
The tower result arrived during this review and is recorded immediately below; ROUND4_PRIORITIES removes it from the active queue.
Tower-basis witness packing (November 30): rejected at its first measured gate (-1.65 ms on witness+commitment in the real
pipeline, end-to-end unchanged; X86_FULL/TOWER_PACKING.md). With this, every track of CONTINUE_ALL.txt and NEXT_PROMPT.txt has
an evidence-backed outcome; best build remains zx6-comb (0.1600 s vs Flock 0.1436 s, 1.11x slower; target not met).

### Review of ROUND4_PRIORITIES (Fable, November 30; counts and opinions only, no measurement, no code)
- Agreed: zx6-comb (0.1602/0.1597 s vs Flock 0.1438/0.1435 s) is the established result; tower packing stays closed.
- Budget fact from the final2 stage medians (measured): everything except commitment and opening is about 90 ms (total 160
  minus pass 2 32.2, opening 24.3 and pass 1 about 14 by difference). The 95.7 ms target therefore needs the zero-check
  side (58.8 ms) to shrink as well; a smaller commitment alone cannot reach it.
- Checkpoint GKR, my count (unverified): checkpointing reduces sequential layers, not gates. Ripple adders keep today's AND
  count but need 372 sequential layers per round block (half-round: 186): 411-821 KB of sumcheck messages (3 or 6 cells per
  variable, 23 variables), over the cap before any opening. Prefix adders fit the bytes (the 100 KB screening point) but
  have 4-9x the AND gates (STRUCTURAL.md S2: 2.6e10 for Kogge-Stone vs 2.7e9 constraints today); at today's measured
  58.8 ms per 2.7e9 constraints that is roughly 250-550 ms of layer sumchecks, against at most about 35 ms saved by a
  60%-smaller commitment (estimates). Expected outcome of the exact count: rejection of full-round and half-round blocks.
- Candidate that passes the same count (new, unverified design count): merge each G function's two three-operand additions
  (a + b + m) with a carry-save step whose majority word is NOT committed (a depth-1 virtual layer; W_i = (x_i+m_i)(y_i+m_i)+m_i),
  and commit only the final sum (31 bits; carries are then linear in committed bits and W). Per G: 4 x 31 = 124 committed
  bits instead of 186; 7,840 bits per compression instead of 11,312; four compressions fit two sub-instances (31,361 of
  32,768 slots) instead of three, so the committed message shrinks by a third and the stacked instance is exactly 2^31 (no
  dummy quarter). AND rows are unchanged (186 per G: 124 carry rows + 62 majority rows); cost: a second sumcheck over a
  2^30-row table at a non-pinned point, a non-identity C arm on merged rows, two z points in the lincheck, about +5 KB of
  proof. STRUCTURAL.md S1 dismissed three-operand additions under a single-layer assumption ("62 bits: no saving"); this is
  the two-layer version. Estimated effect -12 to -16 ms (commitment about -15, extra sumcheck overheads about +3), i.e. about
  145 ms, parity with Flock, NOT the 1.5x target. Needs a scalar reference and an exact layout/byte count first.
- Other round-4 items: C deferral looks worth doing (prover-only, proof-identical oracle, my estimate -2 to -4 ms) but its
  "C = z" assumption changes under the carry-save design; the affine-combiner bound would remove LD fold grinding
  (4/(eta q) is about 2^-121 at eta = 0.035) but frees bytes nothing can spend yet (level-0 rate 3/4 at 32 lanes still
  lands near 507 KB by my arithmetic).

### Round 5 task list and execution prompt prepared (November 30; planning/source review only)

At the user's request, [X86_FULL/ROUND5_TASKS.txt](X86_FULL/ROUND5_TASKS.txt) and
[X86_FULL/ROUND5_PROMPT.txt](X86_FULL/ROUND5_PROMPT.txt) define a finite, delegated work order with automatic
advancement through successful gates. Carry-save is the primary new implementation candidate; full/half-round
checkpoint-GKR gets a bounded feasibility count. C fusion and the AG masking/C embedding/28-byte-node proof work
run alongside it; affine/trace-link studies and remaining small screens each require an explicit outcome.
This supersedes the priority ordering in ROUND4_PRIORITIES, not its recorded measurements or scoped rejections.

The source audit confirms the basic arithmetic 896+56*(4*31)=7,840 and 4*7,840+1=31,361<32,768, and the majority
identity on Boolean inputs. No scalar circuit implementation, layout, new protocol proof or benchmark was run.
In particular, virtual-W binding, non-pinned second-sumcheck cost, generalized C and full proof size remain to
be established. The carry-save -12 to -16 ms and C-fusion -2 to -4 ms numbers remain estimates; C-fusion proof
identity remains a required check. The 1.2x AND-count threshold is an engineering screen, not a lower-bound theorem.
The Flock/1.5 goal is unchanged; parity is a milestone. The prompt distinguishes completed audits with named
proof gaps from proved security, and work-order completion from goal achievement. No server work was performed
while preparing these files.

### Round 5 outcomes so far (November 30; ledger [X86_FULL/ROUND5_STATUS.md](X86_FULL/ROUND5_STATUS.md))
Measured unless marked. Best incumbent unchanged in kind: zx6-comb 0.1602/0.1597 s vs Flock 0.1438/0.1435 s (final2).
- T1 carry-save: REJECTED at Gate C on measured stage screens (net +15.2 ms; the uncommitted majority layer cannot use the
  pinned point, a counterexample shows that is unsound; its own zero-check costs +31.9 ms). [CARRY_SAVE.md](X86_FULL/CARRY_SAVE.md)
- T2 checkpoint GKR: NO-GO for 30 counted variants (all fit the byte cap; best about 198 ms; 121-137 ms even with multi-point
  work set to zero; estimates from measured per-row costs, not a lower-bound theorem). [GKR_COUNT.md](X86_FULL/GKR_COUNT.md)
- T3 C-pass fusion: implemented, proof byte-identical, +0.5 to +0.8 ms: rejected. [C_FUSION.md](X86_FULL/C_FUSION.md)
- T4-T6 security audits with independent review ([SEC_REVIEW.md](X86_FULL/SEC_REVIEW.md)): no counterexample; AG masking and C
  embedding lemmas confirmed conditional on inherited unproved lemmas (opening privacy M6; packed round-by-round soundness);
  28-byte Merkle binding proved in the ideal-compression model. HVZK and >100-bit soundness remain UNRESOLVED as proofs.
  Implementation finding: in timed mode the input seed is derived from the prover's randomness key (qe2e_x86.rs:885); fix required.
- T7 affine-combiner and T8 trace-based link: studies closed, no usable gain (T8's paper full text unavailable: Cloudflare).
- T9: zx7-small (hot Merkle subtrees + interleaved link squarings) -1.125 ms, proof byte-identical; query-grinding trade
  -0.92 ms at modeled 100.562 bits (optional parameter variant); AG constant rows and byte-planar layout rejected by count.
- Utilization fact: zx6-comb uses 2.38 thread-seconds per proof (14.85 of 16 threads); that is about Flock's CPU time at
  0.1436 s if Flock is fully utilized. Follow-ups T11-T13 target passing Flock (needs -16.4 ms), not the 95.7 ms target.
The 95.7 ms target (Flock/1.5) is NOT met and no counted design reaches it: idealized budgets of both architecture families
(current design with every stage at its best measured rate, about 133 ms est.; checkpoint GKR with free multi-point work,
121-137 ms est.) stay well above it.

### User decision: operative x86 finish line (November 30)
After the Round 5 evidence (no counted design reaches Flock/1.5 = 95.7 ms), the user set the working finish line to
**"faster than top Flock, with zero knowledge, on this server"** (same session, same 2^18 workload, modeled security above
100 bits, proofs at most 500,000 bytes). The 1.5x target is retained only as the earlier, unmet target. State at the
decision: best valid build zx7-small about 159 ms vs Flock 143.6 ms; about -16 ms needed. Work in progress toward it:
T11 commitment per-byte efficiency, T12 idle threads, T13 C fusion/fold efficiency, then a matched-boundary final comparison
(fresh process per trial like Flock's worker) before any claim that the line is crossed.

## Matched-harness baseline against top Flock (November 30, measured)

Under the same harness timing code and sandbox, same session, 5 warm-ups + 20 trials, all proofs verified:
Zook (`zx8-match`, ZK on, modeled 100.789 bits) median 0.166177 s and 0.166659 s, proofs up to 472,716 B;
Flock top entry (`4e7f729f`, non-ZK, its 100-bit profile) median 0.143311 s, proofs up to 438,479 B.
Verifier times were not measured in this session. Zook is 1.16x slower; the operative finish line (faster than
Flock) is NOT met, about 23 ms short. This supersedes the in-process-vs-harness gap of about 16 ms for the purpose
of that claim: the matched boundary adds input generation (2.56 ms) and second-proof-of-process effects to Zook.
Pending: T11 to T13 (commitment efficiency, idle threads, C fusion) were interrupted and have no results; the
ranked protocol (20 + 100) has not been run. Details: `X86_FULL/ROUND5_STATUS.md`, `X86_FULL/logs/matched1/`.

## Stage comparison corrected; T11/T12 partial results; server unreachable (November 30, late evening)

- Measured (worker F, harness conditions): Flock's stages are seed + top pass 40.5, deep pass 37.6, lincheck 6.0,
  opening 7.3 ms (one proof read), total 143.3 ms. The earlier "Flock opening 15.1 ms" was an unpinned 175 ms mode and
  is superseded. Against Zook `zx7-small` (witness + pass 1 32.3, pass 2 31.2, zero-check 58.8, z-fold 8.0, tail 2.6,
  opening 24.0): Zook is about 15 ms faster on witness + commitment, about 17 ms slower on the opening, and about
  11 ms slower on the constraint check (Flock's zero-check is about 50 ms by subtraction, not a direct mark).
- Measured: every earlier Zook x86 timing ran with an unpinned thread pool, and the opening ran outside the pool.
- Measured: T11 `zx8-commit` -1.64 ms (5 A/B/B/A sessions, proof identical). T12 `zx8-util` 159.25 -> 154.45 ms in one
  session only (replication pending). Their combination is not measured. The finish line is still not met.
- The bench server stopped answering SSH during these sessions; cause unknown; server work is blocked.
  Details: `X86_FULL/ROUND5_STATUS.md`, `X86_FULL/COMMIT_EFF.md`, `X86_FULL/UTILIZATION.md`.

## Lower-bound and code-table audit (December 2; source/literature review and exact arithmetic, no server work)

[X86_FULL/LOWER_BOUND_AUDIT.txt](X86_FULL/LOWER_BOUND_AUDIT.txt) distinguishes genuine restricted-model bounds from
runtime estimates and scopes the December1 S5' rejection. [The script](X86_FULL/src/lower_bound_audit.py) and
[output](X86_FULL/logs/lower_bound_audit.json) check an exact finite Hamming obstruction for binary scalar-matrix
codes at today's body dimensions (distance <=0.123201159), Singleton arithmetic, and sampling-query counts.
These are not a complete cryptographic proof or a lower bound on any proof system's runtime.

Corrections: the20.9ms hash-only screen reads rows from DRAM; transform-only18.2ms plus hash-only20.9ms exceeds
the fused31.3ms pass by7.8ms. Therefore the10.3ms deletion gain and scaled55.7ms RAA hashing estimate are not
universal ceilings/floors. The alternative-code table's queries use81 raw bits, whereas today's320-query RS
profile has about84; the full security ledger must be retuned, including other errors. Under the same illustrative
half/third-distance rules at84 bits, large-field RAA needs203/320 queries and BAA359/553.

The binary distance obstruction concerns independent bit planes with coefficients0/1; it does not exclude
within-symbol linear mixing implemented with XOR/permute/GFNI. Chosen-block BAA2026/1903 supplies a finite-length
rate1/2,distance.30,<2^-137 bad-code bound at k=2^20,q>=2^127; the half-distance IOPP/full ZK composition remains
unestablished here. No RAA/BAA/ERA candidate has been built or shown to beat the cap and runtime together.

The audit identifies changed-mechanism research targets: cheaper arbitrary-point Boolean-product checking,
selective intermediate commitments that coalesce claims, and a joint code/proximity/leaf-layout ledger. It does
not reopen unchanged carry-save/GKR/tower/LD experiments. Current matched measurements, T11's measured gain,
T12's one-session gain and pending combined replication remain unchanged.

## December 2 checkpoint review and preservation (no new build or benchmark)

The Round6 checkpoint records a newer official x86 leader, commit50eb6413, at0.107885s, versus4e7f729f at0.114098s
on that runner (LANDSCAPE_DEC2.md, December2 snapshot). The public API could not be independently refreshed in this
review. Do not convert those runner times into a measured target on our server; pin the new candidate and retain
4e7f729f as a historical control for the next same-session comparison.

Source review confirms the local plain merge disables the sibling-paired pass2 when T12 runs the prover on a pool
worker. The proposed integration is an explicit top-level global-pool-owner path with retained guards/fallback and
actual-branch diagnostics, not permission for arbitrary nested workers to broadcast. This change is not implemented
by this review. An all-pinned on-worker x split-scheduler comparison is needed; the old -1.64ms and one-session -4.8ms
results remain valid in their original configurations, with no additive or merged-gain claim.

The temporary checkpoint was preserved without editing its sources:
[archive](X86_FULL/src/t10/review-checkpoint2-20261202.tgz),
[manifest](X86_FULL/src/t10/review-checkpoint2-20261202.json), SHA256
998a4aa3d897c2ef8ae5d48dcf501f4554413bab2b6f99e92064d3c389489004.
It contains the plain merged sources, their zx7-small base and four check tools (566 regular files), excluding
build outputs. This is a preservation snapshot, not an assembled/final validated build.

## Comparison target is stale (December 3, coordinator; no new measurement)

"Flock about 143 ms" is a historical figure: Flock commit `4e7f729f` measured on our bench server on November 30
(0.143311 s, matched harness). It is no longer the target:
- the official leaderboard's x86 leader on December 2 was `50eb6413` at 0.107885 s on the official runner; `4e7f729f`
  was sixth at 0.114098 s there (LANDSCAPE_DEC2.md);
- our server timed `4e7f729f` at 0.1433 s against the runner's 0.1141 s, so runner times and our-server times must not be
  mixed;
- the leader's implementation changes (fold kernels, NTT fusion, zero-check accumulators, Merkle layout) would also
  speed up Zook or any ground-up design, so ratios against 143 ms overstate every estimated advantage.
Consequences: every "x times faster than Flock" figure computed against 143 ms (the finish-line gap of about 23 ms; the
ground-up estimate of 1.2 to 1.6x for 90 to 121 ms) is stale and must be recomputed against the current leader measured in
the same session on our server. Next server session: pin the current leader's full SHA, run it beside `4e7f729f` (control)
and Zook's best build. Blocked while the server is unreachable.

## December 6: new leader measured on our server; Round 7 started (measured unless marked)

User order (2026-12-06): work on the bench server (benchmarks and Lean), get Zook with zero knowledge faster than the
latest x86 leader, pull the latest challenge work and check what applies; at most 3 samples per arm.

Leaderboard, fetched 2026-12-06 from the public API (the challenge now lives at yukon.org/flock): the x86 leader is commit
`e019293e` (published 2026-12-02 22:21 UTC), 0.104870 s on the official runner; then `76df5af` 0.106612, `50eb6413`
0.107885; `4e7f729f` 0.114098. No newer promoted x86 entry. Every entry is Flock with a pinned verifier, so Zook cannot be
submitted as it is.

Same session on our server, matched harness, 2 warm-ups + 3 trials per run, two runs each, every proof verified:

| Prover | Build | Median (s) | Largest proof (B) | ZK | Security |
|---|---|---|---|---|---|
| Flock control | `4e7f729f` | 0.143952 / 0.144537 | 437,519 | no | Flock's 100-bit profile |
| Flock leader | `e019293e` | 0.134797 / 0.135174 | see `X86_FULL/logs/round7/` when copied | no | Flock's 100-bit profile |
| Zook | `zx8-match` | 0.168396 / 0.167285 | 473,152 | yes | 100.789 bits, sizing model only |

Zook is 1.25x slower than the leader, about 33.5 ms. This supersedes the stale 143 ms target above. Verifier times were not
measured in this batch (Zook's in-process verifier: 4.4-4.8 ms; Flock's not timed today). The host is again in its slower
state (the control is 0.144 s here against 0.114 s on the runner), so only same-session ratios mean anything.

In-process medians of existing Zook builds, same session, 3 proofs each: `zx7-small` 0.1634, `zx8-commit` (T11) 0.1589,
`zx8-util` (T12) 0.1555-0.1576 s; `zx8-util` passes `test`, `false`, `sparse-test`. T12's one-session gain of November 30 is
thereby seen a second time (about -6 to -8 ms against zx7-small); T11 + T12 combined is still unmeasured (Round 7 task A).

Stage comparison (instrumented proofs): the leader spends 78.4 ms on witness + commitment (its first-round AB transform is
precomputed there), 43.1 on the zero-check (round one 9.4), 6.1 on the lincheck and 8.1 on the opening. Zook `zx8-util`
spends 65.5 on witness + commitment, 60.9 on the zero-check (round one, the AG kernel, 27.2-28.3), 8.2 on the z-fold,
1.6 on the tail and 19.7 on the opening. Like for like: front end (witness, commitment, first round) Zook +5 ms; later
zero-check rounds about equal although Zook has only 3 of 4 quarters live (the leader's kernels are about 25% faster per
row); back end (after the zero-check) Zook +15 ms; harness boundary Zook +5 ms, Flock about 0.
Correction: AG skip is already inside every Zook build since zx6-comb; it is not a remaining option.

The leader's change against `4e7f729f` is about 46,000 changed lines in 95 files, mostly generated kernels; its measured
gain is in zero-check rounds 2 and later (-6.5 ms) and round one (-1 ms, "78 sparse Karatsuba leaves" specialised to
Flock's own A and B matrices); the commitment is unchanged.

Lean now builds on the server: toolchain 4.35.0 and the Zook proof at `/ram/zook` (RAM disk, lost on reboot; script
`~/night/lean-setup-ram.sh`), full build 4,134 jobs in 166 s.

Round 7 tasks running (no results yet): A merge of T11 + T12; B Zook's hooks on the leader's tree; C zero-knowledge-off
cost experiments; D z-fold and opening; E harness boundary; F AG kernel. Estimate only: if all deliver, 168 ms becomes
about 137 to 148 ms against the leader's 134.8 ms; the finish line is NOT met and is not yet in sight without one more
idea. Ledger: [X86_FULL/ROUND7_STATUS.md](X86_FULL/ROUND7_STATUS.md). No commit, no submission, no AWS change.

## Round 7 recovery, December 6, measured

ZK-on zx9 measured **154.205 ms** against Flock e019293e **135.226 ms** and zx8-match **170.074 ms** under the same harness, 2 warm-ups and 3 trials per arm, all verified. The remaining gap is **18.98 ms**. zx9 includes the validated T11/T12 merge, closed-form input handling and two internal worker warm-ups. In a separate control with serial inputs and one internal warm-up, zx9 measured 162.304 ms vs zx8-match 168.122 ms. Security scope and challenge-binding caveats above still apply.

On a zx8-match-derived diagnostic build, the fully disclosed protocol saved **4.2 ms** end to end in each of two short in-process sessions. With paired inputs its opening took 22.8 vs 24.8 ms, verifier 3.8 vs 4.5 ms, and maximum observed proof 439,556 vs 471,756 B. These measure the privacy changes on that build. The matched zx9–Flock gap is a separate comparison. [Round 7 tables, controls, source snapshots and logs](X86_FULL/ROUND7_STATUS.md).

Final repeat with verified proofs (2 warm-ups + 3 trials per arm): **zx9 153.561 ms, Flock e019293e 134.537 ms**, a 19.024 ms gap. The ZK-on lower-grinding profile measured 154.000 ms. Its 2.94 ms gain in the preceding short comparison did not replicate, so zx9 stays the incumbent. The leader-port combination, fused opening layout and ternary AG kernel also showed no improvement over zx9 in their screens. [Final scores and AG logs](X86_FULL/logs/round7/recovery/final.tgz).

## Direct zx9 ZK-off comparison, December 6

The zx9 worker now has a tested diagnostic switch. Same binary and default worker settings for both modes, in the same 16-thread matched-harness session as Flock e019293e. Two warm-ups and three measured trials per arm, all verified. Medians: **zx9 revealed 152.764 ms**, **zx9 ZK 154.285 ms**, **Flock 134.791 ms**. Largest proofs respectively 439,504, 470,436 and 437,903 B. The observed ZK-on/off difference was 1.521 ms and the remaining revealed-to-Flock gap was 17.972 ms. Each mode reproduced its earlier canonical proof byte for byte and passed honest, false and sparse tests. These measurements supersede extrapolation from the older diagnostic for zx9; the altered revealed protocol has no new soundness proof.

A separate three-trial fixed-input stage run had median openings of 20.2 ms in both modes and verifier times of 4.6 ms on vs 3.9 ms off. One ZK-on trial triggered the disturbance flag. The earlier diagnostic worker also ran in its own matched session: 162.970 ms off, 168.579 ms on, Flock 135.044 ms. [zx9 scores, gates and stage logs](X86_FULL/logs/round7/recovery/zx9-zk-off.tgz), [older worker](X86_FULL/logs/round7/recovery/zk-off-original-worker.tgz), [diagnostic patch against zx9](X86_FULL/src/round7/zx9-zk-off.patch).


## ZK-off x86 parity attempt, December 6

Final matched session at 262,144 compressions and 16 threads, two warm-ups and three measured trials per arm, all verified. The retained ZK-off **zx10-pruned measured 148.463 ms**, starting ZK-off **zx9 measured 150.565 ms**, and **Flock e019293e measured 135.340 ms**. The improvement over zx9 was 2.102 ms and the remaining gap was 13.123 ms (9.7% of Flock latency). Largest proofs were 478,952, 437,904 and 438,063 bytes respectively. The new opening commits 17/32 of the ambient domain, with more queries. Pruning the discarded transform branch reproduced the unpruned profile’s canonical proof exactly. The smaller domain changes the revealed protocol. Its sizing ledger gives 495,752 bytes maximum and 101.554 bits under the reference assumptions. It has no end-to-end soundness theorem. The recorded ZK-on results stand separately.

A three-stage opening, batched contiguous leaf hashing, tiled witness writes, a three-multiply AG accumulator and a first-round RS port gave no improvement over their controls. [Measurements, scope and retained source](X86_FULL/PARITY.md) · [Final scores](X86_FULL/logs/parity/final.tgz)

## December 7 decision on repeated optimization work

The user requested a shared system to avoid spending tokens on duplicate experiments. Future Flock/Zook optimization sessions look up mechanisms and aliases in the [experiment index](X86_FULL/IDEA_LOG.md) before planning or launching work. The index records active assignments and links completed work to its evidence and reopening condition. The direct later-round reader port is closed on the canonical layout. The earlier dead-word screen remains closed for the current packing. [Round 8 layout result](X86_FULL/LEADER_ROUNDS.md) · [Dead-word count](X86_FULL/T9.md)

## Round 8, December 7: ZK-off tuning (measured; host in its faster state, compare within this session only)

User order: make Zook without zero knowledge faster. Matched harness, 2 warm-ups + 3 trials, all verified, one session:
Flock e019293e **110.72 ms**; ZK-off `zx10-pruned` 127.70 / 126.83 ms; ZK-off **`zx11-back` 124.01 / 124.67 ms** (new
incumbent; proof bytes identical to zx10-pruned, under 480,000 B; test/false/sparse PASS). Gap to Flock 13.6 ms (12%).
Verifier times were not re-measured today (Dec 6: Zook ZK-off 4.2 ms in process; Flock not timed). Security scope as in
PARITY.md (101.554 modeled bits, conditional).

Three targets, each with a note under X86_FULL/: opening and z-fold (BACK_END.md): -2.9 ms, opening 17.3 -> 14.7 ms,
z-fold unchanged at 7.2 ms; later zero-check rounds (LEADER_ROUNDS.md): no gain, the leader's speed needs its own row
layout (ceiling 3.9 ms with a rewrite of generator, round one and rounds 2-5); AG kernel (AG_KERNEL2.md): no gain at 16
threads, within about 25% of its two-port bound. The dead-word skip stays rejected (T9.md section 5).
Conclusion: by measurement, this design does not reach the leader through kernel tuning; the remaining unbuilt lead is
huge pages for the witness buffers only (about 2 ms, estimate). Closing 13.6 ms needs a design change, none identified.
No commit, no submission, no AWS change. Ledger: [X86_FULL/ROUND7_STATUS.md](X86_FULL/ROUND7_STATUS.md).

## Flock verifier time and field-generic spec (December 7)

Flock `e019293e` verifier, measured on our server (new address ec2-3-77-37-194, same instance), 16 threads, proofs from
the ranked `prove_fast` path, only `setup.verify` timed: **1.870 ms median** of 3 trials after 2 warm-ups (1.800-2.545 ms
over all 5), proofs 435,855-438,511 B. Separate session from the December 6 Zook verifier times (ZK 4.6 ms, ZK-off 3.9 ms).
The challenge harness's own verify step also regenerates the witness and recommits; that is excluded. Tool:
`~/fv-tool` on the server, log `~/fv-run.log`.

User decision: converge Zook into one field-generic protocol, implemented exactly by both backends and by Lean.
Draft: [spec/ZOOK_SPEC.md](../../spec/ZOOK_SPEC.md); open decisions in its section 10.

## Same-session 20-trial rerun (December 7)

Supersedes the December 6 three-trial table and the separately timed Flock verifier.
Server c7i.4xlarge, 16 threads, all under `~/bench-run`; script `~/sess20.sh`, raw output in
`/work/sess20` (flock-1/2, zk-1/2, nozk-1/2 `score.json`; `verify-*.log`). Prover = challenge
harness, 2 passes x (2 warm-ups + 10 trials), pass order flock, zk, nozk then reversed.

| Arm | Build | Prover median (20) | min–max | Verifier median (20) | Proof bytes | Security |
|---|---|---|---|---|---|---|
| Flock | `e019293e` | 110.11 ms | 107.82–113.81 | 1.862 ms (`~/fv-tool`, verify call only) | 435,855–439,407 | 100 bits |
| ZK Zook | zx9-nzmatched, ZK_OFF=0 | 131.73 ms | 128.85–143.95 | 4.1 ms | 467,224–472,812 | 100.8 modeled |
| Non-ZK Zook | zx11-back, ZK_OFF=3, T=375,160,115,99, POW=18 | 123.55 ms | 121.84–128.78 | 3.7 ms | 475,520–480,372 | 101.554 modeled |

Measured: in this session ZK Zook is 1.20x slower than Flock (21.6 ms) and non-ZK Zook 1.12x slower.
The host ran faster than on December 6 for every arm (Flock 134.8 -> 110.1 ms), so compare within a
session only. The non-ZK arm here (zx11-back) has a larger proof than the December 6 non-ZK arm
(zx10-pruned, 439,504 B); all proofs stay under the 500,000-byte limit.
