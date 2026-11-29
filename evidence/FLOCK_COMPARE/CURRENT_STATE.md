# Flock / Zook: established results and remaining questions

Updated 2026-11-29. Read this before proposing more work or drafting claims.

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
