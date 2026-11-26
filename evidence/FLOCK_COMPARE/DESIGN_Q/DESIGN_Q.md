# Design Q: a route to "at least 20% faster than Flock" that runs on Flock's own tuned kernels

> **Bar (settled by the user, 2026-11-23): see `../BAR.md`.** Compare only against the Flock profile the
> challenge ranks (`prove_fast`, 100 bits, 436,559-byte proof): 2^18 BLAKE3 compressions, proof under
> 500,000 bytes, zero knowledge on for Bizook. Rows against Flock Secure in sections 3 and 4 were written
> before that and are **not** comparisons we use (Secure is a 120-bit profile and not part of the
> challenge). Section 4b was corrected the same day after `../DESIGN_Q_CHECK/GRIND_PAD_CHECK.md`.

Author: session `bizook-3b`, 2026-11-23, at the user's request ("rework all of those levers yourself and
get us to at least 20%"). Everything about packed Bizook is **unproved**. This note reports
**measurements of kernels in one benchmark program**, not a prover: there is no Bizook opening, no
masks and no verifier in what was timed. Machine: Apple M1 Pro, 16 GB, one thread, BLAKE3 for Merkle
and Fiat–Shamir, other applications running (load average 4 to 6).

## 1. Why the earlier levers stalled

The Apple-silicon Flock tree gets its speed from kernels that are switched on only for its exact
shape: `m = 32`, blocks of 2^14 slots with 15,409 used, 64 lanes. Measured here on that tree:

- Told to use a smaller row count (the tight layout), its fast paths switch off and it gets slower:
  2.11 s becomes 2.73 s (11,264 bits) and 2.89 s (10,432 bits) (`raw/u11264.txt`, `raw/u10432.txt`).
- The same happens at other batch sizes: 2^17 blocks take 1.50 s and 2^16 blocks 0.70 s, more than
  half and a quarter of 2.13 s (`raw/lg17.txt`, `raw/lg16.txt`).

So a layout with fewer live rows per block (T44, T88) cannot use those kernels, and re-deriving them
for a new block shape is the months of contest work the earlier workers could not reproduce.

## 2. The idea

Keep Flock's block shape exactly, and put more work in each block.

- A tight BLAKE3 compression needs 11,249 slots (10,416 carries, 832 inputs, a constant). A
  Flock-shaped block has 15,409. **Four compressions fit in three blocks** (44,996 of 46,227 slots),
  with the block's fixed pattern of constant-`b` rows kept where Flock's kernels expect it
  (slots `[0, 1153)` and `[15153, 15409)`: 4,227 such slots per triple against 3,332 needed, the rest
  filled with zero rows). The carries need 41,664 of the 42,000 general slots of a triple, a slack of 336.
- 2^18 compressions then need 3 × 2^16 blocks instead of 2^18: **three sub-instances of 2^16 blocks**,
  where block `i` of the three sub-instances together holds compressions `4i .. 4i+3`.
- Each sub-instance is, to the kernels, an ordinary Flock instance with `m = 30`. The only change to
  Flock's code is to let its shape-gated fast paths run at `m = 30` as well as `m = 32`
  (`apple_tree_scratch.patch`: a `ranked_m` helper behind the environment variable `FLOCK_WIDE_M`).
  With that change Flock's own proofs at 2^17 and 2^16 blocks still verify, and its zero-check and
  projection scale exactly: 0.285 s and 0.144 s against 0.57 s (`raw/w_lg17.txt`, `raw/w_lg16.txt`).
- The three packed witnesses are committed **once**: 64 lanes, rows stacked by sub-instance
  (3 × 2^17 rows plus pad rows), Reed–Solomon on the affine domain `x^19 + span(x^0..x^18)`
  (2^19 positions, rate about 3/4), salted leaves. The affine domain is the upper half of Flock's
  2^20 standard domain, so Flock's transform kernels compute it with absolute block indices.
- The front-end protocol is Flock's own packed zero-check and lincheck, run for the three
  sub-instances with shared challenges, with Bizook's masks added to the messages. The back end is
  Bizook's.

## 3. What was measured

`q_bench.rs` (one process, one thread). Stand-in circuit: three independent Flock BLAKE3 instances of
2^16 blocks. The kernels depend on the block shape and not on the circuit, so these are the real
kernels at the real shapes; the tight 4-in-3 circuit itself is not built.

Flow timed: 3 × witness generation (Flock's generator, with lincheck stripes) → one combined salted
commitment → 3 × (round-1 projection, zero-check, lincheck) through `prove_fast_core`, with Flock's own
per-instance commitment switched off.

| run (7 timed runs after a warm-up) | witness | commit | 3 × front end | total, median | total, fastest |
|---|---:|---:|---:|---:|---:|
| Design Q, rate 3/4, ZK on (`raw/q_bench_r34_zk1.txt`) | 0.095 | 0.484 | 0.860 | **1.457 s** | 1.429 s |
| Design Q, rate 3/4, ZK off (`raw/q_bench_r34_zk0.txt`) | 0.095 | 0.452 | 0.866 | 1.426 s | 1.405 s |
| Design Q, rate 1/2 on three cosets, ZK on (`raw/q_bench_r12_zk1.txt`; commit loop not optimised) | 0.096 | 0.860 | 0.861 | 1.817 s | 1.800 s |
| Flock Secure, same session (`raw/flock_secure.txt`) | | | | 2.208 s | 2.123 s |
| Flock Fast, same session (`raw/flock_fast.txt`; first runs hit memory pressure) | | | | not usable | 2.253 s |
| Flock Fast / Secure, quiet session of `STEP1C.md` | | | | 2.36 / 2.11 s | 2.12 / 2.08 s |

Zero knowledge on against off: 0.031 s, 2.1% (salts and one extra hash per leaf, in a plain
implementation).

**Not in the 1.457 s:** Bizook's opening (the level-0 fold from captured statistics, later levels,
blinded terminal), the masks, and the difference between Flock's witness generator and one for the
4-in-3 circuit. Counted from the earlier lever-2 kernels and the mask count: opening about 0.07 to
0.12 s, masks under a millisecond. A 4-in-3 generator computes 33% more compressions into the same
number of bits; allow up to 0.04 s more.

| estimate of the whole prover, rate 3/4, ZK on | seconds | vs Flock Secure 2.08 to 2.21 s | vs Flock Fast 2.12 to 2.36 s |
|---|---:|---|---|
| measured part plus opening 0.07 to 0.12 | 1.53 to 1.58 | 0.69 to 0.76 | 0.65 to 0.75 |
| the same with 0.04 s more witness generation and 0.02 s for a missed shortcut | 1.59 to 1.64 | 0.72 to 0.79 | 0.67 to 0.77 |

So the estimate is **21% to 31% faster**, with a measured component for everything except the opening
and the circuit swap. At rate 1/2 the same design is 1.82 s measured (about 1.67 s with the commit loop
fixed) plus the opening: 0.79 to 0.93 of Flock. The 20% needs the higher rate.

## 3b. The three front ends on one transcript (measured 2026-11-23)

Section 3 timed the three sub-instances one after the other, each with its own challenges. The design
needs **shared** challenges (section 4, "not block-diagonal"). Seen as a protocol this is nothing new:
it is Flock's zero-check on **one** instance of 2^18 blocks whose last quarter is zero. With a common
zero-check point, every round message of that instance is the weighted sum of the three sub-instances'
messages (weights `eq(tau_hi, k)`), so the prover can compute it from three `m = 30` kernel runs that
take turns, at three quarters of the cost. Two tiny rounds over the sub-instance index follow.

`q_lock.rs` runs `prove_fast_core` for the three sub-instances in lockstep through a `Challenger`
adapter: each challenge is drawn once, after all three have sent their messages for that round, and
handed to all three. Each sub-instance runs on its own one-thread pool and a baton lets exactly one run
at a time, so the timing is single-threaded. No change to Flock's kernels.

- **Correct.** `check` mode: 38 shared challenges, no request mismatches, and each sub-instance's 74
  prover messages in lockstep are identical to the messages it sends when run alone against the same
  recorded challenges (`raw/q_lock.txt`).
- **Not free in this first version.** Three front ends one after the other: 0.866 to 0.903 s (median of
  runs 0.875 s, almost no page faults). In lockstep: best 0.917 s, medians 1.04 to 1.24 s, worst 1.8 s.
- **Cause: memory, not the protocol.** In lockstep all three sub-instances hold their folded tables at
  the same time, and Flock's scratch pool (one pool, smallest fit, 48 buffers) does not hand each of
  them back the buffers it used last time. Runs take 7,600 to 135,000 minor page faults against 0 to 50,
  and time tracks the fault count: wall = 0.951 s + 5.7 microseconds per fault over 12 runs. The
  intercept is about 0.05 to 0.09 s above the sequential time, so a smaller part is not explained by
  page faults (candidates: the staged round-two tables that only the first sub-instance can adopt;
  cache pressure from three live table sets).
- **Two quick fixes tried, both reverted.** Raising the pool's retention to 192 buffers: median 1.04 s,
  best 0.917 s. One pool per sub-instance thread, as tried naively: worse (median 2.9 s, 96,000 to
  295,000 faults), because the witness buffers are allocated on another thread.

Consequence for the estimates of section 4b, which use the sequential front end: add **0.04 s (best
runs) to 0.17 s (median)** until the lockstep front end owns its buffers (three pre-faulted sets, as
Flock's own setup does for one). That is engineering, but it is not done and not measured.

**Fixed the same day (`lockstep/NOTES.md`, `lockstep/lockstep.patch`).** With one buffer arena per
sub-instance (opt-in, inert for stock Flock), the packed witness returned to the pool, Flock's recycling
allocator opened and the buffers touched in an untimed warm-up, lockstep costs the same as sequential:
medians 0.859 to 0.866 s against 0.857 to 0.860 s over three rounds of 10 runs, 5 to 19 minor faults per
run, `check` still passing. The +0.04 to +0.17 s above no longer applies. Lockstep holds more memory
(peak 3.4 GiB against 2.6 GiB). The scratch tree now also carries `lockstep.patch` on top of
`apple_tree_scratch.patch`.

## 3c. The real 4-in-3 circuit (built and checked 2026-11-23, `prover/CIRCUIT_Q.md`)

The circuit, a checker against reference BLAKE3, a NEON witness generator and the lincheck transpose now
exist and pass their checks (`prover/`). Generator: 0.105 to 0.110 s for 2^18 tight compressions, against
0.098 to 0.101 s for the stand-in. Flock's zero-check accepts each sub-instance's tables.

**One assumption of section 3 was wrong.** The round-1 projection depends on the circuit, not only on
the block shape: Flock's static-B kernel also skips 3,137 `b` bits per block inside the G region, where
the tight circuit has carry rows. Those rows fall back to the generic kernel: projection 145 ms per
sub-instance against 102 ms for the stand-in (zero-check and lincheck unchanged). The three front ends
cost about 0.98 to 1.01 s, not 0.86 s. The first row of section 4b becomes about **1.82 to 1.90 s**
(ratio 0.80 to 0.90); the lockstep cost of section 3b has since been removed. All of this is still a sum of separately timed parts, taken under load.

## 4. What it costs

**Proof size** (unique decoding, 2^-100 under both ledgers, no grinding, 64-lane leaves of 1,040 bytes
with 16-byte salts, 32-byte digests). Computed independently with the SPEC generator and a transparent
byte model (`../DESIGN_Q_CHECK/qprofile.out`); my earlier hand model was about 6% higher.

| level-0 rate | domain | level-0 queries | error-budget margin (interleaved / per-column) | proof, estimate |
|---|---|---:|---|---:|
| 0.5003 | three cosets of 2^18 | 249 | 1.33 / 0.81 bits | about 573 KB |
| 0.6673 | nine cosets of 2^16 (not measured) | 393 | 1.30 / 0.90 bits | about 759 KB |
| 0.7510 | 2^19, measured above | 538 | 1.31 / 0.95 bits | about 944 KB |

At rate 3/4 the level-0 cells are 551 KB, the level-0 Merkle siblings 156 KB, and everything after
level 0 about 250 KB. Four levels at every rate.

Flock's proofs: 437 KB (Fast), 650 KB (Secure). The challenge's limit is 500,000 bytes. A 32-lane
layout would bring rate 3/4 to about 700 KB, but Flock's fast leaf-hash kernel is specific to
1,024-byte leaves: at 32 lanes the commitment measured 0.64 s instead of 0.47 s. That needs a tuned
512-byte kernel.

**Against a Flock that adopts the same packing.** The 4-in-3 packing is an arithmetization. Flock
could use it too; such a Flock would be about 0.75 of today's Flock, and Bizook would be at about
parity with it. The 20% to 30% is against Flock as it exists.

**A new pad lemma.** The SPEC puts each column's pads in an aligned block starting at a power of two.
Here the body has 3 × 2^17 rows, so the pads start at index 3 × 2^17. The same argument goes through
with two basis factors in place of one (`b_{3·2^17 + j} = b_{2^18} · b_{2^17} · b_j` for `j < 2^17`,
and neither factor vanishes on the affine domain), but that is a new lemma for the SPEC and the Lean,
not a parameter choice. Not checked by anyone else.

**Not block-diagonal per sub-instance.** A compression straddles the three sub-instances, so the
linear maps are diagonal per block *triple*, not per block of one sub-instance. That is why the three
zero-checks must share their challenges: with a common point, each lincheck claim needs one fold of
each sub-instance's witness over the block index (three folds, Flock's kernel); with separate points
it would need nine.

**More unproved pieces.** The 4-in-3 circuit and its three linked sub-instances; Flock's zero-check
(with its fixed inner constants) under Bizook's masks; the stacked-row commitment at rate 3/4 on a
non-SPEC profile; all of packed Bizook as before.

## 4b. Proof under the challenge's limit (bar: `../BAR.md`)

The bar is the challenge's: proof under 500,000 bytes at 100 bits, against the ranked Flock profile
(436,559-byte proof). The rate-3/4, 64-lane setting of section 3 is 944 KB, far above the limit. Two
changes to the layout bring the size down, and a small proof-of-work brings it down further.

**Narrower leaves.** With 32 lanes each opened leaf is 528 bytes instead of 1,040. Flock's fast leaf
hashing exists only for 1,024-byte leaves (its generic path is 0.56 ns per byte against 0.35), so a
kernel was added: the same two-state NEON kernel, generalised to leaves of any number of 64-byte blocks
with an optional 16-byte salt block (`bizook_blake3_leafn_codegen.c`, compiled with Apple clang 21 to
`bizook_blake3_leafn_macos.S`; derived from the tree's own `blake3_neon8_codegen.c`). It equals a
scalar reference and the stock tree bit for bit on leaves of 64 to 768 bytes (`q_leaf.rs`,
`raw/q_leaf.txt`) and hashes 512 MiB of 512-byte leaves in 0.203 s (0.232 s salted), against 0.295 s on
the stock path and 0.187 s for the 1,024-byte kernel.

**Lower rate on a union of cosets.** The level-0 domain is a set of sixteenths of the ambient standard
domain, always avoiding the subspace where the pad multiplier vanishes: sixteenths 8..15 (rate about
3/4), 7..15 (2/3), 6..15 (0.6), 4..15 (1/2). `q_commit2.rs` computes them with the tree's transform
kernels and checks each against a full ambient transform (`check` mode: all eight layouts equal).

Level-0 commitment, ZK on (salted leaves), one thread, medians of 5 (`raw/q_commit2_zk1.txt`):

| lanes | rate 3/4 | rate 2/3 | rate 0.6 | rate 1/2 |
|---|---:|---:|---:|---:|
| 32 | 0.492 s | 0.578 s | 0.637 s | 0.748 s |
| 64 | 0.448 s | 0.531 s | 0.592 s | 0.683 s |

**Proof sizes** (`q_sizes2.py`, `q_sizes2.out`: SPEC generator and the checker's byte model; later levels
at rate 1/4, terminal limit 512, 32-byte digests, 16-byte salts; unique decoding; 32 lanes):

| level-0 rate | no proof-of-work | 16 bits before each query round | 19 bits before each query round |
|---|---:|---:|---:|
| 3/4 | 701,528 | 599,849 | 580,515 |
| 2/3 | 588,833 | 508,788 | **487,097** |
| 0.6 | 531,756 | **459,384** | 445,302 |
| 6/11 (not timed) | 496,998 | 428,804 | 411,715 |
| 1/2 | **478,041** | 409,153 | 393,094 |

Bold: the fastest layout under 500,000 bytes in each column. At 64 lanes only rate 1/2 with proof-of-work
gets under the limit (485,336 / 470,192). The 6/11 row without proof-of-work is 0.6% under the limit on
an averaged Merkle model, too close to rely on.

**Proof-of-work accounting (corrected).** The first version of this section modelled "19 bits of
grinding" as a ledger target of 2^-81. `GRIND_PAD_CHECK.md` showed that this does not match Flock: it
credits every round, which taken literally means a grind before every round. The table above uses
per-term accounting instead: the ledger is `sum_i eps_i * 2^-g_i <= 2^-100`, where `g_i` is ground
immediately before round `i`'s verifier message, and only the query rounds are ground (one per level,
four grinds). Fold, sumcheck and blinder rounds get no credit. Flock's own parameter check allows exactly
this credit on the query term (`grinding_bits`, `ligerito.rs` `validate`); its ranked profile does not
use it and spends its proof-of-work on the fold challenges instead (19/14/11/8/6/4 bits before each fold
challenge, 3,202,032 hashes expected). Plans used here: 16 bits x 4 grinds = 262,144 hashes (8% of
Flock's); 19 bits x 4 grinds = 2,097,152 hashes (65% of Flock's). Soundness of proof-of-work is an
argument about the compiled protocol, not about the IOP, for Bizook as for Flock.

Measured with Flock's own routine (`q_grind.rs`, `raw/q_grind.txt`; `FsChallenger::grind_pow`, BLAKE3,
one thread): a 19-bit grind takes 8.2 to 9.4 ms on average (61 million hashes per second; 90th
percentile 21 ms, worst of 160 trials 43 ms). So 19 bits x 4 costs about 0.034 s and 16 bits x 4 about
0.004 s, in expectation.

**Measured part** (`q_bench.rs`, 7 runs, `raw/qb2_*.txt`; witness + commit + three front ends, zero
knowledge on; includes stacking the three packed witnesses into one message, about 0.04 s that an
integrated generator would avoid):

| layout | median | fastest |
|---|---:|---:|
| 32 lanes, rate 3/4 | 1.514 s | 1.485 s |
| 32 lanes, rate 2/3 | 1.580 s (ZK off 1.549 s) | 1.559 s |
| 32 lanes, rate 0.6 | 1.613 s | 1.602 s |
| 32 lanes, rate 1/2 | 1.778 s | 1.729 s |
| 64 lanes, rate 1/2 | 1.809 s | 1.694 s |
| 64 lanes, rate 3/4 (section 3) | 1.457 s | 1.429 s |

**Flock, ranked profile, same machine** (`raw/flock_fast.txt`, `raw/flock_fast_2.txt`): seven runs
without interference, 2.198 to 2.278 s (median 2.253 s). Quiet session of `STEP1C.md`: 2.12 and 2.36 s.
Range used below: 2.12 to 2.28 s. Flock at 2^18 needs about 12 GB on this 16 GB machine and several of
its runs were slowed by swapping; those runs are excluded (CPU-to-wall ratio below 0.97).

**Whole-prover estimate** = measured part + Bizook opening 0.07 to 0.12 s (not built) + proof-of-work:

| Bizook layout (32 lanes, ZK on) | proof | under 500,000? | estimate | ratio to Flock 2.12 to 2.28 s |
|---|---:|---|---:|---|
| rate 0.6, 16 bits before each query round | 459,384 | yes | 1.69 to 1.74 s | 0.74 to 0.82 |
| rate 2/3, 19 bits before each query round | 487,097 | yes | 1.68 to 1.73 s | 0.74 to 0.82 |
| rate 1/2, no proof-of-work | 478,041 | yes | 1.85 to 1.90 s | 0.81 to 0.90 |

So under the bar the estimate is 18% to 26% faster with a small proof-of-work and 10% to 19% faster with
none. **These use the sequential front end. With the lockstep front end as first measured (section 3b:
+0.04 to +0.17 s) the first row is 1.73 to 1.91 s, a ratio of 0.76 to 0.90, i.e. 10% to 24% faster.** The
18% to 26% needs the lockstep memory handling fixed. The first row is the recommended setting: it uses a twelfth of Flock's proof-of-work and leaves
40 KB of room under the limit. Zero knowledge on against off at 32 lanes, rate 2/3: 0.031 s, 2.0%.

Withdrawn from the first version of this section: the "19 bits of grinding" column (440 KB at rate 0.6,
393 KB at rate 1/2, with 0.03 s allowed), because of the accounting above; and the row against Flock
Secure (589 KB against 650 KB), because Secure is a 120-bit profile and ours is a 100-bit one, and
because Secure is not part of the bar.

Savings not yet taken, each a few hundredths of a second: generating the witness straight into the
stacked message; passing Flock's identity-prefix contract (not engaged through `prove_fast_core`);
replacing Flock's lincheck call by the three folds Bizook needs.

## 4c. End to end, and the requirement that followed (2026-11-23)

**First end-to-end run** (`e2e/NOTES.md`): one prover and one verifier for 2^18 BLAKE3 compressions, no
stand-ins in the proof path. A full-size proof verifies; false witnesses, tampering and other statements
are rejected. Bizook 1.82 s in undisturbed series (witness 0.095, randomness 0.023, message assembly 0.009,
level-0 commitment 0.626, front end 0.919, opening 0.141), proof 465,840 to 472,464 bytes, verifier
17.5 ms (parse 0.1, front end 1.1, opening 16.3). Flock's ranked profile on the same machine: 2.12 to
2.28 s in clean runs, 436,559 bytes, verifier 2 to 3 ms. The machine was loaded; a quiet rerun is owed.

**Requirement added by the user** (`../BAR.md`): every proof at most Flock's 436,559 bytes, the prover no
slower, the verifier faster.

**Where the bytes are** (`protocol/q_shape.out`, 471,779 in the model): level 0 241.7 KB (cells 138.8,
salts 4.3, Merkle siblings 98.6); the six later trees 216.3 KB (cells 94.6, salts 10.8, siblings 110.9);
everything else 13.8 KB. The later levels cost almost as much as level 0 because unique decoding needs
about 115 queries at each of them, and three small oracles (`W2`, `G2`, `G_a`) each pay their own Merkle
paths.

**Model of the changes** (`q_shape2.py`, `q_shape2.out`, `q_shape2_ld.out`; estimates, distinct query
draws, "max" = largest of 60 simulated draws; summed ledger at 2^-100 with per-term proof-of-work):

| change | level-0 rate | proof, mean / max | proof-of-work | prover |
|---|---|---:|---|---|
| today | 0.6 | 466,948 / 470,080 (at lam 86) | 16 bits x 4, 0.004 s | 1.82 s |
| (A) `G2` in `W2`'s tree, `G_a` in the last level's tree | 0.6 | 439,297 / 441,728 | same | unchanged |
| (A) + 18 bits at every query round | 0.6 | 430,019 / 432,800 | 0.017 s | +0.013 s |
| (A) + 20 bits at level 0, 18 later | 0.6 | 423,876 / 426,256 | 0.030 s | +0.026 s |
| (A) + (B) later levels list-decoded, caps (4,6,8) | 0.6 | 389,874 / 392,136 | 0.004 s | about +0.002 s |
| (A) + (B), 20 bits at level 0, 16 later, caps (4,6,8) | 2/3 | 426,275 / 428,664 | 0.020 s | about -0.04 s |

(A) merges the two blinder oracles into trees that already exist: they live on the same domains and are
read at the same positions, so only their salts and Merkle paths disappear. (B) is the hybrid of
`evidence/LD_STUDY`: level 0 and `W2` stay in unique decoding, the later levels are list-decoded below
the Johnson radius with one out-of-domain answer per switch, masked by a private `W2` cell, and a few
bits of proof-of-work before each later-level fold challenge (9 to 12 bits at level 1, less after; a few
thousand hashes in all). Later-level queries fall from 115/116/114 to about 84/81/70. Both are protocol
changes and both are unproved; (B) is a larger one (new step N13 in `protocol/`).

**Verifier, done and measured end to end:** with Coordinator 1's faster opening check in place the whole
verifier takes 3.4 ms (median of 11 full-size proofs, 3.3 to 4.1 ms, loaded machine) against 17.5 ms
(`e2e/NOTES.md` addendum). Flock's takes 2 to 3 ms.

**Work started:** specification v0.4 with profiles U06, H06 and H23 (`protocol/`); verifier profiling and
then the opening and verifier changes (Coordinator 1's workers, `rust/bizook-pk`); commitment path speed
(leaf hashing fused into the transform pass, a faster generator for salts and pads, rate 2/3) in
`commit/`. Nothing in this section is a result until the end-to-end program is rebuilt and rerun.

## 5. What has to be built for a prover

1. The 4-in-3 circuit: slot layout matching Flock's constant-`b` pattern, a checker against a
   reference compression, the XOR-circuit adjoint for the triple, and a NEON witness generator that
   emits `z`, `a`, `b` and the lincheck stripes in Flock's formats.
2. Shared challenges for the three zero-checks. Flock's zero-check kernel samples its challenges
   itself through the `Challenger` trait, so an adapter can supply them: three provers handing a
   baton to each other at every round, the challenge derived from all three messages. The same
   adapter is where the masks are added to the messages before they enter the transcript.
   **Status:** the adapter exists and is correct (`q_lock.rs`, section 3b). Still to do: combine the three
   messages with the weights `eq(tau_hi, k)` so that the transcript carries the one padded instance's
   messages, add the two rounds over the sub-instance index, add the masks, and give each sub-instance
   its own pre-faulted buffers (today's cost: +0.04 to +0.17 s).
3. The three z-folds for the lincheck claims through Flock's stripe kernel, and the reduction of the
   six claims to one hidden linear claim.
4. The commitment (the benchmark's code, plus pads from real randomness and a proper salted leaf).
5. Bizook's opening for this layout, from the statistics Flock's kernels already return
   (`ProveCore::s_hat_v_ab`, `s_hat_v_c`), then the later levels and the blinded terminal.
6. The verifier, and tests: false witness, tampered proof, wrong block count.

## 6. Files

- `q_bench.rs`, `q_commit2.rs` (and the earlier `q_commit.rs`), `q_leaf.rs`, `q_merkle.rs`: benchmark and
  check programs (examples of `flock-prover` in the scratch copy of the Apple tree). `q_sizes2.py`: proof sizes with per-term
  proof-of-work accounting (supersedes `q_sizes.py`, kept for the record). `q_grind.rs`: proof-of-work cost with
  Flock's own routine.
  `q_lock.rs`: the three front ends in lockstep on one transcript, with a check against single-instance runs.
- `bizook_blake3_leafn_codegen.c`, `bizook_blake3_leafn_macos.S`: the leaf-hashing kernel for 32-lane leaves.
- `apple_tree_scratch.patch`: every change made to the Apple tree (`Layr-Labs/flock-challenge` at
  `13f9c4b2`, the copy under `/private/tmp/flock_apple/build`): the `ranked_m` gate helper, two
  functions of the transform made public, the twiddle table limit raised to 2^21, a benchmark-only
  switch `Q_SKIP_L0_COMMIT`, the BLAKE3 setup's lincheck circuit made public, and the leaf kernel's wiring
  (`merkle_tree_leafn`, a scalar reference).
- `raw/`: outputs, the single-thread environment (`env1t.sh`), the phase parser.

Reproduce, from the scratch copy: `source raw/env1t.sh; FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1
target/release/examples/q_bench 7 r06 1 32` and `target/release/examples/flock_cmp 18 fast 7 blake3 blake3`.
