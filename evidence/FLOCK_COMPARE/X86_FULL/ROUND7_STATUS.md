# Round 7 status ledger (2026-12-06; coordinator-owned; workers do not edit)

User order (2026-12-06): work on the bench server (benchmarks and Lean); get Zook, with zero knowledge, faster than the
latest x86 leader of the Flock challenge; pull the latest challenge work and check what applies. At most 3 samples per arm.

## Target (measured today, same session, matched harness, 2 warm-ups + 3 trials, every proof verified)

| Prover | Commit / build | Median (s), two rounds | Largest proof (B) | ZK | Security |
|---|---|---|---|---|---|
| Flock control | 4e7f729f | 0.143952 / 0.144537 | 437,519 | no | Flock 100-bit profile |
| Flock leader (official x86 rank 1 since 2026-12-02 22:21 UTC; 0.104870 s on the runner) | e019293e | 0.134797 / 0.135174 | see logs | no | Flock 100-bit profile |
| Zook | zx8-match | 0.168396 / 0.167285 | see logs | yes | 100.789 bits, model only |

Zook is 1.25x slower than the leader; about 33.5 ms to close. Verifier times not measured in this batch.
In-process medians of the existing Zook builds, same session (3 proofs each): zx7-small 0.1634, zx8-commit (T11) 0.1589,
zx8-util (T12) 0.1555, zx7-grind 0.16x (see log), zx8-cf 0.16x. zx8-util `test`, `false`, `sparse-test`: PASS.
Stage medians, zx8-util: witness 32.7-33.6, pass 2 31.7, zero-check 59.0 (round one 27.5, round two 16.4-19.5,
rounds 3+ 15.5-17.3), z-fold 8.2, tail 1.4, opening 20.2 ms.
Logs: server `~/night/logs/` (copied to `logs/round7/` when the round closes).

## Tasks

| Task | Owner | Status | Artifact | Outcome |
|---|---|---|---|---|
| R7-0 baseline with the new leader | coordinator | done | this file | table above |
| R7-L Lean on the server | coordinator | done | `/ram/zook`, `~/night/lean-setup-ram.sh` | full build 4,134 jobs, 166 s |
| R7-A merge of T11 + T12 into one build | worker A | running | `~/zx9`, `ZX9_MERGE.md`, `src/zx9/` | pending |
| R7-B Zook's hooks on the leader's Flock tree (e019293e) | worker B | running | `~/zx9-lead`, `LEADER_PORT.md` | pending |
| R7-C zero-knowledge-off cost experiments (user's pasted list) | worker C | running | `~/zx9-nozk`, `ZK_OFF.md` | pending |
| R7-D back end: z-fold and opening | worker D | NOT RUN (cut off by the usage limit minutes after start, 2026-12-06; no result) | `~/zx9-back`, `BACK_END.md`, `src/zx9-back/` | pending |
| R7-E harness boundary (about 5 ms that Flock does not pay) | worker E | NOT RUN (cut off by the usage limit minutes after start, 2026-12-06; no result) | `~/zx9-harn`, `HARNESS_GAP.md`, `src/zx9-harn/` | pending |
| R7-F first-round AG kernel | worker F | NOT RUN (cut off by the usage limit minutes after start, 2026-12-06; no result) | `~/zx9-ag`, `AG_KERNEL2.md`, `src/zx9-ag/` | pending |

## Where the gap is (coordinator, 2026-12-06 21:27 CET; measured stage marks, one instrumented proof each unless noted)

Leader e019293e, warm proofs (`~/night/logs/marks-fcm-lead.err`): witness + seed/top pass 38.0-38.7 ms, deep pass 40.2,
zero-check 43.1 (round one 9.4 with both arms in parallel, round two 18.0, rounds 3+ 15.7), lincheck 6.1, opening 8.1
(first fold 2.7 ms over 512 MiB); whole proof 136.7 ms. Its round-one AB transform is precomputed inside the witness pass,
so its "round one" is only the weighted sum.
Zook zx8-util, median of 3 proofs: witness 32.7, pass 2 32.8, zero-check 60.9 (round one 27.2-28.3, round two 16.4-17.2,
rounds 3+ 15.5-17.3), z-fold 8.2, tail 1.6, opening 19.7; whole proof 157.6 ms. zx8-match in-process 162.7 ms against
167.3-168.4 ms under the harness: the boundary costs Zook about 5 ms and Flock about none.

| Piece | Leader (ms) | Zook zx8-util (ms) | Zook minus leader |
|---|---|---|---|
| Witness + commitment + first zero-check round (the leader's first-round transform is inside its witness pass) | 87.9 | 92.9 | +5.0 |
| Zero-check rounds 2 and later | 33.7 (4 quarters) | 32-34 (3 quarters) | about 0; with the leader's kernels Zook's 3 quarters should cost about 25 (estimate) |
| After the zero-check: lincheck or z-fold + tail, and the opening | 14.2 | 29.5 | +15.3 |
| Harness boundary | about 0 | about 5 | +5 |

Corrections to earlier coordinator statements: (1) AG skip is NOT an open option worth another 10.8 ms; it has been in
every Zook build since zx6-comb, and the 27 ms first round above is the AG kernel. (2) "Round one +18 ms" overstated the
front-end gap, because the leader pays for its first round inside witness generation; the like-for-like front difference
is about +5 ms. The back end and the harness boundary are the larger part of the gap.

Estimated reach if every running task delivers (estimates, not measurements): merge -6 to -8, leader kernels -5 to -7,
harness -3 to -5, back end -4 to -7, AG kernel -2 to -5: 168.4 -> about 137 to 148 ms against the leader's 134.8.
Beating the leader needs every item at the top of its range or one more idea; that is the honest forecast today.

Checked and closed today without a build: a faster Merkle hash (AES-based, VAES) is not clearly faster than 16-way BLAKE3 at
512 bits on this CPU (counted about 0.31 cycles per byte for the AES rounds alone, before mixing and load costs, against
about 0.43 for BLAKE3 as measured in COMMIT_EFF.md), so at best a small gain, and it would add a hash assumption; not pursued; regenerating a and b instead of storing them (REGEN_AB.md, rejected Nov 30); carry-save circuit (rejected
Nov 30); a tighter circuit packing needs a non-power-of-two layout (16 compressions in 11 of 16 slots, about -8% of rows)
and a full circuit rewrite, not attempted.

## December 6 recovery and same-session measurements

The detached jobs had finished. The combined T11/T12 worker `zx9` reached the paired pass on its owning pool worker and took the fallback for a non-owner. Its canonical proof matched `zx7-small` byte for byte. Honest, false-witness, sparse and input-source tests passed. The server retained the build, and the [source snapshot](src/round7/zx9-source.tgz) and [gate logs](logs/round7/recovery/recovered-gates.tgz) are archived here.

Measured under the matched harness on this server, 16 threads, two warm-ups and three trials per arm. Each proof verified.

| Build | Median ms | Trial range ms | Largest proof, bytes |
|---|---:|---:|---:|
| Flock leader e019293e | 135.226 | 134.725–136.381 | 437,615 |
| Zook zx8-match, ZK on | 170.074 | 166.416–173.751 | 471,360 |
| Zook zx9, ZK on | 154.205 | 153.641–155.348 | 472,352 |

The 15.87 ms gain over zx8-match includes the worker's closed-form input handling and a second internal warm-up before the timed proof. In a separate control, restoring serial inputs and one internal warm-up gave zx9 162.304 ms against zx8-match 168.122 ms. Both arms verified. The packed protocol retains its previous modeled security and statement scope. Harness verification uses each system's verifier. [Scores and raw logs](logs/round7/recovery/results.tgz), [worker control and follow-up logs](logs/round7/recovery/followups.tgz).

### Cost of hiding, in-process, zx8-match-derived diagnostic build

Two warm-ups and three measured trials per mode. In the fixed-input session all arms used the same sequence and independent prover randomness. Every timed proof verified and no measured trial triggered the disturbance flag. Mode 0 matched the reference proof. Honest, false-witness and sparse tests passed for the altered modes, including the disclosed-claim tamper checks. These are experimental protocols with no new end-to-end soundness theorem.

| Mode | Median total ms | Opening ms | Verifier ms | Proof bytes (observed) |
|---|---:|---:|---:|---:|
| 0, ZK on | 161.0 | 24.8 | 4.5 | 469,252–471,756 |
| 1, unsalted leaves | 156.8 | 23.6 | 4.6 | 456,836–458,408 |
| 2, unsalted plus disclosed claims, no masks/pads/W2 | 156.8 | 22.8 | 3.8 | 436,716–439,556 |
| 3, mode 2 with 350/172/127/121 queries and 12-bit grinding at each level | 155.9 | 24.4 | 4.0 | 476,556–477,928 |

An earlier independent-input session gave 159.8/158.9/155.6 ms in modes 0/1/2 and openings of 23.2/23.3/22.5 ms. Both sessions show a 4.2 ms median difference between the ZK and fully revealed protocols. The division between unsalting and disclosing the claims varied. The retune's 0.9 ms advantage in the fixed-input session is within trial spread. The mode 3 default in the first session actually used mode 2's parameters. Only the explicit override in the second session tests a retune. Its full security ledger and worst-case proof cap remain unverified. [Fixed-input driver](src/round7/paired-diagnostic.sh), [diagnostic sources](src/round7/zk-diagnostic-sources.tgz), [raw logs](logs/round7/recovery/followups.tgz).

A ZK-on candidate fused addition of the folded kernel with its layout permutation. The canonical proof matched, and honest, false-witness and sparse tests passed. In-process medians with two warm-ups and three trials were 153.6 ms for zx9 and 154.0 ms with fusion. Opening medians were 20.3 and 20.5 ms. No measured gain. [Patch script and logs](logs/round7/recovery/followups.tgz).

The port of Zook to Flock e019293e was then combined with the full zx9 worker. The build passed the honest, false and sparse checks and reproduced the original canonical bytes. In a new matched-harness comparison (2 + 3 trials each), the combined worker took 154.272 ms versus zx9 at 153.118 ms. The leader port supplied no measured advantage in this configuration. [Assembly and run script](src/round7/combined-worker.sh).

Two additional ZK-on screens completed on the same host.

- The existing T9 query/grinding profile integrated with zx9 passed the three correctness gates and reproduced the zx7-grind canonical bytes. It measured 152.579 ms vs zx9 at 155.523 ms under the matched harness, three trials per arm. Largest observed proof 478,008 B. The existing ledger models 100.562 bits and 495,232 B maximum. These parameter changes use a different verifier profile. [Assembly and run script](src/round7/grinding-worker.sh), [scores and correctness logs for the leader port and T9](logs/round7/recovery/variants.tgz), [profile model](src/t9/grind_profile_output.txt).
- An explicit three-input XOR tree over the eight GFNI results in the first AG round reproduced the baseline proof and passed the three correctness tests. In the instrumented, in-process three-trial screen, total increased from 153.8 to 156.4 ms. The median of the last three round-one URM marks increased from 27.27 to 27.76 ms. No adoption. [Kernel change and run script](src/round7/ag-ternary.sh).

**Final same-session result.** Flock e019293e 134.537 ms (438,159 B), zx9 153.561 ms (470,140 B), zx9-grinding 154.000 ms (476,136 B). Two warm-ups, three measured trials per build. Each score reports verified. The T9 gain did not repeat on the integrated worker. Keep zx9 as the ZK-on incumbent, 19.024 ms or 14.1% behind Flock here. Every resumed job finished and released the lock. [Final scores, raw logs and AG timings](logs/round7/recovery/final.tgz), [final comparison script](src/round7/finish-comparison.sh).


## December 7, 11:35 CET: user order "make Zook without ZK faster"; server unreachable (coordinator; no new measurement)

Starting point (measured Dec 6, PARITY.md): ZK-off `zx10-pruned` 148.463 ms against Flock e019293e 135.340 ms, 13.1 ms short.
Its stage medians (in-process, 3 proofs, `logs/parity/opening-and-kernel.tgz`, zx10-domain mode 3): witness 32.6, commitment
27.7, zero-check 58.6, z-fold 8.3, tail 1.4, opening 18.9 (L0 fold || kernel 6.8, L1 kernel update 2.9, L1 encode 2.5,
L1 fold 1.8, L2 1.9, grinding about 0.6).
Tasks D (z-fold and opening) and F (AG kernel) never ran and are still the untested items; E's subject (harness boundary)
was largely taken by zx9 (closed-form inputs, second warm-up). SSH to ec2-3-79-112-150 timed out three times at 11:31-11:34
CET (port 22 closed from this network); no server work is possible until the address or the firewall rule is renewed.
Next, in order, once the server answers (estimates, not measurements): z-fold to Flock's per-bit rate (-3), sparse L1
kernel update and L1 fold (-3), L0 fold toward the memory floor (-2), AG kernel scheduling (-2 to -5), and a diagnosis of
why the leader's faster round 2-5 kernels gave Zook nothing (expected -5 to -7 from the per-row rates).

## Round 8 (2026-12-07 12:10 CET): ZK-off speed work started on the new address (no result yet)

Server back at ec2-3-77-37-194 (fresh boot 11:04 UTC, container restarted). Base for all three: `~/zx10-pruned` (ZK off).

| Task | Tree | Note | Status |
|---|---|---|---|
| R8-D z-fold and opening | `~/zx11-back` | `BACK_END.md` | running |
| R8-B why the leader's round 2-5 kernels gave Zook nothing; make them apply | `~/zx11-lead` | `LEADER_ROUNDS.md` | running |
| R8-F AG first-round kernel (scheduling, dead-word skip, thread placement) | `~/zx11-ag` | `AG_KERNEL2.md` | running |

Then: merge the patches that pass their gates into one build and run the matched comparison against Flock e019293e
(2 warm-ups + 3 trials), with verifier times for both.

### Round 8 decisions (2026-12-07, after R8-B reported and a review note from the user)

- R8-B closed: cause found, no gain (LEADER_ROUNDS.md). The leader's round 2-5 gain needs its own row layout; on Zook's
  layout its code runs at the control's speed. Reopen only with a cheap way to produce and consume that layout; ceiling 3.9 ms.
- AG kernel: the dead-word and constant-row skip is NOT open. T9.md section 5 rejected it by count on Nov 30 (at most
  0.8 ms before repacking). The coordinator's R8-F brief listed it as open by mistake; worker F was told to drop it.
- Rule for every further change: write down the milliseconds needed, the work removed (counted) and the work moved
  elsewhere before building; one cheap decisive test before any rewrite; adopt only with identical proof bytes and a
  same-session end-to-end gain beyond the trial spread. Gains inside the spread do not count toward the 13.1 ms.
- Main bet: z-fold and opening (R8-D). Matching Flock's 8.1 ms opening would give about 10.8 ms of the 13.1 needed.

### R8-D result (2026-12-07, measured; details BACK_END.md)

Host is in its faster state today, so compare only within this session. Matched harness, 2 warm-ups + 3 trials, verified:
Flock e019293e 110.72 ms; ZK-off `zx10-pruned` 127.70 / 126.83 ms; ZK-off `zx11-back` 124.01 / 124.67 ms. Gain about
2.9 ms; gap to Flock 13.6 ms. Opening 17.2-17.5 -> 14.6-14.8 ms; z-fold unchanged at 7.1-7.4 ms (floor about 3.9; the
coordinator's "1.8x per bit against Flock" premise was wrong: Flock folds 353 MiB, Zook 361 MiB). Proof bytes identical to
zx10-pruned in both modes; test/false/sparse PASS. Only the 512-bit kernel-table load is proven end to end alone (about
4 ms when switched off); five smaller changes are inside the spread. Open lead (estimate, not built): huge pages for the
witness buffers only, about 2 ms. `zx11-back` is the new ZK-off incumbent.

### R8-F result and Round 8 close (2026-12-07, measured; details AG_KERNEL2.md)

AG kernel: no adoption. One thread in cache 2.17 -> 1.91 ns per word pair with hand-written assembly, but at 16 threads the
incumbent is 15.90 ms, assembly variants 16.0-16.7, best intrinsics variant 15.03 (3 repetitions each; counted saving about
0.4 ms, below the 2 ms rule, not integrated). Counted: 11.87 vector ops per word pair, two-port bound 5.94 cycles, the core
spends about 7.5; 1.0-1.4 of the 4.0 logic ops land on the GFNI port regardless of order. The 9/7 thread split is slower
(round one 24.9-26.9 against 22.3-23.3 ms). A real gain needs a different code.

Round 8 outcome: ZK-off incumbent `zx11-back` 124.0 / 124.7 ms against Flock e019293e 110.7 ms, same session: 13.6 ms
(12%) behind. Of the three tuning targets, one returned 2.9 ms, two returned nothing. Tuning of this design is exhausted
by the rule set today; the one unbuilt lead is huge pages for the witness buffers only (about 2 ms, estimate).
