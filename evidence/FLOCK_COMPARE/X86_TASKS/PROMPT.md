# Work order: screens and counts for the Zook x86 backlog

You are working in the repository `/Users/zitek/Documents/GitHub/bizook`, with shell access to one benchmark
server. Your job is to work through the tasks below, in order. Each ends with a one-page note and a verdict.

The work has two stages. In Stage A (T0 to T5) you measure, count and build stand-alone screens. In Stage B
you may change the circuit and the parameters, which is where most of the remaining improvement is, under
the conditions written there. You never make a change that needs a new argument for why the system is
secure; for those you deliver the evidence and stop.

## What this is about

Zook is a zero-knowledge prover. The benchmark proves 2^18 BLAKE3 compressions on one AWS machine and is
compared with Flock, a faster prover without zero knowledge. The owner wants Zook to reach 1.5 times Flock's
throughput. It is far from that:

| Session | Flock | Zook | Note |
|---|---|---|---|
| November 29 | 0.1166 s | 0.1585 / 0.1577 s | build in `~/zx3` on the server |
| November 30, after the instance was restarted | 0.1421 s | 0.1837 / 0.1832 s | build in `~/zx4`, the current best |

Both programs became about 20% slower after the restart and nobody knows why. Never compare a number from
one session with a number from another.

The tasks below test ideas that might remove 10 ms or more. Most ideas will fail. A clear "this does not
work, and here is the measurement" is a good result.

## Read first, in this order

1. `evidence/FLOCK_COMPARE/CURRENT_STATE.md`, from the heading "x86 pipeline rework measured" to the end.
2. `evidence/FLOCK_COMPARE/X86_REDESIGN/PRIORITIES.txt` (the backlog these tasks come from).
3. `evidence/FLOCK_COMPARE/X86_PIPELINE/README.md` and `evidence/FLOCK_COMPARE/X86_REDESIGN/README.md`.
4. `evidence/FLOCK_COMPARE/X86_TASKS/STATUS.md` if it exists. Continue from the first task not marked done.

## Rules

1. **Report what happened.** Separate measured numbers from estimates in every sentence that contains one.
   If a test fails, say so and include the output. Do not round a failure into a success.
2. **Changes to the circuit, parameters or verifier happen only in Stage B, under its conditions.** In
   Stage A, screens are separate example programs and the prover stays as it is: if you touch prover code
   there, the fixed-input proof must stay byte-identical to `/work/zx4/final.proof` (475,712 bytes,
   SHA-256 `be7d5df76ac49ab318ba5cc86ae672d789ac089e5b79506c7f0ad2e8a12510a9`), or you undo the change.
3. **Server boundaries.** Write only in `~/zx5` (you create it), in Stage B copies named `~/zx5-<name>`,
   and in `~/gap` where T2 says so. Do not edit anything in `~/zx`, `~/zxtree`, `~/zx-reassess`, `~/zx3`,
   `~/zx4` or `~/fcm`; running their programs is fine. Do not reboot, stop or resize the instance, start
   new AWS resources, or submit anything to the Flock challenge.
4. **Repository boundaries.** Write only under `evidence/FLOCK_COMPARE/X86_TASKS/`, plus appended sections
   in `CURRENT_STATE.md`. Do not edit other people's files. No `git commit`, `push`, `checkout`, `stash`,
   `reset` or `clean`. No `rm -rf` with wildcards.
5. **Privacy.** Do not put the owner's name, e-mail, server address or project details into any request to
   an outside service. Fetching public papers and public repositories is fine.
6. **Names and claims.** The project is called Zook; do not use older names you may see in files. ePrint
   2026/391 ("Zero-Knowledge IOPPs for Constrained Interleaved Codes") is the Zook paper itself, not outside
   literature; there is no copy in the repository, so do not quote it. The "100.78-bit" figure is a sizing
   model, not a security proof. Do not write that anything is proven secure.
7. **Do not redo finished experiments.** Already tested without gain: huge pages, replacing the NTT kernel
   alone, prefetch hints, larger inverse-table image counts, the direct 11-stage projection, the GFNI
   projection variants, the opening map/Gram switches, 8/12/16-thread tuning, and the KS5/6/7 synthetic
   screen. Details are in the two READMEs.
8. **Stay visible.** While waiting on a build or a run, write a one-line status at least every few minutes.
   Do not sit in a long silent wait.
9. **When blocked, record it and move on.** ePrint refuses automated PDF downloads; do not work around
   that. If something needs a decision or access you do not have, write it in the task's note and go to
   the next task.

## Subagents

Use subagents as much as you like; there is no limit on how many or how often. Good uses: reading the
paper and the sources, writing a screen while you run another task, the arithmetic tasks (T3, T4, T5),
and an independent check of a note before you record its verdict.

- A subagent knows only what you tell it. Give it the goal, the files to read, and the rules above; the
  rules bind it as they bind you.
- The server has one job at a time when timing. Builds and correctness tests may overlap, but never
  start a timed run (`run.sh time`, a screen's timing, `membw`, the Flock reference) while anything else
  is running there. Check `uptime` first; the load should be near zero.
- You stay responsible for what goes into a note. Check a subagent's numbers against its log before you
  write them down.

## Server

```
ssh -i ~/Desktop/bench-epfl.pem -o StrictHostKeyChecking=yes \
    -o HostKeyAlias=ec2-3-77-154-20.eu-central-1.compute.amazonaws.com \
    ec2-user@ec2-3-121-211-105.eu-central-1.compute.amazonaws.com '<command>'
```

The `HostKeyAlias` is there because the machine kept its host key when its address changed. If the
connection fails, stop and ask for the current address.

- Everything is built and run inside the Docker container `bench`:
  `docker exec bench bash -lc "<command>"`. The host's home directory is `/work` inside it. If the container
  is stopped, `docker start bench`.
- To run something long over ssh, detach it and poll:
  `(nohup docker exec bench bash -lc "<command>" > ~/zx5/logs/<name>.log 2>&1 < /dev/null &)`.
- For anything longer than one command, write a script under `~/zx5/` and run that; nested quotes over
  ssh break easily. Copy files with `scp` using the same `-i` and `-o` options.
- Check builds for lines starting with `error`, not only the last line.
- Files created through the container belong to root; use `sudo chown` on the host if you need to.
- `perf` works on the host with `-e cpu-clock`.

Set up once. Run these five commands inside the container, one at a time:

```
cp -a /work/zx4 /work/zx5 && mkdir -p /work/zx5/logs
grep -rl "/work/zx4" /work/zx5/src | xargs sed -i 's#/work/zx4#/work/zx5#g'
/work/zx5/src/run.sh build
/work/zx5/src/run.sh vector /work/zx5/vec.proof
cmp /work/zx5/vec.proof /work/zx4/final.proof     # must be identical before you measure anything
```

Use only `/work/zx5/src/run.sh`; the other scripts copied into `~/zx5` still point at `~/zx4`.

Always run the prover through `run.sh`; it sets the environment the binary needs.
`run.sh time N` prints per-stage medians. Add `Q_WARM=5` for warm-ups, `ZC_STAGE_CPU=1` for CPU per stage,
`FLOCK_ZC_TIMING=1` for the zero-check rounds. A valid timing run ends with
`all proofs verified, all self-checks true: true`.

Flock reference, about three minutes:
`cd /work/fcm && BLAKE3_WARMUP_RUNS=5 BLAKE3_RUNS=20 FLOCK_REQUIRE_SANDBOX=1 ./benchmark.sh`

Stand-alone screens go in `/work/zx5/tree/crates/flock-prover/examples/<name>.rs` and build with

```
cd /work/zx5/tree && RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 \
  cargo +1.97.0 build --offline --profile challenge -p flock-prover --example <name>
```

`evidence/FLOCK_COMPARE/X86_REDESIGN/qskip_screen.rs` is an earlier screen you can use as a template.

## T0. Find out what changed on the host

Do this first; it decides how much the later numbers can be trusted.

1. Record `uname -r`, `uptime -s`, `journalctl -b -1 -k | head -1` (kernel of the previous boot),
   `cat /proc/cmdline`, `cat /sys/kernel/mm/transparent_hugepage/enabled`.
2. Run `~/membw 16 192` three times and `~/membw 8 192` once. On November 29 it reported about 90 GB/s
   read, 70 GB/s regular write and 155 GB/s non-temporal write at 16 threads.
3. Run `Q_WARM=5 /work/zx3/src/run.sh time 21` and `Q_WARM=5 /work/zx5/src/run.sh time 21`. During one of
   them, sample `grep "cpu MHz" /proc/cpuinfo | sort | uniq -c` three times and run `vmstat 1 10`; note
   the `st` (steal) column.
4. Run the Flock reference once and record its median, so today's session has all three numbers.

Note `T0-host.md`: a table of stage medians (witness, commitment, zero-check, opening, total) for
November 29 (49.7, 28.6, 37.5, 27.2, 157.7 ms), this morning (63.6, 31.7, 45.5, 30.7, 187.2 ms) and now;
the diagnostics; and one sentence: either the cause, or "cause not found". Do not try to fix the host.

## T1. Screen the AG skip

Background: the largest single cost is the first zero-check round. The paper "Speeding up Sumcheck using
Algebraic Geometry" replaces its code. Open copy of the paper and data:
`https://github.com/succinctlabs/AG-skip-Verification-Certificate` (`F2_human_audit/paper.pdf`; sections
1.2, 2.3, 4.4 and Appendix A.2 to A.3 are the relevant ones). The definitions below are all you need to
implement the screen; you need the repository for the 222 row masks of `R`.

**The product.** `R` is a 222 x 64 binary matrix, given as 222 `u64` row masks; rows 0 to 63 are the
identity. For a 64-bit word `a` define `u0 = a`, and `u1`, `u2`, `u3` by: bit `i` of `u1` is the parity of
`a & R[64+i]` (64 bits); bit `i` of `u2` is the parity of `a & R[128+i]` (64 bits); bit `i` of `u3` is the
parity of `a & R[192+i]` (30 bits). Define `v0..v3` the same way from `b`. Then

```
p1 = (u0 & v1) ^ (u1 & v0)
p2 = (u0 & v2) ^ (u1 & v1) ^ (u2 & v0)
p3 = ((u0 & v3) ^ (u1 & v2) ^ (u2 & v1) ^ (u3 & v0)) & 0x3FFFFFFF
```

The 158 bits `(p1, p2, p3)` are the "suffix". Confirm the row order against the repository; if it says
otherwise, follow it and write down the difference.

**The sum to compute.** Words come in groups of 128 consecutive words; group `g` has a weight `w_g`, a
random field element (`flock_core::field::F128`). For suffix position `s`, let `V[g][s]` be the 128-bit
value whose bit `j` is suffix bit `s` of word `j` of the group, read as an `F128` (`lo` = bits 0 to 63).
The result is 158 field elements: `acc[s]` = sum over `g` of `w_g * V[g][s]`.

Steps:

1. Scalar reference `ag_product(a, b)` exactly as above, bit by bit. Test: it is symmetric in `a`, `b`
   and linear in each argument, on 10,000 random inputs. SageMath is not installed; do not install it.
   Write "certificate not re-run" in the note.
2. Kernel, variant "streamed": for each group, (a) compute `u1, u2, u3` for every word with three byte
   tables built from the row masks (8 lookups per table per word), then the products; (b) turn the
   128 x 158 bit matrix into the 158 values `V[g][s]`, first with the simplest correct code, then
   vectorized (8 x 8 bit transposes; `tr8` in `~/zx5/src/q4_triple.rs` is one); (c) one call
   `flock_core::ntt::AdditiveNttF128::zook_add_scaled(&mut acc, &V, w_g)`. Run groups in parallel with
   rayon, one `acc` per thread, combined at the end. If the vectorized transpose is still wrong after a
   few attempts, keep the simple one, time that, and say so in the note.
3. Variant "stored": phase 1 writes `p1, p2, p3` for every word to memory, phase 2 reads them and does
   (b) and (c). Time the phases separately.
4. Correctness: on 4,096 random groups the kernel's 158 results equal the scalar reference.
5. Timing at full size: 393,216 groups, that is 50,331,648 words in each of `a` and `b`, random data
   created outside the timed part. Set the thread count with `RAYON_NUM_THREADS`. Do 2 warm-ups and 7
   measured runs at 16 threads and at 8; report median, minimum and maximum. Also report, on one thread
   with data that fits in cache, nanoseconds per word for the table step, the products, the transpose
   and the accumulation.
6. Control, same session, same threads:
   - `W2` = median "witness" of `ZC_P1_MODE=9 ZC_GEN_DIAG=2 /work/zx5/src/run.sh time 7`
   - `W3` = median "witness" of `ZC_P1_MODE=9 ZC_GEN_DIAG=3 /work/zx5/src/run.sh time 7`
   - `X` = the median of the "round1 AB" milliseconds printed by
     `FLOCK_ZC_TIMING=1 /work/zx5/src/run.sh time 7` (one line per proof; skip the warm-ups)
   - control = `(W2 - W3) + 9 * X / 16`. `W2 - W3` is the projection; round one's AB part runs on about 9
     of the 16 threads. (The two diagnostic runs print `true: false`; that is expected, they are
     timing-only and their totals are not results.)

Verdict in `T1-ag-skip.md`: saving = control minus the streamed kernel's 16-thread median.
At least 10 ms: "passes the first screen". Less: "inconclusive", not "rejected"; your kernel is a first
attempt, so include the per-step nanoseconds so a reader can see which step dominates. Either way, do
not wire it into the prover (that is a protocol change). Record the verdict and go on to T2.

## T2. Where the opening's time goes, next to Flock's

1. From a `ZC_STAGE_CPU=1 /work/zx5/src/run.sh time 21` run, copy the "opening detail" list and group it:
   work on the whole level-0 message; building and hashing the level-1 oracle; query answers and kernel
   updates; grinding; levels 2 and 3 and the terminal step.
2. Flock: copy `evidence/FLOCK_COMPARE/X86_ZOOK/tools/wtime.py` to `~/gap/` and run, inside the container,
   `python3 /work/gap/wtime.py /work/fcm/target/challenge-candidate/challenge/flock-benchmark-worker 1`.
   The worker's timing marks land in `/work/gap/w1.err`. Extract the marks from "open: begin" to
   "open: returned".
3. Count for both: queries per level, number and size of committed oracles after the first, bytes hashed.
   Flock's parameters are in `/work/fcm/crates/flock-core/configs/ligerito/m32_fast.toml`; Zook's are in
   `~/zx5/src/pk/qopen_params.rs`.

Note `T2-opening.md`: the two lists side by side and the counts. No design proposal and no code change.

## T3. Query-count arithmetic

Arithmetic only. Use `evidence/FLOCK_COMPARE/X86_REASSESS/parameter-model/model.py`
(`python3 -I -B model.py`). Read how it derives the 320 level-0 queries. Then recompute the level-0 query
count with the per-query factor `sqrt(rate) + eta` in place of `(1 + rate) / 2`, for `eta` = 0, 0.01, 0.02,
keeping everything else. Report queries, expected proof bytes and maximum proof bytes for the current
domain (nine sixteenths) and for eight sixteenths. If the model's formula does not have that form, write
down what it is and stop this task there.

Note `T3-queries.md`: the table, headed "arithmetic what-if; no theorem has been matched to it; not a
parameter proposal". List as blocked: matching a theorem (needs the Zook paper from the owner) and the
decision whether list decoding is allowed in the benchmarked profile (the owner's).

## T4. Count the reread between round two and rounds 3 to 5

Read `zerocheck.rs` (around lines 900 to 1300) and `zerocheck/multilinear/three_var.rs` in
`~/zx5/tree/crates/flock-core/src/`. For one 64-bit word of each packed table, write down: what round two
computes from it, what the rounds 3-to-5 pass reads again (bytes), and what would have to be kept from
round two to avoid that read (bytes). Note `T4-reread.md`: the count and a verdict. If keeping costs more
bytes than rereading, the verdict is "rejected by count".

## T5. Two quick counts

Using the control from T1: the earlier screen found a 5-variable skip 20.7% cheaper in the projection
alone, and the carry-aligned circuit was estimated to save 18 to 25% of projection lookups. Multiply each
by today's projection time `W2 - W3`. Note `T5-small.md`: the two upper bounds, and "parked: below 10 ms
before added work" if that is what they show. Do not build either here; B2 says when the second one
may be built.

## Stage B. Changing the circuit or the parameters

The owner allows changes to the circuit and to the parameters, on two conditions: the proof stays under
500,000 bytes and the security target stays above 100 bits.

These changes are also where a mistake cannot be seen. A prover and a verifier that agree with each other
pass every test in this repository even if the change made the system insecure. The only security check
you can run is the sizing model. So you may make such a change only if all three hold:

1. A Stage A note, or a rerun of the sweep in B1, shows a gain you expect to be able to measure.
2. The change only alters values that the sizing model already takes as inputs, the model reports at
   least 100 bits and a maximum proof size under 500,000 bytes, and you did not change the model's
   formulas.
3. It needs no new reason for the system to be sound or zero-knowledge. This excludes the AG skip, query
   counts from another decoding regime (T3) and a different opening. For those, the Stage A note is the
   end of your work.

How to make a change that qualifies:

- Make a copy of `~/zx5` named `~/zx5-<name>`, the same way you made `~/zx5`, and change the copy.
- Change prover and verifier together. Parameters are in `src/pk/qopen_params.rs`,
  `src/pk/qverify_params.rs` and the constants at the top of `src/qe2e_x86.rs`.
- `build`, `test`, `false` and `sparse-test` must each print `RESULT ...: PASS`. The fixed-input proof
  will differ from the reference; for a parameter or circuit change that is expected.
- Check that the parameter tuples in the prover and in the verifier equal the model's.
  `evidence/FLOCK_COMPARE/X86_REASSESS/compact-rate-src/rate-profile-check.txt` shows what that check
  looked like last time.
- Measure four alternating sessions (current build, candidate, candidate, current build) with
  `Q_WARM=5` and 21 proofs each. Every proof must verify. Record the largest proof.
- Report it as "candidate; security by the sizing model only; not reviewed". Do not copy it over
  `~/zx5` or `~/zx4`.

### B1. The parameter sweep (done on November 30; do not repeat it)

Read `evidence/FLOCK_COMPARE/X86_TASKS/B1-sweep.md`. The sizing model was swept over lane counts, code
rates, later-level domains and grinding bits (990 combinations). Result: no profile makes the prover
encode less data and stays under 500,000 bytes at 19 or 20 bits of grinding. The proof-size cap is what
binds; today's profile has 3,808 bytes of room. So there is no parameter change to build today.

`X86_TASKS/src/sweep.py` reruns the sweep in about 30 seconds (`python3 -I -B sweep.py`). Use it in two
cases:

- T2 shows a cost that depends on a parameter the sweep did not vary. Add that parameter to the loop
  without changing the model's formulas, rerun, and apply the three conditions above.
- A profile fits and keeps level 0 exactly as it is (32 lanes, nine sixteenths) while lowering the
  level-1 encoded cells. Subtract the extra grinding time (about 1.9 ms per proof at 19 bits, doubling
  with each bit). If a gain remains, make that change and measure it.

A profile that changes level 0 is reported, not built. The commitment code is written for the current
level-0 shape, and changing it is a larger job than a parameter edit.

### B2. The carry-aligned circuit

Do this only if T1 did not pass and T5's upper bound for it is at least 4 ms. (It speeds up the same
step the AG skip would replace.) This is the hardest task in this document. Before you write code, write
the new slot layout and the identities of section 2 into your note in your own words; if you cannot,
stop there and record what was unclear. Then build the stand-alone screen that
`evidence/FLOCK_COMPARE/X86_REDESIGN/circuit-assessment.txt`, section 2, recommends: a generator and
projection for one compression on the new layout, checked against the current circuit's transpose, timed
against the current generator and projection. Note `B2-carry-aligned.md` with the measured difference.
Do not rewrite the prover's circuit; if the screen wins, say so in your final message.

## Not yours

Do not integrate the AG skip, design a new opening, adopt query counts from another decoding regime, or
start the "reduce committed data" design track from the backlog. Each of these changes why the system is
secure, and that needs review by the owner. List them at the end, with what your notes say about each.

## Reporting

- One note per task in `evidence/FLOCK_COMPARE/X86_TASKS/`, at most one page: result first, then how it was
  measured (exact commands), then what was not done.
- After each task (T0 to T5, B2), add a line to `X86_TASKS/STATUS.md`
  (`T1 done 2026-11-30 inconclusive, saving 6.2 ms`)
  and append a section of at most ten lines to `CURRENT_STATE.md` with the measured numbers, the session
  date and a link to the note.
- Copy logs to `X86_TASKS/logs/` and, at the end, `tar czf raw-logs.tar.gz logs` (git ignores `*.log`).
  Copy screen sources to `X86_TASKS/src/`.
- Leave the server idle and running. Final message: one table with task, verdict, key number and note.

## Stop and ask when

- the server is unreachable;
- the fixed proof does not match after setup, or a timing run that should be valid ends with `true: false`;
- anything would need a rule above to be broken.

If T1 passes its screen, say so in the first line of your final message.
