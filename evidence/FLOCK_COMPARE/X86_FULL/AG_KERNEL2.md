# AG kernel, second pass (Round 8, worker F) — 2026-12-07

**Result: no adoption. The prover is unchanged; `~/zx11-ag` equals `zx10-pruned` apart from the path rewrite.**

- At 16 threads no hand-scheduled variant beats the incumbent kernel. Four schedules of the same arithmetic (compiler
  loop, straight-line assembly, pipelined assembly, compact looped assembly with delayed logic) all land at 7.2-7.7
  core cycles per word pair in cache, against the incumbent's 7.5 (measured, perf counters, n=1 run of 163.8 M word
  pairs per thread each).
- The best variant is `v3`, a small change in Rust intrinsics: 15.03 ms against 15.90 ms standalone at 16 threads
  (measured, n=3; the same sign in four sessions, 0.3 to 0.9 ms). Its counted saving is 0.31 of 12.7 vector uops per
  word pair, about 0.4 ms. That is below the coordinator's 2 ms rule and inside the 1 ms end-to-end spread, so it was
  not integrated and has no end-to-end A/B.
- One thread in cache improves by 12-14% with the assembly (8.13 -> 7.05 cycles per word pair, measured). That gain does
  not survive two threads per core, which is how the prover runs.
- Thread placement (task item 4) is rejected by measurement: the existing 9/7 split gives round one 24.9-26.9 ms against
  22.3-23.3 ms shared (A/B/B/A, n=3 proofs per arm).
- Item 3 (dead words, constant rows) was dropped on the coordinator's correction; nothing was built. My count agrees:
  the 15 dead and 23 constant-b words per block share 64-word batches with live words, so no affine is saved without
  repacking, and repacking doubles the carry-less multiplies of every batch that straddles two groups.

Host state today is fast: baseline round one 22.2-23.3 ms and total 125-129 ms in process (measured, n=3 per run),
not the 27-28 ms and 148 ms of December 6. All numbers below are from today.

## 1. Where the cycles go (measured unless marked)

Counters work on this VM (`perf stat` on the host, user-mode events). Port counters used: `uops_dispatched.port_0`,
`port_5_11` (port 5 plus one load port, so it overstates port 5), `port_1`. In-cache "hot" mode: every thread spins on
its own 64 groups, no rayon. Logs: `logs/round8/ag/perf3.log`, `perf5.log`, `perf7.log`, `perf6-frontend.log`.

Counted per word pair (from the generated assembly; the incumbent has 0.31 more for its 40 unpacks per group):

| Class | Ops per word pair | Port |
|---|---|---|
| GFNI affine (320 for the two arms + 20 bit transposes per 64 words) | 5.31 | 0 only |
| Permutes: byte planes 1.00, output transposes 0.31 | 1.31 | 5 only |
| Carry-less multiplies | 1.25 | 5 only |
| XOR / AND / ternary logic (XOR trees 2.50, products 0.88, accumulate 0.63) | 4.00 | 0 or 5 |
| Total | 11.87 | two-port bound 5.94 cycles; port-0 bound 5.31 |

The coordinator's estimate of 11.3 ops was close. The incumbent already uses three-way XORs: the compiler merges them,
which is why the explicit XOR tree of December 6 changed nothing.

Measured, incumbent, one thread in cache: 8.13-8.35 cycles per word pair at 3.5-3.65 GHz (2.17-2.24 ns); port 0
6.28-6.31 uops, port 5 at most 6.4; 19.4 instructions, 20.7 issued uops; loads 4.8-5.0, store uops 1.6+1.6.
The earlier figure of 2.86 ns was this code on a slower host state plus rayon's wake-up per call.

Spills (counted with `bench/opseq.py` on the objdump): the incumbent's loop has 45 zmm stack stores and 32 stack reads
per group pass through its three loop bodies, all on load/store ports. They are not the limit.

What limits it:
1. **Logic uops land on port 0.** Of 4.0 two-port logic uops per word pair, 1.0-1.4 execute on port 0 in every
   variant, so port 0 carries 6.3-6.8 uops against 5.31 affines. With both hyperthreads the core spends 7.5 cycles
   per word pair, so port 0 is 85-90% busy. I could not steer this: delaying each logic uop by 2, 4 or 6 affine slots
   moved port 0 only from 6.76 to 6.35 and did not lower the cycle count.
2. **Phases.** The compiler's loop runs 64 plane permutes, then 340 affines, then 160 multiplies; port 0 idles in the
   permute and multiply phases. Interleaving fixes this for one thread (8.13 -> 7.05 cycles). With two threads per
   core the sibling already fills those gaps, so nothing is left to gain.
3. **Decode.** 25 KiB of straight-line assembly does not fit the decoded-uop cache: 85% of uops came from the legacy
   decoder and 11-15 issue slots per word pair went unfilled. The compact form (eight two-iteration loops, 10 KiB)
   restores the uop cache (93% of uops) but lands on the same cycle count.
4. **Frequency.** With all cores busy the clock is 3.38-3.48 GHz against 3.6 GHz for one thread; the tighter variants
   ran 1-3% lower than the incumbent in the same session.
5. **Not memory.** The kernel reads 52 GB/s; this host reads 96-98 GB/s (`~/hostdiag`). In-cache and full-size times
   agree at 16 threads (14.8-15.0 against 15.3-15.9 ms).

Is the kernel within 10% of its port bound? No: 7.5 core cycles against 5.94 (two ports) is 26% above. But the gap is
the renamer's port choice for logic uops, which no instruction order I tried changes. Closing it needs a different
code: fewer logic uops per affine, or a map that needs fewer affines.

## 2. Variants

All equal the scalar bit-by-bit reference on 1, 3, 130 and 4,096 random groups, and the incumbent at 393,216 groups
(`RESULT check: PASS`, `logs/round8/ag/b1.log`, `j2.log`, `j3.log`; the last build's check is in the session output).

| Variant | What it is |
|---|---|
| incumbent | `zx10-pruned/src/ag_kernel.rs` |
| v3 | Rust intrinsics. No unpack: multiply the even and odd slices of both halves straight into four accumulators per output byte; explicit ternary logic; second half multiplied as it is produced; masked permute instead of an AND |
| v3u | v3 with the second half stored and multiplied in a separate loop |
| v4 | v3 fully unrolled with next-half planes staged in source order. The compiler reordered it and spilled 399 vectors per group: slower |
| v5 / v5n | Straight-line assembly, fixed registers, no spills; v5 builds the next half's planes during the current half, v5n does not |
| c0, c2, c4, c6 | Compact looped assembly (fits the uop cache), registers by liveness, logic delayed by 0.3 / 2 / 4 / 6 affine slots |
| c4p | c4 with software prefetch 1.5 KiB ahead |

| Variant | 1 thread in cache, cycles (ns) per word pair | 16 threads in cache, core cycles per word pair | Full size, 16 threads, ms (n=3) | Full size, 8 threads, ms (n=3) |
|---|---|---|---|---|
| incumbent | 8.13 (2.17) | 7.45-7.55 | 15.90 (15.34-16.26) | 16.58 |
| v3 | 8.17 (2.14-2.17) | not run long | **15.03** (14.43-15.15) | 15.36 |
| v3u | 8.02-8.08 | | 16.06 | |
| v4 | | | 18.93 (earlier session) | |
| v5 | **7.05** (1.91) | 7.18 | 16.70 | 17.63 |
| v5n | 8.00 (2.17) | | 16.74 | |
| c0 | 7.56 (2.01) | 7.61 | 16.42 | |
| c2 | 7.29 (1.99) | 7.66 | | |
| c4 | 7.35 (2.02) | 7.68 | 16.04 | 16.37 |
| c6 | 7.40 (2.04) | 7.65 | | |
| c4p | | | 15.19 (14.58-15.46) | |

All measured. Cycle columns are one perf run of 20,000 rounds each. The 16-thread in-cache aggregate was
14.8-15.0 ms-equivalent for the incumbent and 14.2-15.4 for the assembly variants across sessions: no separation.

The straight-line assembly loses about 1 ms at full size although it wins in cache: its L2 misses per call are three
times the incumbent's (`perf4.log`). c4p shows that prefetch recovers this, but only back to the incumbent's level.

## 3. Thread placement (measured, in the prover, unmodified `zx10-pruned` binary)

`ZC_AG_SPLIT=1` selects Flock's 9 AB / 7 C hyperthread pools. A/B/B/A, `FLOCK_ZC_TIMING=1 Q_WARM=2 run.sh time 3`,
every run verified (`logs/round8/ag/split-*.log`).

| Arm | Round one, ms (3 proofs) | Total median, ms |
|---|---|---|
| A1 shared pool | 22.90, 23.26, 22.81 | 128.6 |
| B1 split | 24.88, 26.83, 25.04 | 127.7 |
| B2 split | 25.05, 24.86, 26.94 | 128.8 |
| A2 shared pool | 22.31, 22.66, 22.83 | 126.9 |

Round one is the sum of two compute jobs: the kernel alone takes 15.3-15.9 ms on 16 threads and the C fold 6.7-7.1 ms.
With a fixed split the C threads idle after 11 ms and the kernel cannot use them. Work stealing is already the better
placement. The total did not move because later stages absorbed the difference within spread.

An 8-thread kernel with the C fold on the siblings was not built. Count: the kernel alone is 16.6 ms on 8 threads
against 15.9 on 16, and the C fold takes port time on the same cores, so the best case equals today's sum.

## 4. Gates and end to end

No prover change, so no new gates were run. Baseline in process today (`base1.log`): total 126.4 ms median, round one
22.2-22.9 ms, all proofs verified. There is no end-to-end A/B for a kernel variant.

## 5. What is left (estimates, not measured)

- `v3` is a drop-in worth about 0.5 ms of round one if someone wants it: `src/zx11-ag/bench/ag_kernel_v3.rs`,
  `g::group::<0>` and its `finish`. It would need the fixed-input proof gate before use.
- A real gain needs fewer two-port logic uops (4.0 per word pair, 1.0-1.4 of them on port 0) or fewer affines
  (5.31, the port-0 floor). Neither is a scheduling change.

## Files

- Bench and generators: `src/zx11-ag/bench/` (`agk2_bench.rs`, `ag_kernel_v3.rs`, `gen_asm.py`, `gen_asm2.py`,
  `gen_asm3.py`, generated `ag_c*.s`, `ag_chunk*.s`, perf scripts `p1.sh`, `p2.sh`, `p3.sh`, `opseq.py`, `split1.sh`).
- `src/zx11-ag/zx11-ag-vs-zx10-pruned.patch`: a note that there is no source difference.
- Logs: `logs/round8/ag/`. Server tree: `~/zx11-ag` (prover sources unchanged; bench in `~/zx11-ag/bench`).
