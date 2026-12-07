# Why the leader's round 2-5 kernels gave Zook nothing (Round 8, worker B, 2026-12-07)

## Result

**Cause (measured).** The leader's faster round two and rounds 3-5 pass are not faster kernels for the same rows.
They are readers for a different packed-row layout ("octa-major"), which the leader's BLAKE3 witness writer produces
and brands with `Round1AbInner::set_octa_packed`. Zook hands the zero-check canonical packed rows, so on the leader's
tree it runs the canonical-row readers, and those are the control's code at the control's speed.

Direct test on Flock itself, one lock hold, timed proof of 3 worker processes per arm:

| Flock build, reader | Round two, ms | Rounds 3-5 pass (n26), ms | Rounds 3+ total, ms |
|---|---:|---:|---:|
| Leader e019293e, octa-major rows (as shipped) | 14.48 (14.01-14.69) | 11.02 (10.80-11.05) | 14.24 |
| Leader e019293e, its own switches `FLOCK_OCTA_R2_CANON=1 FLOCK_OCTA_R345_CANON=1` (canonical rows rebuilt, control readers) | 16.68 (16.51-17.17) | 13.47 (13.45-13.66) | 16.71 |
| Control 4e7f729f | 17.04 (16.92-17.04) | 13.36 (13.32-13.38) | 16.58 |
| Leader again (end of the hold) | 14.21 | 11.03 | 14.26 |

All measured, n = 3 per row, medians with range. With canonical rows the leader is the control. The whole 2.4 ms
(round two) and 2.4 ms (rounds 3-5 pass) lives in the octa-major readers.

**No fast path was made to apply.** It cannot be done inside `tree/` with identical proofs: the layout is written by
the witness generator and read by round one, and the leader's octa readers are specific to Flock's BLAKE3 circuit
(details below). `~/zx11-lead` (ZK-off incumbent sources on the leader-based tree) passes every gate and measures
the same as `zx10-pruned`: **no gain**.

## Per-round table (same host state, 2026-12-07, fresh boot)

| | Rows processed | Round two, ms | n26 pass, ms | n23, ms | Rounds 3+ total, ms |
|---|---|---:|---:|---:|---:|
| Flock control | 4 quarters | 17.04 (n=3) | 13.36 (n=3) | 2.61 | 16.58 |
| Flock leader | 4 quarters | 14.48 / 14.21 (n=3 each) | 11.02 / 11.03 | 2.61 | 14.24 / 14.26 |
| Zook before: `zx10-pruned` (control-based tree) | 3 quarters | 12.85 (12.20-13.29, n=6) | 10.09 (10.01-10.40, n=6) | 2.12 | 12.93 (n=6) |
| Zook after: `zx11-lead` (leader-based tree) | 3 quarters | 12.77 (12.19-12.99, n=6) | 10.38 (9.71-10.77, n=6) | 2.13 | 13.22 (n=6) |
| Control rate times 3/4 (computed) | | 12.78 | 10.02 | | |
| Leader rate times 3/4 (computed) | | 10.8 | 8.3 | | |

Zook sits exactly on the control's per-row rate in both trees. Rounds 2 and later: **25.8 ms before, 26.0 ms after**
(sum of medians, measured). The gap to the leader's per-row rate is about 2.1 + 1.8 = **3.9 ms** (estimated upper
bound; it assumes an octa-style layout for Zook that keeps the 3/4 saving and compacts B as well as Flock's does,
neither of which holds today, see below).

The work order's Dec 6 figures (Zook round two 16.1-17.3 ms) came from a slower host state than today's; the
relation between the three systems is the same.

## End-to-end A/B, zero knowledge off

`ZK_OFF=3 ZK_T=375,160,115,99 ZK_POW=18,18,18,18`, in-process `FLOCK_ZC_TIMING=1 Q_WARM=2 ./run.sh time 3`, order
A, B, B, A in one lock hold, every arm ended `all proofs verified, all self-checks true: true`.

| Arm | Totals, ms (measured, the harness prints whole ms) | Median, ms (n=6) | Zero-check, ms (median) |
|---|---|---:|---:|
| A `zx10-pruned` | 125, 127, 128; 127, 128, 124 | 127 | 49 |
| B `zx11-lead` | 126, 128, 128; 128, 129, 127 | 128 | 49 |

Difference +1 ms, inside the roughly 1 ms trial spread and the 1 ms print resolution: no measured difference, and
no reason to move the incumbent to the leader's tree. The same picture with zero knowledge on, measured first in
the same session (A, B, B, A): `zx9` 129, 129, 130; 131, 130, 129 ms and `zx9-combined` 132, 134, 131; 134, 133, 130 ms
(n=6 each): the leader-based tree was 2 to 3 ms slower there.

## Which branch is taken

`zx11-lead` prints it under `FLOCK_ZC_TIMING` (the one change against `zx9-combined`'s tree, 18 diff lines):

    [zc-timing] zx11-lead route: packed rows canonical; round two and rounds 3-5 readers: canonical-row (control kernels); live quarters 3

Everything else the work order suspected is engaged and is not the cause (from `zx9-combined`'s Round 7 print, measured
again today): `ranked pool true hot pool true team_ready true`; the rounds 3-5 pass takes `b_canonical=true c3=true`;
the dummy-quarter tail is on (`DqTail { live_a: 6094848, ... }`); cascade levels are n26, n23, n20 as in the leader.
The Round 7 port already says so in code: it asserts `octa.is_none() || hi_live == hi_size` in both passes
("the leader's octa-major leaf has its own task count and no live-quarter skip, so the two must not meet").

## Why the octa readers cannot be switched on for Zook from inside `tree/`

Read in the leader's source (`crates/flock-core/src/zerocheck/octa_layout.rs`, `zerocheck.rs:600-617`,
`multilinear.rs:2604-2672`, `multilinear/three_var.rs:729-833`, `kernels/gfni_r2_octa_b.S`, `gfni_r345_casc.S`,
`gfni_c8_octa_b25.S`; `flock-prover/src/r1cs_hashes/blake3.rs:3920-3924`):

1. **The layout is made by the witness writer.** An octa is eight compressions stored byte-interleaved: qword `8g + j`
   of a 512-byte block holds byte `j` of row-group `g` for the eight compressions. Only the leader's pipelined
   BLAKE3 generator writes it. Zook's generator (`src/q4_triple.rs`) writes canonical rows. Rebuilding the layout
   inside the zero-check is a full extra pass over the rows; the leader's own rebuild in the other direction took
   the proof from 111 to about 280 ms (measured, n=3; diagnostic code that also allocates, so only an indication).
2. **Round one must read the same layout.** In the leader the packed rows have no canonical reader left on the
   ranked path. Zook's round one is its own AG kernel (`src/ag_kernel.rs`, canonical 128-word groups) plus the
   identity-C fold. Both would need octa readers. Those files are outside `tree/` and another worker is changing them.
3. **The B stream is Flock's BLAKE3 circuit, hard-coded.** B stores only windows 2..=29, and inside them drops the
   bytes that are constant one in Flock's circuit (`B_KNOWN_ONES`, 10,880 instead of 16,384 bytes per octa). The
   assembly readers jump through per-window tables built for exactly that pattern. Zook's tight circuit (186 carry
   bits per G, a fourth compression in the free windows) has different constant positions, so these kernels would
   read Zook's B wrongly; Zook needs its own table and regenerated kernels. A's stream (30 blocks + 64 bytes =
   15,424 bytes per octa) does match Zook's stripe length.
4. **Octa lanes straddle the quarters.** The eight lanes are compression bits 10, 16 and 17, so every octa holds
   two compressions of each quarter. With Zook's dummy quarter, lanes 6 and 7 of every octa would be dead weight and
   the 3/4 saving is lost unless the lanes are moved to low bits, which changes where the rounds 3-5 kernel
   scatters its outputs.

So the fast path is a co-design of witness writer, round one and rounds 2-5, not a guard to lift.

## What a real port would be (not done; estimates)

- Zook's generator writes A and B octa-major with lanes on three low compression bits (octas stay inside one
  quarter; the dummy quarter is skipped as today).
- A Zook B table (which bytes are constant in the tight circuit; not counted yet) and readers generated for it, or
  B read as full blocks through the A-style readers (`gfni_c4_octa.S`, `gfni_c8_octa.S`) at some loss.
- The AG suffix kernel and the identity-C fold read octa blocks.
- Round two and the rounds 3-5 pass take the octa leaves with the live-quarter task count and the dummy-tail hand-off.
- Proof bytes stay identical (same sums in a different order of rows); the scalar oracle is the leader's own
  `octa_round2_matches_incumbent_per_lane` pattern.
- Expected: up to 3.9 ms on rounds 2-5 (estimated, from the table above), plus or minus what the byte-interleaved
  layout does to witness generation and to the AG kernel (unknown; in the leader the layout also shortens the
  streams, which is part of its gain).

## Gates for `zx11-lead` (all measured on the server, under the lock)

- Fixed-input proof with the ZK-off environment: SHA-256 `67e481797f7d...8032f33`, byte-identical (`cmp`) to the
  proof `zx10-pruned` writes with the same command and environment.
- `run.sh test`, `false`, `sparse-test`: PASS, PASS, PASS.
- Build: 0 lines starting with `error`.

## Server state

- `~/zx11-lead`: sources, logs and proof kept; `tree/target` removed after the measurements to return disk (40 MB
  left; `rebuild.sh` recreates the build in about 3 minutes and about 0.45 GB). Disk after: 2.1 GB free.
- `~/wBlead-host`, `~/wBlead-logs`: this worker's scripts and Flock mark logs (small).
- Nothing else was modified. `~/fcm`, `~/fcm-lead`, `~/zx9*`, `~/zx10-pruned` were only run.

## Files

- [Rebuild script](src/zx11-lead/rebuild.sh), [route print](src/zx11-lead/route_print.py),
  [tree diff against zx9-combined](src/zx11-lead/tree-vs-zx9-combined.diff),
  [zx9-combined's Zook hooks against the leader, for reference](src/zx11-lead/zx9-combined-vs-leader-e019293e.diff)
- Drivers: [Zook ZK-on pair](src/zx11-lead/diag1.sh), [Flock marks + incumbent](src/zx11-lead/diag2.sh),
  [leader octa vs canonical vs control](src/zx11-lead/diag3.sh) with [its worker timer](src/zx11-lead/wtime3.py),
  [ZK-off A/B](src/zx11-lead/ab.sh)
- Logs: [A/B, gates and build](logs/round8/lead/zx11-lead-logs/), [Flock arms and diagnostics](logs/round8/lead/flock-and-diag/)
  (`diag3.txt` and `*.t{0,1,2}.err` for the table at the top; `diag1.log` for the ZK-on pair)

Notes on the numbers. The Flock rows are the last (timed) proof of each worker process; the worker runs its own
internal warm-up proofs first. Bare-worker wall times printed by the timer (leader 110-116 ms, control 119-122 ms in
`diag3.txt`) are not a matched-harness comparison with Zook's in-process totals and are not used here.
