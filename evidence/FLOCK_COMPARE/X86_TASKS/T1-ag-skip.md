# T1. AG skip screen (2026-11-30, same session as T0)

**Passes the first screen: saving 12.4 to 13.0 ms** (control 38.6 to 39.0 ms; GFNI kernel 25.6 to 26.6 ms,
16 threads). This is a stage screen of the suffix computation only, not a prover change and not a
security result. The first, byte-table kernel lost (99.5 ms); the variant that passes is the second
kernel ("gfni"), written after the first one's per-step numbers showed where its time went.

## Numbers (medians of 7 measured runs after 2 warm-ups; 393,216 groups = 50,331,648 words per arm)

| Kernel | 16 threads | 8 threads |
|---|---|---|
| streamed, byte tables + word transpose | 99.5 ms (99.3 to 100.1) | 107.9 ms (107.4 to 109.0) |
| streamed, byte tables + naive bit transpose | 240.7 ms | not run |
| stored, byte tables (phase 1 writes 1,152 MiB) | 101.5 ms = 60.8 + 40.5 | 116.6 ms = 63.3 + 53.6 |
| **streamed, GFNI** | **26.6 ms (26.4 to 26.8); repeat 25.6, 26.2** | 28.9 ms (27.8 to 32.7) |

Control, same session, 16 threads (`time 7`):

| | First measurement | Repeat |
|---|---|---|
| W2 (witness with copy-out and pass 1 off) | 42.1 ms | 42.2 ms |
| W3 (also AB projection off) | 10.0 ms | 10.6 ms |
| projection W2 - W3 | 32.1 ms | 31.6 ms |
| X, round-one AB, median of 7 measured proofs | 12.26 ms | 12.36 ms |
| control = (W2 - W3) + 9 X / 16 | **39.0 ms** | **38.6 ms** |
| saving against the GFNI kernel (26.6; 25.6 and 26.2) | 12.4 ms | 12.4 to 13.0 ms |

The 9/16 factor (round one's AB part runs on about 9 of 16 threads) is the work order's assumption,
not measured. The projection is 32 ms today against 22.6 ms on November 29 (slow host state, T0).

One thread, data in cache, ns per word (both arms together):

| Step | Byte-table kernel | GFNI kernel |
|---|---|---|
| extension u1, u2, u3 for a and b | 7.98 | 2.45 (byte planes + affine) |
| products | 3.34 | included below |
| transpose to the 158 slices | 5.05 (word method); 26.9 naive | 1.08 (products + output, by difference) |
| accumulation `zook_add_scaled` | 0.68 | 0.70 |
| total | about 17.0 | 4.22 |

16-thread time over 8 threads is 0.92 for GFNI: the kernel is core-bound (4.2 ns x 50.3 M words / 8 cores
= 26.5 ms), not memory-bound (768 MiB read in 26 ms is about 30 GB/s of 96 available).

## Correctness

`ag_screen check` (log `logs/t1-check.log`): `RESULT check: PASS`.
- Scalar reference `ag_product` bit by bit: symmetric and linear in each argument on 10,000 random
  inputs; the byte-table extension equals the bit-by-bit one on the same inputs.
- Fast 64x64 transpose equals the naive one on 1,000 matrices.
- On 4,096 random groups all four kernels (byte table with naive and fast transpose, stored, GFNI) give
  the same 158 field elements as the scalar reference, which uses `F128` multiplication directly.
- Row order and product rule checked against the repository (`certify.py:check_structure`,
  `check_F2_product_properties.sage:product_rule`): 64 values, 64 first, 64 second Hasse derivatives,
  third derivatives at the first 30 points; `p_j = sum over a + c = j of u_a v_c`. Same as the work order.
  Row masks from `paper_instance.json` (paper revision `ddfdf4bc`), repository commit `84f045a0`.
- Certificate not re-run (needs SageMath).

## How the GFNI kernel works

Per 64 words of each arm: one `vpermb` per 8 words and an 8x8 qword transpose (24 two-source permutes)
give 8 byte planes (plane k = byte k of all 64 words). The extension is 20 output bytes x 8 input bytes of
`gf2p8affine` with broadcast 8x8 blocks of `R`. Products are bytewise AND/XOR in the same layout (byte 3 of
p3 masked to bits 24 to 29). Each of the 20 product bytes becomes 8 suffix slices with one `gf2p8affine`
bit transpose and one `vpermb`. Two halves of 64 words form the 158 `F128` values of a group; one
`zook_add_scaled` per group.

## What this does not establish

- Only the suffix and its weighted sum. Not included: the weights' real structure (eq weights and the
  pinned coordinates), the challenge-dependent fold of A and B that later rounds need, the C arm, masks,
  transcript, verifier work, and the 158 x 16 B first message in the proof. The backlog's gate asks for
  the complete changed path; this screen is the first step of it.
- Whether the real first round can be organised as "groups of 128 words with one weight" depends on how
  the seven fixed coordinates are chosen (my earlier, unmeasured analysis: weights C * gamma^j). Not
  checked here.
- Random input words. The prover's packed A and B are not random, but the kernel's cost does not depend
  on the data.
- Not wired into the prover (protocol change; "Not yours").

## Commands

Source `src/ag_screen.rs`, built as `/work/zx5/tree/crates/flock-prover/examples/ag_screen.rs` with the
work order's cargo command. `ag_screen check`; `RAYON_NUM_THREADS=16|8 ag_screen full|stored|gfni 7`;
`ag_screen full-naive 7`; `ag_screen steps`; `ag_screen steps-gfni`. Control: `ZC_P1_MODE=9
ZC_GEN_DIAG=2|3 /work/zx5/src/run.sh time 7` and `FLOCK_ZC_TIMING=1 /work/zx5/src/run.sh time 7` (first set
with 3 warm-ups, repeat with `Q_WARM=5`). Logs: `logs/t1-time.log`, `t1-gfni.log`, `t1-control.log`,
`t1-repeat.log`.
