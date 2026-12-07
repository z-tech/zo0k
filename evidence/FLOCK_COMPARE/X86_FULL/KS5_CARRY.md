# KS5 and carry-aligned circuit: full-cost screens (2026-11-30)

**Both rejected.** KS5's later-round costs exceed its projection saving under every count except an
unrealistic floor. The carry-aligned transformed-state projection was built, passes its oracle, and is
**slower** than the dense projection it replaces. Neither idea keeps any value if the AG skip is adopted.

Labels: **measured** = timed on the bench server in this session (medians of 7 measured runs after 2
warm-ups unless stated). **count** = read off the code. **estimate** = count x measured rate, or a
measured stage scaled by a measured ratio. **model** = the serializer/ledger model in
`../X86_REDESIGN/skip-model`. No number below is a full-prover KS5 or carry-aligned measurement. Neither
idea was integrated into a prover.

## Sources read
- `../X86_REDESIGN/circuit-assessment.txt` sections 1-2, `../X86_REDESIGN/qskip_screen.rs`, `../X86_REDESIGN/README.md`
- `../X86_TASKS/T5-small.md`, `T1-ag-skip.md`, `src/ag_screen.rs`
- Server tree `~/zx6` (mirror): `flock-core/src/zerocheck.rs` (driver, rounds 1-2, tail cascade),
  `zerocheck/multilinear.rs` (`uni_skip_round_pair_lookahead_nomat_packed_padded_with_eq`),
  `zerocheck/multilinear/kernels/x86_64.rs` (round-two leaf `round2_lookahead_chunk_baked_elide_r4_impl`,
  `r4_*` helpers, `fold3_from_packed_lookahead_c4_lm_wtab_x86`), `zerocheck/univariate_skip_optimized.rs`
  (Round1AbInner, shift_reduce round one), `field/gf2_128/x86_64.rs` (`WideGhashX4::mul_acc`),
  `src/q4_triple.rs` (fast8 generator, slot map).

## Same-session control (measured, `~/zx6-ks` = copy of `~/zx6`, 16 threads)

`FLOCK_ZC_TIMING=1 /work/zx6-ks/src/run.sh time 7` (3 warm-ups): total 0.1870 s, all proofs verified,
proof 473,456-475,984 B, verifier 4.3 ms. Last-7 stage medians (min-max):

| Stage | ms |
|---|---|
| round one: AB arm / identity-C arm / joined | 12.42 / 12.62 / 12.79 |
| round two (fused, nomat) | 16.22 (16.03-17.62) |
| rounds 3+4+5 pass (input 2^26) | 13.66 (13.16-15.21) |
| next level n23 | 2.66 (2.64-2.68) |
| all later levels | 0.73 |
| witness W2 / W3 (`ZC_P1_MODE=9 ZC_GEN_DIAG=2/3`) | 42.9 / 10.6, so AB projection W2-W3 = **32.3** |

These agree with T1 (projection 31.6-32.1, round-one AB 12.3) and the work order (round two 12-17, R3-5 11-13).
Logs: `logs/ks5-carry/control-{zctiming,w2,w3}.log`.

---

## 1. KS5 (5-variable univariate skip)

### Hypothesis
The synthetic stage screen found the dense AB projection 20.7% cheaper at KS5 (4.914 vs 6.195 ms,
64 MiB per arm). Does that survive the extra later-round work caused by doubling the post-skip row count
(2^26 -> 2^27 field rows per arm at m = 32)?

### Mechanism, stage by stage (count from code)
| Stage | What KS5 changes | Count |
|---|---|---|
| AB projection (witness) | 32-point instead of 64-point images | saving <= 20.7% x 32.3 = **6.7 ms (estimate, upper bound)** |
| Round one AB | AB-inner stays total_bits/8 bytes; F128 eq terms = 2^(m-KS-7) outer rows x 2^KS points = 2^(m-7), independent of KS | unchanged |
| Round one C arm | reads z once (same bytes); message 32 instead of 64 points | unchanged reads; the 64-bank `DirectFold8` capture used by the tail needs a 32-bank replacement (adapter, not costed) |
| Round two | reads **packed** A/B: bytes unchanged, GFNI prefold cost per byte unchanged; field rows double, so every product doubles | production leaf: 112 message + ~70-80 round-four `mul_acc` per 256 rows (14 live groups x 8; three to four 10-product round-four sets), about 0.73 `mul_acc`/row |
| R3-5 pass | reads **packed** A/B (unchanged bytes); output table 2^24 instead of 2^23 F128 per arm (+192 MiB stores on the live 3/4), rho3 and eq multiplies on outputs double | output and per-output arithmetic double |
| Later tail | first materialized level n24 instead of n23, everything below doubles; one extra sumcheck round | doubles |
| Proof | front cells 134 vs 163; one more round message | expected 474,947.5 vs 475,411.5 B, **-464 B (model)** |
| Verifier | 32-point interpolation, one more round | negligible (count) |

Answer to "do round two and R3-5 read packed words or more field rows?": both read packed words, so their
input bytes are unchanged. But each logical field row still has its own products, and the R3-5 output
table and every later table double.

### Tests
1. `ks5_later zc 32|33 7` (source `src/ks5_later.rs`): the production zero-check prover (`prove_packed_padded`,
   same round-two kernel and tail cascade) on random packed A/B/C, ranked padding, all four quarters live.
   m = 33 gives the KS5 row count 2^27. It also doubles packed bytes, so it is an upper bound for KS5.
   This route has no precomputed AB or canonical rows, so its R3-5 pass is the two-variable composed
   pass and not production's three-variable one. Its round two matches production per row: 21.6 ms at
   4/4 live = 16.2 ms x 4/3.
2. `ks5_later clmul 7`: 16-thread throughput of the exact `WideGhashX4::mul_acc` sequence (4 x vpclmulqdq zmm).

### Measured
| | m = 32 (2^26 rows) | m = 33 (2^27 rows) | ratio |
|---|---|---|---|
| round two | 21.57 (21.1-22.7) | 42.07 (41.9-42.6) | 1.95 |
| rounds 3+ (all) | 37.5 | 74.6 | 1.99 |
| first / second / third tail level | 25.12 / 9.04 / 2.31 | 51.27 / 17.45 / 4.49 | 2.04 / 1.93 / 1.94 |

Medians of 14 (two runs of 7 each). `mul_acc` aggregate: **0.186 ns** at 16 threads, 0.187 at 8, so the
vpclmulqdq port is saturated by eight cores. Logs: `logs/ks5-carry/ks5-zc-32.log`, `ks5-zc-33.log`, `ks5-clmul.log`.

### Net (estimates built from the measured numbers above; live rows = 3/4 x 2^26 = 50.3 M extra)
| Item | Floor | Central | Upper (m=33 doubling) |
|---|---|---|---|
| projection saving | +6.7 | +6.7 | +6.7 |
| round two extra | -2.3 (1 product per row: 0.25 mul_acc x 50.3 M x 0.186 ns) | -6.8 (0.73 mul_acc/row, production leaf) | -15.4 (16.2 x 0.95) |
| R3-5 pass extra | -2.2 (192 MiB extra stores at <= 90 GB/s, nothing else) | -3 to -7 | -13.6 |
| later tail extra | -3.2 (n23 2.66 x 0.93 + 0.73 x 0.93) | -3.2 | -3.2 |
| **net** | **-1.0 ms** | **about -6 to -10 ms** | **-25 ms** |

Every column is negative. Even the floor needs round two with only its message product, and that
contradicts the production structure: 0.73 x 50.3 M x 0.186 ns = 6.8 ms is consistent with the measured
16.2 ms round two. So the net is not plausibly above +1 ms. Per the work order, no KS5 round-two or R3-5
kernel was built beyond these scaling and throughput screens.

### Verdict: REJECTED (count + measured scaling)
With AG adopted, KS5 has **no value**. AG replaces the projection, so the 6.7 ms saving goes to 0, while
the post-skip row doubling and its costs (at least 7.7 ms on the floor column) remain. AG's kernel works
on 64-bit words: a 32-bit-word AG certificate would be a different instance, not examined here.
Correctness: m = 32 / 33 runs are timing only (random witness; the prover is not checked here).

---

## 2. Carry-aligned circuit microkernel

### Layout and identities (written into the screen header before the kernels; from circuit-assessment s.2)
- Every addition s = x + y owns 32 slots. Slots 0..30 hold D_i = c_(i+1) + c_i, slot 31 holds D_31 = 0 (a pin).
  A = P(X + C), B = P(Y + C), with P = projection onto bits 0..30, so A_31 = B_31 = Z_31 = 0. C = x ^ y ^ s.
- Row r (64 slots) = additions 2r, 2r+1 in generator order t0, a1 | c1, t1 | a2, c2. That is 3 rows per G,
  168 rows per compression, 672 per 4 compressions (current layout: 31 slots each, 651 rows per 4).
- U(w) = the 64 GF(256) LDE values of a 32-bit word padded to 64 slots: 4 byte images.
  T64(W0 || W1) = U(W0) + pi_32 U(W1), U(ROR16 w) = pi_16 U(w), with pi_j = output index XOR j
  (`shuffle_i64x2` 0x4e / 0xb1).
- Per addition, transform C once: U(A) = U(x) + U(C) + bit31(x^C) U(e31), U(B) = U(y) + U(C) + bit31(y^C) U(e31),
  U(s) = U(x) + U(y) + U(C). The corrections are masked moves; three-way XORs use ternlog.
- Rotations: 16 is pi_16. 12, 8 and 7 need a full transform of the rotated word. IV words are constants.
  The 28 input words are transformed once.
- Per compression: 336 + 168 + 28 = 532 transforms, 2128 table images (the current layout uses 2604 for carries).

Extra work included in the kernel: 2 masked moves and 3 ternlogs per addition, 2 pi_32 shuffles and 2
XORs per row, 1 pi_16 and 1 XOR per G. The U state (16 state and 16 message zmm per compression) spills
to L1: about 6 loads and 4 stores per G. The 3.2% padding rows (84 vs 82 windows per 4 compressions) are
also projected.

Instruction count per compression (count from the kernel source, carry rows only):
| | table loads | vector ALU ops | other |
|---|---|---|---|
| current dense (164 rows incl. window padding) | 2624 | 3772 | 2624 byte extracts |
| carry-aligned transformed state | 2128 (-18.9%) | 5096 (+35%) | 2128 byte extracts, ~560 U-state loads/stores |

### Test (`src/carry_screen.rs`, built as `/work/zx6-ks/tree/crates/flock-prover/examples/carry_screen.rs`)
Three paths over the carry rows of 2^18 compressions, 16 threads:
- **cur**: today's layout, the production fast8 scheme (8 compressions in u32x8 lanes, 62-bit push,
  scatter into cache-resident staging), dense KS6 projection (8 images per row per arm, two collapsed
  images as in qskip_screen), alpha^k-weighted windows, copy-out of z/a/b.
- **ca**: carry-aligned layout, scalar words one compression at a time, rows written directly, and the
  projection taken from the transformed state.
- **al**: carry-aligned rows from the same 8-lane generator with dense projection. This is alignment
  without transformed reuse.

Each path has `-gen` (no projection), `-full`, and `-nc` (no copy-out of z/a/b rows to the 1 GiB arrays)
variants. The AB output always goes to its large array.

**Correctness: `carry_screen check 128` PASS** (log `carry-check3.log`) on 4096 compressions:
- cur rows, ca rows and al rows equal the bit-by-bit reference layouts (6,128,640 rows).
- The oracle: ca's transformed-state output equals the dense (current) projection kernel applied to
  ca's explicit packed A/B rows, i.e. the same witness values after the slot permutation (86,016 windows).
- al's dense output equals ca's.
- 7,168 windows of both layouts equal the scalar inverse-NTT reference.
- The four identities (ror16, concatenation, linearity, bit-31 correction) hold on 10,000 random words each.

Honest witnesses only. The arbitrary-witness A = Az / B = Bz and masked-proof checks of the recommended
milestone were not reached, because the speed gate failed.

### Measured (ms, medians of 7; two process runs, each variant timed twice per run; logs `carry-time3.log`, earlier `carry-time{,2}.log`)
| Variant | cur | ca | al |
|---|---|---|---|
| gen only, no copy-out | 7.02 / 7.03 | 10.67 / 10.72 | 6.94 / 6.98 |
| gen + projection, no copy-out | **51.0-51.1** | **59.1-59.2** | 51.2-51.6 |
| gen + projection + copy-out | 61.6-62.2 | 59.5-59.8 | 62.5-63.1 |

Reading the table:
- **Projection part** (full-nc minus gen-nc): cur about 44.0, ca about 48.5 ms. The transformed-state
  projection is **+4.5 ms (+10%) slower** despite 18.9% fewer table loads. The extra ALU work (+35%),
  spills and the serial scalar-to-address chain outweigh the saved loads.
- **Same compute, cur vs ca:** ca is **+8.1 ms (+16%) slower**.
- **With copy-out, ca is 2.2 ms faster.** This comes from write overlap, not the identities: ca writes
  rows inline while it computes, while cur copies 1 GiB from staging afterwards (11 ms in this screen;
  production does this with NT stores, 7.8 ms diagnostic). That overlap is an implementation choice
  open to the current layout too.
- **Alignment alone (al)** gives no measurable generation gain (6.94-6.98 vs 7.02-7.03 ms) and the
  padded rows make its projection 0.1-0.6 ms slower.

Not costed in the screen (estimates/counts): the circuit change itself (new pins D_31 = 0, matrices,
verifier, statement digest). Useful slots per block grow about 2.9%, so round two, R3-5 and round-one AB
work on useful pairs grow by about +0.9 ms (estimate). Today's canonical-row, partial-window and
window-30 elisions would need to be redone for the new placement. The commitment body is unchanged
(384 MiB; the new slots come from padding), so there is no commitment gain (count).

### Verdict: REJECTED (measured)
The transformed-state reuse does not reduce projection time on this machine: +4.5 ms on the projection
part, +8.1 ms on same-scope compute.

With AG adopted, carry alignment could only matter through generation or commitment:
- Generation: measured no gain (al vs cur, -0.05 ms, within noise).
- Commitment: unchanged (count).
- AG reads the same 64-bit packed words over the whole domain, so alignment does not change its work.

**No value.**

---

## Commands (server, every build/run under `~/bench-run`, container `bench`, copy `/work/zx6-ks`)
```sh
# copy
~/bench-run docker exec bench bash -lc "cp -a /work/zx6 /work/zx6-ks && grep -rl /work/zx6 /work/zx6-ks/src | xargs sed -i s#/work/zx6#/work/zx6-ks#g"
# control: ~/zx6-ks/ks-control.sh (copy in src/ks-control.sh)
# build (ks5_later, carry_screen)
cd /work/zx6-ks/tree && RUSTFLAGS='-C target-cpu=native' CARGO_INCREMENTAL=0 cargo +1.97.0 build --offline --profile challenge -p flock-prover --example <name>
# KS5: ~/zx6-ks/ks5-run.sh (src/ks5-run.sh): FLOCK_ZC_TIMING=1 ks5_later zc {32,33,32,33} 7; ks5_later clmul 7 (16 and 8 threads)
# carry: carry_screen check 128; RAYON_NUM_THREADS=16 carry_screen time 7 18 (x2; an earlier run also at 8 threads)
```
Server logs: `~/zx6-ks/logs/ks/`. Local copies: `logs/ks5-carry/` (includes build logs). Screen sources:
`src/ks5_later.rs`, `src/carry_screen.rs`. No prover source, default, proof format or other directory
was changed. Nothing was committed, pushed or launched.
