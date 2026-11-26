# Target: packed Bizook at least 20% faster than Flock, with zero knowledge on and off

Author: session `bizook-3b`, 2026-11-22, for the coordinator. User directive (verbatim): "you MUST make
bizook at least 20% faster than flock. indicate whether disabling zero knowledge would make it even
faster". This file sets the target, gives the one lever I found that reaches it on paper, and says
what to measure and build. It supersedes §4 of `BRIEF.md` (stage 2). Nothing here changes the SPEC, a
Lean target or `tasks.json`. Everything about packed Bizook is **unproved**; every Bizook number below
is an **estimate** of mine from `target20_tight.py` and `target20_zkoff.py`, which import the reviewed
units of `model.py` but are themselves **not reviewed**.

## 1. Target, stated so it can be checked

Workload, machine, threads, hash and timing boundary as in `BRIEF.md` §2 (2^18 BLAKE3 compressions,
one thread, same Merkle and Fiat–Shamir hash in both systems). Flock is the pinned checkout run through
its ordinary non-ZK entry point, as in `STAGE1.md`.

- **Met** if packed Bizook's prover time, with zero knowledge **on**, is at most 0.80 times Flock's,
  against **both** Flock Fast and Flock Secure, on the median of the same number of runs, measured.
- Report the same prover with zero knowledge **off** (§4) next to it.
- An estimate does not meet the target. Only a measured prover that the verifier accepts does.

On the stage-1 machine the thresholds are 4.26 s against Flock Fast (5.33 s) and 4.62 s against Flock
Secure (5.78 s), fastest-run basis; 5.59 s and 5.78 s on the median basis.

## 2. Why tuning Bizook's own parts cannot reach it

`MODEL.md` §5: witness generation, zero-check and lincheck are Flock's own measured work and total
3.46 s, 65% of Flock Fast. The best Bizook setting in the model is 5.55–5.61 s (ratio 0.96–1.05). To
reach 4.26 s with the shared rows unchanged, every Bizook-specific row together would have to fit in
0.80 s; Flock's own encode and Merkle alone are 1.35 s. So the shared rows have to shrink.

## 3. The lever: commit and prove only the irreducible slots of each block

Read in `rust/zlock/crates/flock-prover/src/r1cs_hashes/blake3.rs` (module docs, lines 1–80):

- Flock gives each compression 2^14 = 16,384 slots. It uses 15,409: 1 constant, 896 input bits,
  56 G blocks of 250 bits (186 carry bits + 64 bits of materialized linear words `b_new`, `d_new`),
  and 512 output bits. The rest is zero padding.
- The irreducible part is 10,416 carry bits (7 rounds × 8 G × 6 additions × 31) plus the inputs. The
  linear words and the outputs are linear functions of other slots. Flock keeps them as slots to keep
  its matrices sparse, and it loses nothing by doing so, because its layout rounds every block up to
  2^14 anyway.
- Flock's protocol fixes that layout: the committed vector is 2^25 packed cells, padding included.
  Its zero-check already skips all-zero rows (`PaddingSpec`, `zerocheck.rs:247`), and its lincheck
  interface already allows linear wires to be recomputed from a circuit (`LinearFoldPlan`,
  `lincheck.rs:203`), but "commitments keep full z".

A tight block has 1 + 832 + 10,416 = **11,249 slots** (block length and flags folded into constants):
176 live 64-bit rows instead of 241, and **88 packed cells instead of 128**.

**Layout.** Index a packed cell by (block, cell-in-block). Take the cell-in-block index, or its top
bits, as the column index of the level-0 interleaved code. Columns that hold only padding are
identically zero, are known to the verifier, and are not encoded or hashed. Formally the protocol is
the 64-column (or 128-column) one with some columns fixed to zero, so the fold, the kernel and the
error budget are those of the full-width profile; nothing uses a non-power-of-two domain.

- **T88:** 88 of 128 columns, 2^18 rows, code length 2^19, leaves of 88 cells.
- **T44:** 44 of 64 columns (two adjacent cells per row), 2^19 rows, code length 2^20, leaves of 44 cells.
- **T22:** 22 of 32 columns, code length 2^21.

**Estimate** (`target20_tight.out`; fastest-run basis; level 0 at rate 1/2, unique decoding, 2^-100
budget of the model's 64-column profile, `t_0 = 249`):

| layout | prover, witness scaling with slots | prover, witness unchanged | proof | vs Flock Fast | vs Flock Secure |
|---|---:|---:|---:|---|---|
| T88 | 3.99 s | 4.26 s | about 669 KB | 25.1% / 20.1% faster | 30.9% / 26.3% faster |
| T44 | 4.06 s | 4.33 s | about 502 KB | 23.8% / 18.8% faster | 29.7% / 25.1% faster |
| T22 | 4.23 s | 4.49 s | about 422 KB | 20.7% / 15.7% faster | 26.9% / 22.3% faster |

Flock proofs: Fast 437 KB, Secure 650 KB. Where the saving comes from, T44 against the model's
64-full-column setting (5.61 s): zero-check −0.62 s, witness −0.27 s (if it scales), encode −0.25 s,
Merkle −0.17 s, lincheck and kernel −0.15 s, folds −0.08 s.

**What this estimate assumes, each to be checked (§5):**

1. Zero-check time scales with live rows (176/241). Flock's code skips dead rows, but the scaling is
   not measured.
2. Witness generation scales with slots written. Unknown; the table gives both ends.
3. Encode and Merkle units at 44 and 88 lanes equal the measured 64-lane units.
4. The denser circuit costs the prover nothing in lincheck. The per-block adjoint is computed once
   per proof on an XOR circuit of about 50,000 gates; the 2^25-cell pass shrinks with the cells.
5. The later levels cost what they cost in the model's 64-column profile.
6. The tight circuit proves the same statement: the same 2^18 compressions, with the linear words and
   outputs available as linear forms of committed slots instead of as slots.

## 4. Zero knowledge on and off

`target20_zkoff.out` (the model's settings) and `target20_tight.out` (tight layouts): switching zero
knowledge off removes the leaf salts and their extra hash block, the pads (one fewer transform layer
at level 0), the auxiliary word and blinders, and the masks.

| setting | ZK on | ZK off | saving |
|---|---:|---:|---:|
| SPEC rule, 16 columns, rate 1/4 | 8.64 s | 8.05 s | 6.8% |
| 64 columns, rate 1/2 | 5.61 s | 5.50 s | 2.0% |
| T44 | 4.06 s | 3.98 s | 2.0% |
| T88 | 3.99 s | 3.94 s | 1.4% |

So: yes, slightly. At the fast shapes zero knowledge costs about 1–3% of prover time, almost all of
it leaf salting. The prototype must have the switch and report both.

## 5. Work, in order

**Step 1, measurements that test §3 before any protocol code (hours, not days).** In a scratch copy of
the checkout; no file that is SAME as upstream is edited in place.

- (a) Time Flock's zero-check prover at `m = 32` on a synthetic satisfying instance (random `a`, `b`,
  `c = a AND b`) with `useful_bits_per_block` = 15,409 and = 11,264. Report the ratio; assumption 1.
- (b) Encode and Merkle micro-benchmarks at 44 lanes × 2^20 and 88 lanes × 2^19, leaves of 704 B and
  1,408 B with a 16-byte salt, tuned and untuned kernel; assumption 3.
- (c) Count the writes of a tight-layout witness generator against Flock's, or time a straight
  scalar-plus-NEON generator for the 11,249-slot block; assumption 2. Say which Flock witness path runs
  on aarch64: the AVX2 one (`blake3_witgen8`) is compiled only on x86.
- (d) Build the tight circuit as a `LincheckCircuit` (adjoint on the XOR circuit) and check it against
  a direct evaluation on random inputs, and against Flock's circuit on the shared slots; assumptions
  4 and 6.
- (e) Re-run `target20_tight.py` with the measured units. Report the three layouts again.

**Step 2, prototype `rust/bizook-pk`** (the coordinator's proposed directory; not `rust/bizook`,
`rust/zlock` or `rust/zook`). Start unless step 1 shows no layout within reach of the target, in which
case report the gap and stop.

- End-to-end prover and verifier for `B^pk` (`PACKING_STUDY/STUDY.md` §7) on the tight layout, T44
  first. Level 0 at rate 1/2; parameters from the generator; the budget stated.
- A `zk` switch: off removes salts, pads, the auxiliary word, blinders and masks. Both modes verified.
- Real masks, pads and salts when on. Verifier tests: false witness, tampered proof, wrong block count.
- Timing rows to report, all single-threaded on one machine, same hash: Flock Fast; Flock Secure;
  Bizook-pk ZK on; Bizook-pk ZK off; and **Flock's own code with the tight row count** where that can
  be run or, failing that, the hypothetical from the model (4.44 s). The last row separates what the
  commitment layout buys from what the smaller circuit buys.

## 6. What must be said with any result

- Against a Flock re-arithmetized with the same tight circuit but its own commitment layout, the
  estimated advantage is about 8–10%, not 20%. The 20% is against Flock as it exists, whose protocol
  fixes the padded layout. Both numbers go in the report.
- The M1 run is provisional. Flock's x86 kernels do not run on aarch64, so Flock is at a disadvantage
  there. The target has to be met on x86 as well before it is claimed; that needs a machine the user
  provides.
- Security targets are unequal (100-bit unique decoding without grinding; Flock Fast 100-bit with
  list decoding and grinding; Flock Secure 120-bit). State them next to every number.
- Packed Bizook, the tight layout and the zero-column commitment are unproved. A proof size near
  500 KB is larger than Flock Fast's 437 KB and smaller than Flock Secure's 650 KB.
- The numbers exploit the batch structure, as Flock's do.

## 7. Addendum after step 1 (2026-11-22, session `bizook-3b`)

Step 1 is reported in `STEP1_TARGET20.md`; an independent review of my scripts is in
`REVIEW_TARGET20.md`. Both supersede `target20_tight.out` where they differ.

**Corrections to this file.**
- §3 cites the module-doc layout of `blake3.rs`. The layout in force is the I/O-aligned one
  (chaining value at slot 0, constant at slot 512). The slot counts are unchanged.
- The "witness" row is not witness generation. Flock's generator is 0.195 s of the 0.986 s phase; the
  rest (0.79 s) is the challenge-independent part of zero-check round 1, the prefault of the 1 GiB
  codeword and other fused work, not decomposed.

**Where the target stands (measured units, estimate).** Fastest-run basis, ZK on, witness phase
unchanged: T88 4.30 s (0.807 of Flock Fast, 0.744 of Secure), T44 4.42 s (0.829, 0.764). Median basis:
0.773 and 0.795 against Fast. So 0.80 is met against Secure, met against Fast on the median basis, and
missed against Fast by 0.04 s (T88) or 0.15 s (T44) on the fastest-run basis. ZK off saves 1.5% (T88)
and 2.0% (T44). If the witness phase scales with bytes written: T88 0.749, T44 0.771.

**One more lever (mine, unverified): input rows need no zero-check.** In Flock's form every slot is
the output of a row, and an input slot's row is the tautology `z[slot] * 1 = z[slot]`. A tight
circuit can drop those rows: constrain only the 10,416 carry slots, and take the `c` table to be the
witness with the input rows zeroed (a linear form of the witness, so the opening is unaffected).
Affine constants are carried as public offsets of the linear forms, so no constant slot is needed.
Then a block is 163 rows of carries (10,416 bits plus 16 zero bits) followed by exactly 13 rows of
inputs (832 bits): still 176 committed rows = 88 cells, but only **163 live rows in the zero-check**
and in the round-1 projection. At the measured scaling that is about 0.13 s less zero-check
(1.73 s to about 1.60 s): T44 about 4.29 s (0.805), T88 about 4.17 s (0.783), before any change to
the witness phase.

**Step 1b (measurement only; asked of the coordinator):**
1. Decompose the 0.79 s remainder of Flock's witness phase with extra timing marks in the scratch
   copy: generator, round-1 projection, codeword prefault, everything else. For each part say what it
   scales with (rows, codeword bytes, blocks).
2. Re-run measurement (a) with 163 live rows (`useful_bits_per_block` = 10,432).
3. Extend `step1_circuit.py` to the circuit without input rows and without a constant slot, and check
   it on random inputs as in §4 of the step-1 report.
4. Re-run the estimate for T44 and T88 with these three results.

## 8. Superseded by Design Q (2026-11-23)

Against the Apple-silicon Flock tree the tight in-block layouts (T44, T88) lose that tree's
shape-specific kernels and come out at parity or slower (`STEP1C.md`, `PROTO/lever1_notes.txt`). The
route now pursued keeps Flock's block shape and packs four tight compressions into three blocks:
`DESIGN_Q/DESIGN_Q.md`, with a measured kernel composite of 1.46 s against 2.1 to 2.4 s for Flock.
