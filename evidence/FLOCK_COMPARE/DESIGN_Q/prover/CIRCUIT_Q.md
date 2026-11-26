# Design Q, item 5.1: the "4-in-3" tight BLAKE3 circuit, its checker and its witness generator

Written 2026-11-23. Bar: `../../BAR.md` (settled). Design: `../DESIGN_Q.md` sections 2, 4, 5.

**Status: unproved prototype.** Nothing about packed Bizook is proved, and neither is anything here: the tight
circuit, the triple layout, the single shared constant, and the use of Flock's zero-check on it. What is
*checked by programs* is listed in section 7. Every timing below is a measurement on a shared, noisy machine
(Apple M1 Pro, one thread, load average 7 to 24 during the runs); estimates are marked as estimates.

Files in this directory:

- `circuit_q.py`: the checker. Builds the triple's R1CS explicitly and tests it. No dependencies.
- `q4_triple.rs`: Rust program (an example of `flock-prover` in the scratch tree, same file at
  `$SC/fa/crates/flock-prover/examples/q4_triple.rs`): plain generator, fast generator, the lincheck
  transpose, the zero-check feed.
- `run_checks.sh`: reproduces everything. `raw/`: outputs of the runs quoted here.

## 1. Result in short

- The circuit fits and is correct on every test: 41,664 carry rows, 3,584 input rows, 1 constant, 978 zero
  rows in 3 x 15,409 slots.
- The generator makes 2^18 tight compressions in **0.105 to 0.110 s (median of 11 runs, two series; fastest
  0.101 s)**, against 0.098 to 0.101 s for Flock's generator on the stand-in (3 x 2^16 Flock compressions) in the
  same process. Target was about 0.13 s.
- Flock's zero-check runs on each sub-instance unchanged, its own verifier accepts the messages, and the
  messages are identical with the fast paths on and off.
- **One assumption of Design Q is wrong.** `DESIGN_Q.md` section 3 says the kernels "depend on the block shape
  and not on the circuit". The round-1 projection ("ab-precompute") does depend on the circuit: its static-B
  kernel skips the bytes of `b` that Flock's circuit fixes to one, and 3,137 of those bits per block lie inside
  the G region, where the tight circuit has carry rows. On the tight witness those rows fall back to the generic
  kernel. Measured: **0.139 s instead of 0.099 s per sub-instance (fastest runs; medians 0.145 against 0.102),
  about +0.12 s for the three sub-instances**. The zero-check rounds and the lincheck are unchanged. So the
  "3 x front end 0.86 s" of `DESIGN_Q.md` becomes about 0.98 to 1.01 s with the real circuit (section 6; an estimate from these measurements).

## 2. The triple and its slot map

A triple is block `i` of sub-instances 0, 1, 2 ("block 0, 1, 2" below), 2^14 slots each. It holds compressions
`4i .. 4i+3` ("compression 0..3"). Global slot = `block * 16384 + slot`. `C = I`: every slot `r` is a row
`(A z)_r * (B z)_r = z_r` over GF(2).

A compression has the inputs of Flock's `Compression` tuple (`blake3.rs:1660`): `cv` (8 words), `m` (16 words),
`counter` (`t_lo`, `t_hi`), `block_len`, `flags`: 896 input bits, all of them slots.

| slots of block `j` | content | row class |
|---|---|---|
| `[0, 256)` | `cv` of compression `j` | identity |
| `[256, 512)` | `j=0`: `cv` of compression 3. `j=1`: `m[8..16]` of compression 3. `j=2`: unused | identity / zero |
| `512` | `j=0`: the constant `C0 = 1`, the only constant of the triple. `j=1,2`: unused | const / zero |
| `[513, 1025)` | `m[0..16]` of compression `j` | identity |
| `[1025, 1153)` | `t_lo`, `t_hi`, `block_len`, `flags` of compression `j` (32 slots each) | identity |
| `[1153, 11569)` | carries of compression `j`: G function `g`, addition `k`, bit `i` at `1153 + 186 g + 31 k + i` | carry |
| `[11569, e_j)` | carries of compression 3: `j=0`: G 0..18, `j=1`: G 19..37, `j=2`: G 38..55, at `11569 + 186 (g - g0_j) + 31 k + i`. `e_0 = e_1 = 15103`, `e_2 = 14917` | carry |
| `[e_j, 15153)` | unused (50, 50, 236 slots) | zero |
| `[15153, 15409)` | `j=0`: `m[0..8]` of compression 3. `j=1`: `t_lo`, `t_hi`, `block_len`, `flags` of compression 3 in `[15153, 15281)`, rest unused. `j=2`: unused | identity / zero |
| `[15409, 16384)` | padding | padding |

Positions `[0, 1153)` of compressions 0, 1, 2 are exactly Flock's (`blake3.rs:430-441`), except that Flock's
`out_lo` window `[256, 512)` and `out_hi` window `[15153, 15409)` are free here (outputs are not slots) and
carry compression 3's inputs.

### Rows

- **carry**: for a 32-bit addition `sum = x + y` with carry slots `q_0 .. q_30`: `cin_0 = 0`,
  `cin_i = q_0 + ... + q_{i-1}`, and the row of `q_i` is `A = x_i + cin_i`, `B = y_i + cin_i`. The sum word is
  the linear form `sum_i = x_i + y_i + cin_i`. `x`, `y` are words of linear forms in the slots, produced by the
  usual G function (`a+b`, `+mx`, `c+d`, `a+b`, `+my`, `c+d`; rotations 16, 12, 8, 7 and XORs are linear and are
  inlined, there are no slots for `b_new`, `d_new`). The IV words are multiples of `C0`.
- **identity** (input slot `r`): `A = {r}`, `B = {C0}`.
- **const** (slot `C0` = slot 512 of block 0): `A = B = {C0}`.
- **zero** (unused slot below 15,409): `A = {}`, `B = {C0}`. Forces `z_r = 0`; `b = 1` in the witness.
- **padding** (slots from 15,409): `A = B = {}`. Forces `z_r = 0`; `a = b = 0`, as Flock's padding.

The 512 output bits of each compression (`out_lo[w] = s[w] + s[w+8]`, `out_hi[w] = s[w+8] + cv[w]`) are linear
forms of the witness, not slots.

`B = {C0}` refers to block 0 of the triple also for rows of blocks 1 and 2. That is allowed (the linear maps are
diagonal per triple, `DESIGN_Q.md` section 4) and it means one constant to pin per triple: column 512 of
sub-instance 0, nothing in sub-instances 1 and 2. The row `C0 * C0 = C0` alone only gives `C0` in {0, 1}; the
pin (Flock's constant-wire pin, `lincheck.rs:271-281`) is still required. Not proved.

### Counts (printed by `circuit_q.py`, `raw/circuit_q.out`)

| | block 0 | block 1 | block 2 | triple |
|---|---:|---:|---:|---:|
| carry rows | 13,950 | 13,950 | 13,764 | 41,664 |
| identity (input) rows | 1,408 | 1,280 | 896 | 3,584 |
| constant | 1 | 0 | 0 | 1 |
| zero rows | 50 | 179 | 749 | 978 |
| padding | 975 | 975 | 975 | 2,925 |

Used: 45,249 of 46,227. General region `[1153, 15153)`: 42,000 slots, 41,664 carries, 336 unused. Windows
`[0, 1153)` and `[15153, 15409)`: 4,227 slots, 3,585 used, 642 unused. Explicit matrices of the triple:
nnz(A0) = 107,715,673, nnz(B0) = 74,434,191 (carry rows have 2,585 and 1,786 entries on average).

### Where this differs from the brief, and why

1. **3,584 input rows, not 3,328; 1 constant, not 3.** `block_len` and `flags` are slots, as in Flock's
   `Compression` tuple and Flock's circuit, instead of being folded into constants (a tight compression is then
   11,313 slots, Flock's `N_ROOT_COLS`, not 11,249). Reasons: the statement is the same as Flock's; compressions
   0 to 2 keep Flock's exact input image in `[0, 1153)`, which is what the guarded kernel at slots
   `[1024, 1536)` looks at (section 3, guard 2). It costs 256 of the 895 spare constant-b slots. One constant
   per triple instead of one per block means one pin instead of three.
2. **Compression 3's carries start right after the block's own carries** (slot 11569) and are contiguous, with
   the suggested 19 + 19 + 18 split. They end at 15103, so `[15104, 15153)` stays free and can hold `b = 1`,
   which guard 3 below needs.
3. Unused slots are zero rows with `B = {C0}` (so `b = 1`) everywhere below 15,409, including the 336 unused
   slots of the general region.

## 3. What Flock's kernels assume about `b`, and what holds here

Source: the scratch tree `$SC/fa/crates`. All of these fast paths are **guarded**: each tests the actual `b`
(and sometimes `a`) words and falls back to the generic kernel when the test fails
(`flock-core/src/zerocheck/univariate_skip_optimized/kernels/aarch64_bstatic_gen.rs:3-8`: "They are ONLY a
performance hint ... the kernel is bit-exact for any witness"). So a mismatch costs time, never correctness.

The layout gate is `padding.k_log == 14 && padding.useful_bits_per_block == 15_409`
(`univariate_skip_optimized.rs:1519`). A block is two windows of 8,192 bits; a row ("b_med") is 512 bits, a
"K" word is 64 bits (`univariate_skip_optimized.rs:1514-1518`).

| # | row | guard (file:line under `flock-core/src/zerocheck/univariate_skip_optimized`) | holds here? |
|---|---|---|---|
| 1 | slots `[0, 1024)` (window 0, rows 0 and 1) | all eight `b` words all-ones (`kernels/aarch64.rs:5642-5647`; selected by `.rs:2546`) | yes: every slot is an identity, const or zero row, `b = C0 = 1` |
| 2 | slots `[1024, 1536)` (window 0, row 2), mask `0x03` (`.rs:2511`) | `b` words K0, K1 all-ones (slots `[1024, 1152)`) and the top three bytes of `a` K0, K1 zero (slots `[1064, 1088)`, `[1128, 1152)`: `t_hi` bits 7..30, `flags` bits 7..30) (`kernels/aarch64.rs:5693`, `6083-6084`). Extra shortcut when `a` K1 = `0x0000_0016_0000_0080` (`block_len = 64`, `flags = 11`, `t_hi` bit 31 clear) (`kernels/aarch64.rs:5786-5788`) | `b`: yes. `a`: same data condition as in Flock (counter below 2^39, small flags); holds for the benchmark's inputs in all three blocks |
| 3 | slots `[14848, 15360)` (window 1, row 13), mask `0xf0` (`.rs:2513-2514`) | `b` words K4..K7 all-ones (slots `[15104, 15360)`) (`kernels/aarch64.rs:5828`, `6104`) | yes: `[15104, 15153)` are zero rows, `[15153, 15360)` identity or zero rows |
| 4 | slots `[15360, 15872)` (window 1, row 14) | `b` words K1..K7 zero and K0 = `0x0001_ffff_ffff_ffff` (slots `[15360, 15409)` one, rest zero) (`kernels/aarch64.rs:5649-5658`; selected by `.rs:2547`) | yes |
| 5 | every other row (the G region) | byte masks `BSTATIC_MASKS` (`kernels/aarch64_bstatic_gen.rs:13`): `(b_word & MASK) == EXPECTED` per row, else the generic kernel (`kernels/aarch64_bstatic_horner_gen.rs:1-12`, fallback at `:23`) | **no, by construction** |

About guard 5. The generated masks fix 5,008 bits of `b` per block (counted from the file): 4,545 ones and 463
zeros (the padding `[15409, 15872)`). All agree with Flock's layout. 3,137 of the ones lie inside the G region
`[1153, 15153)`: they are the whole bytes of Flock's 56 x 64 linear-identity rows (`b_new`, `d_new`), where
Flock has `b = 1`. The tight circuit has carry rows there, with data-dependent `b`. This cannot be arranged
away: a row can have `b = 1` for every witness only if it is not a carry row, a triple has only 978 non-carry
rows to spare, 642 of them must stay in the windows of guards 1 to 4, and keeping Flock's pattern in all G
blocks needs 3 x 3,584 such rows. (Keeping it fully leaves 10,416 general slots per block: exactly one
compression per block, which is Flock.)

**"Identity prefix"** (not engaged through `prove_fast_core`, which passes no witness receipt:
`flock-prover/src/prover.rs:2888-2912`; gate at `prover.rs:140-163`). It assumes

- values (`flock-prover/src/r1cs_hashes/blake3.rs:178-183`): `a = z` and `b = 1` on the first 1,024 bits of
  every block; `a = z`, `b = 1` on `[15360, 15409)`; `a = b = z = 0` on `[15409, 15872)`;
- statement (`flock-core/src/r1cs.rs:186-225`): `C = I`; `B` rows `[0, 1024)` and `[15360, 15409)` equal to
  `[const_pin]` with `const_pin = 512`; `A`, `B` rows `[15409, 15872)` empty.

Here the values hold in all three blocks: `circuit_q.py` asserts, on every test witness, `b = 1` and `a = z` on
`[0, 1153)` and `[15104, 15409)` and `a = b = z = 0` from 15,409 on. The statement holds in the triple's sense
(those `B` rows are `{C0}`), but for sub-instances 1 and 2 the selected column is in sub-instance 0, so Flock's
per-block check cannot be reused as it is. A Design Q prover that wants this shortcut needs its own statement
check. Not built.

**Other things the fast paths rely on.** Zero padding from slot 15,409 (`PaddingSpec`,
`flock-core/src/zerocheck.rs:185-196`): holds. A stripe consistent with `z` on bytes `[0, 15424)` of each
stripe (`flock-prover/src/r1cs_hashes/common.rs:623-647`; the zero-check takes `C` from the stripe on the
ranked shape, `prover.rs:121-135`): holds; the generator also zeroes the rest of each stripe, which Flock leaves
unwritten.

## 4. The checker (`circuit_q.py`)

Builds one tight compression symbolically (each wire a bitmask over 11,313 local columns), the four
local-to-global slot maps, and the row class of all 49,152 slots. The matrices of the triple are these forms
composed with the slot maps; `global_row(r)` returns a row as explicit lists of global slots.

Checks (`python3 -B circuit_q.py --trials 40`, output in `raw/circuit_q.out`):

- reference compression (bit-serial ripple adder, written separately from the circuit) against the known
  BLAKE3 hash of the empty input;
- the counts of section 2; no slot used twice; every slot of `[0, 1153)`, `[15104, 15409)` is a row with
  `B = {C0}`; every slot from 15,409 is padding;
- 40 random triples (half with random 64-bit counter, `block_len`, `flags`; half with the benchmark's 64 / 11):
  the witness is written from the slot map of section 2 by a separate function; all 49,152 rows `a * b = z`:
  0 violations; 4 x 512 output forms against the reference: 0 mismatches;
- on 4 of them, 150 random carry rows and some others evaluated again from explicit global rows: 0 disagreements;
- 24 single-bit flips of the witness: all caught by some row.

It also writes the matrices (`--matrices`) and test vectors (`--vectors`) that the Rust program reads.

## 5. The Rust program (`q4_triple.rs`)

**Generators.** Input: `4 n` compressions (`n` a multiple of 8; compression `4i + c` is compression `c` of
triple `i`). Output: for each sub-instance the four things `generate_witness_with_ab_packed_and_lincheck`
returns: `z`, `a`, `b` as `Vec<F128>` (row-major, 128 cells per block) and the lincheck stripe
(`stripe[g * 16384 + i]` bit `r` = bit `i` of block `8g + r`). Buffers come from Flock's scratch pool, as
Flock's do; every word is written.

- `generate_plain`: one triple at a time, bit placement straight from the slot map. The reference.
- `generate_fast` (NEON): four triples per vector. One pass per compression index for compressions 0 to 2
  (all four lanes write the same positions of four blocks), then one pass for compression 3 with the
  destination switching block after G 18 and G 37. Two additions (62 bits) per push into 64-bit lanes. The
  8 x 64 bit transpose of the stripes is Flock's public kernel `flock_core::bits::transpose_8_strided_u64s_to_regs`.

**Transpose** (`transpose_triple`): given `v` over the 3 x 2^14 row slots, returns `A0^T v` and `B0^T v` over the
3 x 2^14 witness slots by a reverse sweep of each compression's word circuit (leaf, constant, XOR-rotate, add),
no matrix. About 0.7 ms per call, not optimised. Flock's lincheck needs
`comb = alpha * A0^T eq + B0^T eq` (`flock-core/src/lincheck.rs:263-269`), which is `alpha * first + second`.

**Checks** (outputs in `raw/q4_checks.out`):

- `selfcheck 64`: fast = plain on `z`, `a`, `b` and stripes, three seeds, also when writing into used buffers;
  `a AND b = z` on every word; padding zero; outputs of the plain generator = Flock's `blake3_compress`. Also
  run with 4 threads and 256 triples.
- `vectors`: plain and fast generators equal the checker's `z`, `a`, `b` bit for bit (16 triples, 144 block
  images each); stripes equal the definition computed from the checker's `z`; the checker's reference outputs
  equal Flock's `blake3_compress` (64 compressions).
- `matrices`: the Rust slot map equals the checker's (0 differences in 4 x 11,313 columns and 49,152 row
  classes); `transpose_triple` equals the explicit `A0^T v`, `B0^T v` from the checker's matrices on 3 random
  `v` (0 of 49,152 slots differ); the checker's 512 output forms evaluated on the fast generator's witness equal
  `blake3_compress` (32 compressions, 0 bits differ).

**Time** (`bench 11 16`, one thread, `raw/q4_bench.out`; buffers recycled through Flock's pool, as in Flock's
own flow):

| 2^18 tight compressions, 3 x 2^16 blocks | median of 11 | fastest |
|---|---:|---:|
| `generate_fast`, series 1 | 0.110 s | 0.101 s |
| `generate_fast`, series 2 | 0.105 s | 0.103 s |
| Flock's generator, 3 x 2^16 Flock compressions, same process | 0.101 s, 0.098 s | 0.094 s |

The first call in a process, with untouched pages, took 0.18 to 0.87 s (page faults and other load; Flock's the
same). With everything cache-resident the parts are 234 ns per compression for compressions 0 to 2, 287 ns for
compression 3, 107 ns per block for the stripe: 1.31 microseconds per triple. `generate_plain` takes about 0.10 s
for 2^12 triples (an earlier run), more than ten times slower.

## 6. Zero-check feed

`q4_triple zc <q0|q1|q2|flock> <runs>` with `FLOCK_WIDE_M=30 Q_SKIP_L0_COMMIT=1` and the single-thread
environment: generates 2^18 compressions, hands sub-instance `j` to `flock_prover::prover::prove_fast_core`
at `m = 30` exactly as `q_bench.rs` does (`flock` = Flock's own generator, the stand-in of `DESIGN_Q.md`),
records the transcript, and then runs Flock's zero-check verifier `flock_core::zerocheck::verify` on the proof
against the recorded challenges, checking also that the verifier absorbs exactly what the prover sent.

Results (`raw/zc_killswitch.txt`, `raw/zc_bad.txt`):

- q0, q1, q2: no assertion failure; verifier **accepts** (the round chain closes on
  `final_a_eval * final_b_eval`, `c` matches round 1); 0 transcript mismatches.
- Negative control: one bit of `a` flipped at a carry row with `b = 1`: verifier **rejects**
  (`SumcheckFinalFailed`).
- Identical zero-check messages (and identical whole transcripts) for each of q0, q1, q2 in six settings: base;
  static-B off (`FLOCK_ZC_BSTATIC_LEGACY=1`; the switch is not named `FLOCK_NO_*`); identity-prefix and
  output-window omission off (`FLOCK_NO_ZC_AB_IDENTITY_PREFIX_OMIT=1 FLOCK_NO_ZC_AB_OUTPUT_WINDOW_OMIT=1`; not
  engaged through `prove_fast_core` anyway); C-from-stripe off (`FLOCK_NO_ZC_LINCHECK_C_REUSE=1`); all of these
  plus `FLOCK_NO_ZC_AB_MIXED_ROW_DIRECT`, `FLOCK_NO_FAST_SHIFT_REDUCE`, `FLOCK_NO_ZC_AB_BSTATIC_Z`,
  `FLOCK_NO_TRANSFORM_TRIM`, `FLOCK_NO_R2_DEADPAIR_SKIP`; and with `FLOCK_WIDE_M` unset (all `m = 32` gates off).

What this does and does not show: the packed `a`, `b`, `z` satisfy `a * b = z` as Flock's zero-check sees
them, and the fast paths compute the same messages as the plain paths on this witness. It does not check the
final evaluations against an independent evaluation of the tables, and it says nothing about soundness.

**Front-end time per sub-instance** (`raw/zc_phases.txt`, `FLOCK_PHASE_TIMING=1`, 12 calls per witness in two
alternating series; milliseconds, median / fastest):

| witness | round-1 projection ("ab-precompute") | zero-check | lincheck | `prove_fast_core`, runs after the first |
|---|---:|---:|---:|---:|
| Flock (stand-in) | 102.0 / 99.0 | 162.1 / 148.3 | 41.1 / 39.9 | 297.5 / 289.1 |
| q0 | 144.7 / 138.7 | 155.8 / 148.9 | 41.2 / 40.1 | 346.9 / 330.0 |
| q1 | 145.7 / 139.6 | 156.3 / 150.4 | 40.8 / 39.8 | 343.4 / 330.2 |
| q2 (series disturbed by other load) | 166.3 / 141.6 | 222.3 / 157.9 | 50.9 / 41.9 | 452.5 / 342.9 |
| Flock, static-B off (`raw/zc_phases_bstatic_legacy.txt`) | 145.5 / 138.2 | 159.4 / 154.8 | | 350.9 / 335.3 |
| q0, static-B off (disturbed) | 243.8 / 137.1 | 241.2 / 150.0 | | 483.9 / 331.4 |

So on the tight witness the projection runs at the speed of Flock's generic kernel (139 ms), 40 ms slower than
on Flock's witness, and the rest is unchanged. Per compression the projection is no cheaper than Flock's
(3 x 139 ms for 2^18 compressions against 4 x 99 ms: 0.417 s against 0.396 s); the gain of the 4-in-3 packing is
in the zero-check rounds, the lincheck and the commitment only.

Effect on `DESIGN_Q.md` (an estimate from these measurements, not a measurement of a prover): its measured part
contains "3 x front end" 0.860 s with the stand-in; with the tight witness add 3 x (0.040 to 0.050) =
**0.12 to 0.15 s**, and for the generator add 0.005 to 0.010 s instead of the 0.04 s it allowed. Its
recommended row (1.69 to 1.74 s, ratio 0.74 to 0.82 against Flock at 2.12 to 2.28 s) becomes about 1.82 to
1.90 s, ratio about 0.80 to 0.90 (10% to 20% faster), before the lockstep memory cost of its section 3b. On
these numbers the 20% target is not reached by estimate. A projection kernel that
knows the tight layout's own fixed bytes cannot win much back: outside the windows there are none.

**Flock's lincheck does not match this circuit.** `prove_fast_core` still runs it (with Flock's
`Blake3LincheckCircuit`, `blake3.rs:1136-1250`, one block of 2^14 columns), so the lincheck messages in these
runs prove nothing and only cost the right amount of time. It has to be replaced at the two lincheck calls in
`flock-prover/src/prover.rs:3363-3381` (`lincheck::prove_padded_capture_fold8_with_canonical`,
`prove_padded_capture_z_vec`) and in the circuit object passed in (`prover.rs:2895`): the three stripes are
folded over the block index at the common outer point (Flock's kernel, three times), giving a vector over
3 x 2^14 slots; the combination vector is `alpha * A0^T eq + B0^T eq` over the triple (`transpose_triple`); the
constant pin is column 512 of sub-instance 0 only. `DESIGN_Q.md` section 5, items 2 and 3. Not built.

## 7. Verified, and not

Verified by the programs above (commands in `run_checks.sh`):

1. Every row of the triple holds on 40 random honest witnesses; the output forms equal a reference BLAKE3
   compression that passes a known-answer test and equals Flock's `blake3_compress`.
2. The constant-b windows contain only rows with `B = {C0}`, and the witness has `b = 1`, `a = z` there.
3. Both generators equal the checker's witness bit for bit (16 triples) and each other (64 and 256 triples,
   general and benchmark inputs); stripes equal their definition.
4. The transpose equals the explicit matrices on random vectors.
5. Flock's zero-check accepts each sub-instance at `m = 30`, rejects a corrupted one, and its messages do not
   depend on the fast-path switches.

Not verified, not built, or not proved:

- soundness of the tight circuit (that the rows force the true carries and outputs), of the single shared
  constant and its pin, and of anything in packed Bizook;
- the lincheck for the triple (only its transpose map exists), shared challenges, masks, commitment, opening,
  verifier;
- the generator at sizes other than a multiple of 8 triples; non-aarch64 targets use the plain generator;
- timings on a quiet machine. All numbers here were taken while other jobs were running.
