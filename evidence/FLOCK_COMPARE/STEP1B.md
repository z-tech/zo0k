# STEP 1b: witness-phase decomposition and the 163-row lever (measurement only)

Date 2026-11-22. Same rules as step 1: scratch copy `/private/tmp/flock_cmp/zlock` of the pinned checkout (never edited in place; extra marks only in the scratch `blake3.rs`, `raw/blake3_wd_marks.diff`), single thread with the kill switches, medians of >= 5 runs after one warm-up, Apple M1 Pro, BLAKE3. Labels **[M]** measured, **[N]** counted, **[E]** estimate, **[P]** projection. Packed Bizook, the tight layout and the zero-column commitment are **UNPROVED**.
Files: this note, `step1b_circuit.py` + `raw/step1b_circuit.out`, `step1b_target20.py` + `step1b_target20.out`, `raw/s1b_wd_fast{1,2}.txt`, `raw/s1b_zc_*.txt`, `raw/run_b.sh`.

## 0. Gap to 0.80 against Flock Fast, first

Thresholds: **4.26 s vs Flock Fast, 4.62 s vs Flock Secure** (fastest-run basis); 5.59 s / 5.78 s (median basis). Estimates [E], ZK on (`step1b_target20.out`):

| scenario (fastest-run basis) | T44 | T88 |
|---|---:|---:|
| step 1 central (witness phase 0.986 s unchanged, zero-check 0.753) | 4.415 s, 0.829, **+0.15 s over** | 4.301 s, 0.807, **+0.04 s over** |
| step 1b, no lever, witness decomposed (projection skips dead lines) | 4.146 s, 0.778, 0.11 s under | 4.031 s, 0.757, 0.23 s under |
| step 1b, no lever, projection as shipped (no skip) | 4.378 s, 0.822, +0.12 s over | 4.263 s, 0.800, +0.00 s |
| **163-row lever, central** (projection skips lines, zero-check 0.708) | **4.063 s, 0.763, 0.20 s under** (0.703 vs Secure) | **3.948 s, 0.741, 0.31 s under** (0.683 vs Secure) |
| lever, projection as shipped | 4.318 s, 0.810, +0.06 s over | 4.204 s, 0.789, 0.06 s under |
| lever, witness phase unchanged | 4.356 s, 0.817, +0.10 s over | 4.241 s, 0.796, 0.02 s under |
| lever, zero-check production fallback [P] 0.803 | 4.282 s, 0.804, +0.02 s over | 4.167 s, 0.782, under |
| lever PESSIMISTIC corner (shipped projection, zero-check fallback, lincheck unchanged, Flock's unbatched Merkle kernel) | 5.117 s, 0.960 | 4.996 s, 0.938 |
| lever central, ZK off | 3.976 s, 0.746 | 3.884 s, 0.729 |

Median basis (thresholds 5.59 / 5.78 s): lever central T44 5.10 s (0.729 vs Fast), T88 4.95 s (0.708); every non-pessimistic lever scenario is under 0.80 on this basis for both layouts (T44 worst 0.786).
**So with measured units, the target is met by estimate with margin only if the witness projection is rewritten to skip dead lines and a batched Merkle kernel exists for the tight leaf sizes; with the shipped projection T44 sits 0.06 s over and T88 0.06 s under on the strict basis.** Security targets unequal (Bizook 2^-100 unique decoding without grinding; Flock Fast 100-bit Johnson+OOD+grinding; Flock Secure 120-bit unique). These are estimates, not measurements of a prover.

## 1. Witness phase decomposition [M]

Instrumented scratch `generate_witness_with_ab_packed_and_round1_inner_impl_with_commit` (per-block `Instant` counters around the three steps; overhead about 10%; `FLOCK_WIT_DECOMP=1`, 2 sessions x 9 prove calls, `raw/s1b_wd_fast*.txt`). **Correction to step 1:** the aarch64 `prove_fast` witness phase is *not* the SIMD generator I timed standalone (0.195 s); it is the scalar per-block builder `build_block_witness_ab_packed_into` with non-temporal staged stores plus the round-1 AB projection (`blake3.rs:2589-2670`; the SIMD octa path is x86-only).

| part | median | share | what it scales with |
|---|---:|---:|---|
| scalar block builder (compress + bit placement into z, a, b staging) | 152 ms (108 ms in the quietest runs) | 11.7% | block count (compress compute); 2^18 blocks |
| **challenge-independent round-1 AB projection** (`precompute_round1_ab_inner_windows`) | **858 ms (845 to 1015)** | **75.4%** | 64-byte lines of a, b scanned: shipped code scans all 32 lines of every 2,048-byte block, takes no `PaddingSpec`, so it does **not** shrink with dead rows today |
| NT copy of z, a, b and ab_inner (4 x 512 MiB) | 135 ms (32 to 370, memory-bound) | 12.1% | bytes written |
| allocation of takes, ab_inner | 0.1 ms | 0 | -- |
| codeword prefault (1 GiB) | **0 in this configuration**: with one thread `prefault_codeword_during_with_resident` returns `generate(None)` (`commit.rs:1560`); the codeword is allocated inside the commit phase (`ntt: deep pass` mark) | -- | codeword bytes (multi-threaded runs only) |
| total in these sessions | 1143 ms (the fastest run's phase mark is 0.986 s) | | |

So the 0.79 s of step 1 is the AB projection (0.86 s of a hot session), i.e. work that belongs to zero-check round 1.

**Witness-phase time for T44 and T88** (both have 176 rows = 88 cells per block, so the same; fractions applied to the 0.986 s fastest-run phase) [E]:
- projection as shipped (no skip), copy x 0.6875: **0.949 s** (the T44/T88 witness barely changes);
- projection rewritten to skip dead 64-byte lines (22/32 lines): **0.717 s**; with the lever's 163 live rows (21/32 lines): **0.694 s**;
- ideal row-proportional including the builder: 0.681 s.
The builder cannot shrink (compress compute is fixed per block), so about 0.11 s is a floor. The line-skipping projection is new code (the tight block of 1,408 bytes is 1.375 outer windows of the shipped 1,024-byte windows, so the window plan must change).

## 2. The 163-row lever

### (i) Zero-check at 10,432 useful bits [M] (`step1_zc.rs`, same session, 7 runs x 2 sessions, basic path)

| useful bits | round 1 | round 2 | rounds 3+4 | tail | total | ratio to 15,409 |
|---|---:|---:|---:|---:|---:|---:|
| 15,409 | 1205.4 | 724.6 | 695.1 | 65.8 | 2691 ms | 1 |
| 11,264 (176 rows) | 859.9 | 538.9 | 541.0 | 65.8 | 2006 ms | 0.745 |
| **10,432 (163 rows)** | 819.8 | 506.1 | 513.5 | 65.5 | **1905 ms** | **0.708** (ideal 163/241 = 0.676) |

Per-round ratios 0.680 / 0.698 / 0.739 / 1.0. 10,432 vs 11,264: 0.950 (ideal 0.926). Lever saving at the measured scaling: 2.297 x (0.753 - 0.708) = **0.10 s** (the peer's 0.13 s assumed ideal scaling). Production-path analogue (kernels specialised for 15,409 fall back) [P]: 0.854 x 0.708/0.753 = 0.803.

### (ii) The circuit without input rows and without a constant slot (`step1b_circuit.py`, `raw/step1b_circuit.out`) [M]/[N]

- Layout [N]: carry rows 0..162 (10,416 bits + 16 zero), input rows 163..175 (832 bits): 176 committed rows = 88 cells, 163 live rows in zero-check and projection.
- Affine forms with public offsets: the constant column becomes an offset bit per row (5,075 rows with kappa_A = 1, 3,377 with kappa_B = 1); nnz(A0) 26,671,010, nnz(B0) 18,443,360 over committed columns only (the constant column is gone).
- 20 random inputs: carry rows `(A z + kappa_A)(B z + kappa_B) = z`: **0 violations**; the 512 output bits as affine forms equal the reference compression: **0 violations**.
- Offsets depend only on public constants (switching `block_len`/`flags` 64/11 to 0/0 changes 6,176 row offsets; they never depend on the witness); the verifier-side `kappa~_A(r) = sum_x eq(r,x) kappa_A[x]` is computed from public data in O(2^14) and equals the adjoint's constant-leaf coefficient (10 random trials, 0 failures); the XOR-DAG adjoint with seeds on carry rows only equals direct evaluation.
- In Flock's own matrices (dumped `a_0`, `b_0`): all **832 of 832** input-slot rows are `A = [slot], B = [Z_CONST]` and the constant row is `[512] x [512]`: tautologies once `z[Z_CONST] = 1`; exactly **10,416** rows have a multiplicative `B`. So the dropped rows are exactly the tautological ones.

### Adversarial scrutiny: does anything change the statement proved?

My independent conclusion: **the set of satisfying committed-bit assignments and the extractor's output are unchanged, but the lever is not "free": it changes the relation instance and, in code terms, the opening side. Three things must be stated, and one condition limits it to the packed design.**

1. **Same satisfying set.** Dropped rows are tautologies when the constant is 1; with public offsets the constant is not a witness cell at all, so Flock's constant-wire pin (which closes the all-zero-witness gap) is not needed. The a, b tables at the dead rows are zero because A0, B0 have empty rows there, and lincheck enforces that (the same mechanism as Flock's padding rows). Padding blocks must still hold a valid compression of zero input (kappa_A kappa_B is not 0 on many rows), as in Flock.
2. **Booleanity: automatic only because the commitment is packed.** Every cell decomposes uniquely into 128 bits (K08 `coordinate_complete`), so no input row is needed to force a bit. In the **unpacked** field-valued corollary (PACKING_STUDY section 1.3(a)) the input rows *are* the Booleanity checks (re-encoded as `z*z = z`); dropping them there would let an input be any field element. The lever is valid for the packed design only. Input bits stay bound: A and B read them, and the packed opening of the committed vector covers inputs and carries alike.
3. **The C table must be masked, and then the c-claim is not a plain evaluation of the committed polynomial.** With empty A, B rows at the input rows and `c = z`, 374 of the 832 input rows would violate `a b = c` on a random witness (measured), so `c` must be `z` with inputs zeroed. Flock's code treats `c == z` and opens the c-claim as an ordinary evaluation of `z~` at the c point; with a masked table that is false (`z~(point) != c~(point)`), so the verifier's c check and the opening would reject an honest proof. The fix is a K-linear claim with weights `eq` times the (public, row-level) mask: the trace-dual ring-switch argument works for any cell weights, so the construction is sound in kind, but (a) the opening side **changes** (it is not "unchanged"), (b) the verifier builds a dense or tensor-masked kernel for this claim, (c) the mask boundary falls inside cell 81 (rows 162/163), so one cell needs bit-level weights, and (d) the cost is one more N-cell pass: **+0.044 s [N]**, included above. This is new, unproved protocol surface on top of the tight layout.
4. **Inputs and outputs are not bound to anything in the benchmark statement ("circuit satisfiability only")**; a real application needs linear claims on committed bits (inputs) and on affine output forms (verified through the same lincheck/linking batch, with public offsets). Not modelled, same as step 1.
5. The relation is general square R1CS with public part (z = (x, w), x = (1, ...)): the offsets are the standard `A_pub x` row combinations of SPEC section 4, and C is a projector rather than the identity, which the generic R1CS interface already allows; but the packed theorem is a new theorem anyway (PACKING_STUDY section 0), so the new instance and the masked claim are additional items for that theorem, not covered by any proof today.

Whether the peer's belief that "dropped rows are tautologies and input bits stay committed" holds: **yes for the satisfying set, no for "opening side unchanged".**

## 3. Re-run (`step1b_target20.py`)

See section 0 for the table; additional lines (fastest-run, total s; ratio vs Fast): T44 lever with witness x0.6875 incl. builder 4.050 (0.760); T88 3.935 (0.739). Hypothetical Flock Fast re-arithmetized with the same tight circuit and its own 2^25-cell commitment: 4.76 s (witness unchanged, 10.7% below Flock Fast), 4.49 s if its projection also skipped lines (15.7%), 4.66 / 4.39 s with the lever's zero-check (12.6% / 17.6%). So against a Flock with the same circuit and a projection that skips dead lines, T44's lever central (4.06 s) is 7.4% faster and T88 (3.95 s) 10.0% faster; against a Flock that keeps its shipped projection, 12.8% and 15.2%.

## 4. Uncertainties

1. **The projection rewrite.** Central lever numbers assume the AB projection skips dead 64-byte lines (-0.23 s); the shipped code does not, and the tight block (1,408 bytes) does not match its 1,024-byte windows. Without it T44 is 4.32 s (0.810).
2. **Zero-check kernels.** 0.708 is the basic path; the production kernels are specialised for 15,409 and fell back to 0.854 when overridden (0.803 [P] for 10,432).
3. **Merkle kernel and the masked-C claim.** Tuned batched kernels for 704/768 B leaves (T44) and the two-chunk 1,408 B leaf (T88, composed) are not in the checkout (without them +0.5 s); the masked-C claim cost (+0.044 s) is counted, not built.

## 5. Not obtainable here

A SIMD tight generator, a rewritten projection (not measured, only its line-proportional bound), a Rust `LincheckCircuit` for the tight circuit, production-kernel timing at 10,432 with a specialised kernel, the masked-C opening (built or measured), IO binding costs.
