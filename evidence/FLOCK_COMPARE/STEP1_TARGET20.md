# TARGET20 step 1: measurements behind the tight-layout estimate, and the estimate re-run

Date 2026-11-22. Step 1 only: measurements, no protocol code, no `rust/bizook-pk`. Scratch copy `/private/tmp/flock_cmp/zlock` of the pinned checkout (the checkout and `target20_tight.py` untouched). Single thread (`RAYON_NUM_THREADS=1` plus the kill switches of `STAGE1.md` §1; process CPU/wall 0.85 to 1.01), Apple M1 Pro, BLAKE3 for Merkle and Fiat-Shamir, median of >= 5 runs after one warm-up (7 per session for zero-check, 5 for the production-path runs, 2 sessions each). Labels: **[M]** measured, **[N]** counted, **[C]** SPEC generator, **[E]** estimate. Packed Bizook, the tight layout and the zero-column commitment are **UNPROVED**. `REVIEW_TARGET20.md` is taken as superseding `target20_tight.out` (per-shape profiles used; 22/44/88-lane units measured here).
Files: this note, `step1_circuit.py` + `raw/step1_circuit.out`, `step1_target20.py` + `step1_target20.out`, `raw/` (`s1a_*`, `s1a2_*`, `s1b_*`, `s1c.txt`, Rust sources `step1_zc.rs`, `step1_wit.rs`, `step1_dump.rs`, `merkle_dispatch.diff`).

## 0. Answer

| TARGET20 §3 assumption | verdict | numbers |
|---|---|---|
| 1 zero-check scales with live rows (0.730) | **held, slightly worse** | 0.753 [M] (basic path, all heavy rounds scale); 0.854 [M] on the production path with `useful_bits` overridden (kernels specialised for 15,409 lose their special cases) |
| 2 witness generation scales with slots written | **not established** | Flock's generator alone is 0.195 s of the 0.986 s witness phase; a scalar tight generator is 0.261 s (1.34x slower); bytes written 0.688x [M]. The other 0.79 s was not decomposed |
| 3 encode and Merkle units at 44/88 lanes equal the 64-lane units | **held for T44, T88; failed for T22; Merkle only with a new kernel** | encode +3% (44 = 32+8+4 lanes), +1.5% (88 = 64+16+8); T22 (22 lanes) +45% (small lane groups cost 2.9 to 4.1 ns/butterfly); Merkle 32.2 to 32.6 ns/block with batched kernels for 704/768/384/448 B leaves, but **2.2x (70 ns/block) through Flock's shipped kernel**, which batches only 64..1024 B powers of two |
| 4 the denser circuit costs the prover nothing in lincheck | **held on the XOR-DAG route** | DAG 58,922 vs 58,982 XOR gates (ratio 0.999); but nnz(A0) 26.7M vs 15.2M (1.75x), nnz(B0) 18.4M vs 5.8M (3.17x), so a matrix (CSC) route would be 2.1x Flock's |
| 5 later levels cost what they cost in the 64-column profile | **failed for T22, held for T88** | per-shape [C]: T88 0.055 s, T44 0.110 s, T22 0.224 s (reference 0.103 s) |
| 6 the tight circuit proves the same statement | **held** | symbolic builder reproduces Flock's `a_0`, `b_0` exactly (15,409 rows, 0 differ, nnz 15,215,618 / 5,812,479); tight rows hold on 20 random inputs (0 violations); outputs as linear forms equal a reference compression; tight carries equal Flock's witness carries (89,992 bits, MATCH) |

**Re-run estimate, fastest-run basis (thresholds 0.80x: Fast 4.26 s, Secure 4.62 s), central scenario (zero-check 0.753, witness unchanged, tuned Merkle kernel built):**

| layout | prover [E] | vs Flock Fast | vs Flock Secure | median basis (Fast 5.59 s, Secure 5.78 s) | proof [E] | profile [C] | ZK off |
|---|---:|---|---|---|---:|---|---|
| **T88** (88 live of 128 columns, n0 = 2^19) | **4.30 s** | 0.807 (19.3% faster) | 0.744 | 5.41 s: 0.773 / 0.749 | 642 KB | lambda_q 102, t_0 247, column-union margin **0.11 bit** | 4.24 s (-1.5%) |
| **T44** (44 of 64, n0 = 2^20) | **4.42 s** | 0.829 (17.1% faster) | 0.764 | 5.56 s: 0.795 / 0.770 | 502 KB | lambda_q 103, t_0 249, margin 0.60 bit | 4.33 s (-2.0%) |
| **T22** (22 of 32, n0 = 2^21) | **4.95 s** | 0.929 (7.1% faster) | 0.856 | 6.26 s: 0.895 / 0.867 | 439 KB | lambda_q 103, t_0 249, margin 0.57 bit | 4.87 s (-1.7%) |
| Flock Fast / Secure for reference | 5.33 / 5.78 s | | | 6.99 / 7.22 s | 437 / 650 KB | 100-bit Johnson+OOD+grinding / 120-bit unique | |
| **Hypothetical Flock Fast / Secure re-arithmetized with the same tight circuit, own 2^25-cell commitment (ratios vs the real Fast / Secure)** | 4.76 s (witness unchanged); 4.45 s (witness x0.688) | 0.894 (witness unchanged) / 0.836 (x0.688) | 0.902 / 0.848 | | 437 KB-class | | |

Security targets: Bizook 2^-100 unique decoding, no grinding (all three); Flock Fast 100-bit list decoding + grinding; Flock Secure 120-bit unique decoding. **Unequal.**

**Is any layout within reach of 0.80x against both Flock Fast and Flock Secure? Only T88, and only just; T44 falls short.**
- Against Secure T88 and T44 clear 0.80 in every scenario except the zero-check-0.854 and pessimistic-corner cases (T88 0.784 / 0.805, T44 0.804 / 0.825); T22 never does (0.856 central).
- Against **Fast**: T88 central 0.807 (4.30 s vs 4.26 s: gap **0.04 s, 0.9%**) on the fastest-run basis and 0.773 (met) on the median basis; T44 central 0.829 (gap **0.15 s, 3.6%**) fastest-run, 0.795 median (met by 0.03 s). With a witness that scales with bytes (x0.688) T88 is 0.749 and T44 0.771 (both met). With zero-check at the production-path 0.854 or a scalar generator or an unchanged lincheck, T88 is 0.82 to 0.87 and T44 0.84 to 0.87 (**missed**). The pessimistic corner (all three) gives T88 0.873, T44 0.895.
- So the target is **not met by estimate with margin**; T88 sits on the line and T44 is 3.6% short on the stricter basis. The result is decided by three things that step 1 could not pin: how the 0.79 s non-generator part of Flock's witness phase scales (§3), whether the zero-check keeps its 0.75 scaling in a kernel specialised for the tight layout (§1), and whether a batched Merkle kernel for the tight leaf sizes is written (without it T44 is 0.927, T88 0.904).
- T88 needs a 128-column level 0 (fold width 7, beyond the SPEC's mu <= 4 rule and beyond any shape the Lean covers), a 0.11-bit margin and a 642 KB proof (Secure's is 650 KB).
- The brief's reserve lever (rate 2/3 on three cosets, counted about -0.25 s, +100 KB, unproved extension) was **not built or measured** and is **not applied** to any number here. If applied on paper it would bring T44 to about 4.17 s (0.78); stopping per instruction.

## 1. (a) Zero-check scaling [M]

`raw/step1_zc.rs`: `prove_packed_padded` at m = 32 on a synthetic satisfying instance (random `a`, `b`, `c = a AND b`, padding bits zeroed in every 2^14-bit block), `PaddingSpec {k_log: 14, useful_bits_per_block: U}`, 7 runs after a warm-up, 2 sessions. Medians of per-round marks (`FLOCK_GAP_TIMING`), ms:

| U | round 1 (skip + URM) | round 2 | rounds 3+4 | tail | total | wall median |
|---|---:|---:|---:|---:|---:|---:|
| 16,384 (dense) | 1249.6 | 772.9 | 742.1 | 67.8 | 2832 | 2.83 s |
| 15,409 | 1205.8 | 725.4 | 697.4 | 66.1 | 2695 | 2.70 s |
| 11,264 | 871.6 | 544.2 | 546.4 | 66.5 | 2029 | 2.05 s |
| **ratio 11,264 / 15,409** | **0.723** | **0.750** | **0.783** | 1.006 | **0.753** | |

- **Which rounds skip dead rows.** All three heavy phases get cheaper; the tail (small tables) does not. Code: round 1 derives per-window live counts from the `PaddingSpec` (`univariate_skip_optimized.rs:2398`); round 2 skips by `round2_pair_skip` / `round2_row_zero` (`multilinear.rs:70`, `:172`), both on a dead suffix; for rounds 3+ the only padding-specific code I found is the static-B/canonical-elide route gated on `useful_bits == 15_409` and x86 AVX-512 (`zerocheck.rs:1112`, `:1309`, `multilinear.rs:2113`, `univariate_skip_optimized.rs:1174`), so the measured 0.783 in rounds 3+4 has an explanation I did not verify (mechanism unknown, scaling measured).
- **Variable order.** Rows within a block are the low address bits; round 2 binds the lowest row bit (`pair_in_block_mask`) and dead rows are a suffix, so the live counts halve as 176/256 -> 88/128 -> 44/64 -> 22/32 -> 11/16 -> 6/8 -> 3/4 and skipping is structurally possible in all 8 within-block rounds. Flock's measured kernels realise it in rounds 1 to 4.
- **PROJECTION (not a measurement), skipping in all within-block rounds at the ideal live ratio 0.730, tail fixed:** 0.737 (vs measured 0.753): worth about 0.04 s.
- **Bounds for reused Flock kernels.** Rounds 1+2 only (rounds 3+4 unscaled): 0.808 [N from the table]. Production `prove_fast` with `useful_bits` overridden to 11,264 (so its 15,409-specialised kernels fall back, and the witness-phase AB projection is still built for 15,409): zero-check 2749 ms -> 2348 ms = **0.854** [M] (`raw/s1a2_fast_*`, 10 runs each; that run's proofs are invalid, it times kernels only). These are the pessimistic bounds for reused Flock kernels, not for the design.
- Absolute: basic path 2.70 s vs production 2.30 s (the specialised kernels); only ratios are used.

## 2. (b) Encode and Merkle at 44 and 88 lanes [M]

Encode (generic interleaved NTT, groups of power-of-two lanes; the transform requires a power-of-two lane count, so 44 = 32+8+4 and 88 = 64+16+8; `raw/s1b_untuned.txt`):

| layout | measured groups | sum | what the 64-lane unit predicts | ratio |
|---|---|---:|---:|---:|
| T44, k=20 | 32 lanes 0.438, 8 lanes 0.119, 4 lanes 0.065 | 0.622 s | 0.603 s (1.307 ns x 4.6e8) | **1.03** |
| T88, k=19 | 64 lanes 0.424, 16 lanes 0.109, 8 lanes 0.059 | 0.592 s | 0.583 s | **1.02** |
| T22, k=21 | 16 lanes 0.593, 4 lanes 0.254, 2 lanes 0.181 = 1.028 s; or 32 lanes with 10 zero columns 1.014 s | 1.014 s | 0.697 s | **1.45** |

Small lane counts are slow (k=21: 2 lanes 4.12 ns/butterfly, 4 lanes 2.89, 16 lanes 1.68, 32 lanes 1.44). Production factor 0.927 applied as in `model.py`; a leaf-assembly copy of the cells is added (the three lane groups are separate buffers).

Merkle (`raw/s1b_untuned.txt` through the shipped kernel; `raw/s1b_tuned.txt` after adding `704, 768, 384, 448` to the batched dispatch in the scratch `merkle.rs`, `raw/merkle_dispatch.diff`):

| leaf (live cells, with salt) | leaves | untuned (shipped kernel) | tuned (batched) | per block |
|---|---:|---:|---:|---|
| T44: 704 B / 720 B (salt, padded to 768) | 2^20 | 0.880 s / 0.970 s (70 / 71 ns) | 0.407 s / 0.445 s | 32.4 / 32.6 ns |
| T88: 1408 B / 1424 B (two BLAKE3 chunks) | 2^19 | 0.925 s / 0.946 s (77 / 75 ns) | **composed**: tree(2^19 x 1024 B) 0.2925 + tree(2^19 x 448 B) 0.1354 = 0.428 s (not built as one kernel) | 32.3 to 32.8 ns |
| T22: 352 B / 368 B (salt fits the 384 B padding) | 2^21 | 0.988 s / 1.028 s (67 / 70 ns) | 0.473 s | 32.2 ns |

So the unit holds at 32.2 to 32.8 ns per block **provided** a batched kernel exists for the leaf size; the shipped one does not (2.2x). TARGET20's assumption 3 is true only with that new kernel (a code change in `flock-core`-style hashing, not protocol). Review's note that T22's salted leaf over-charged one block is confirmed (the salt fits the padding).

## 3. (c) Witness generation [M]

`raw/step1_wit.rs`. **Which Flock witness path runs on aarch64:** `generate_witness_with_ab_packed_and_lincheck` uses the SIMD-lockstep quad builder `witgen_simd` (compiled for aarch64 and x86_64, `blake3.rs:4618`); the AVX2 8-wide `blake3_witgen8` and the AVX-512 paths are compiled only on x86 (`blake3.rs:99`, `:2339`, `:2725`). In `prove_fast` the witness is built by `generate_witness_with_optional_commit_from`, which on aarch64 uses non-temporal staged stores and also builds the challenge-independent round-1 AB projection (`blake3.rs:2238-2330`).

| | time (2^18 blocks, median of 7) | bytes written (z, a, b) |
|---|---:|---:|
| Flock standalone generator (z, a, b packed + lincheck stripe) | **0.195 s** | 1536 MiB |
| scalar tight generator (11,249 slots -> 88 cells/block; z, a, b rows; includes zeroing outputs) | **0.261 s** | 1056 MiB (0.688x) |
| Flock `prove_fast` witness phase (gap marks) | **0.986 s** (fastest run) | |

The tight generator's carry bits equal Flock's witness bits (8 blocks, 89,992 bits MATCH). It is scalar, 1.34x slower than Flock's SIMD generator; a SIMD version is not written. The decisive finding: the generator is 20% of the 0.986 s witness phase. The remaining 0.79 s (round-1 AB projection, prefault of the 1 GiB codeword, other fused work) was not decomposed; whether it shrinks with the layout is the largest unknown. The estimate carries three cases: unchanged 0.986 (central), x0.688 (bytes), +0.066 s (scalar generator).

## 4. (d) Tight circuit [M]/[N] (`step1_circuit.py`, `raw/step1_circuit.out`)

- Symbolic builder with the layout in force (I/O-aligned: cv 0.., out_lo 256.., const 512, m 513.., G blocks 1153 + 250g; the module doc header of `blake3.rs` still shows the older layout) reproduces Flock's matrices: 15,409 rows compared, 0 differ, nnz(A0) 15,215,618, nnz(B0) 5,812,479 (dumped by `raw/step1_dump.rs`, `build_matrices()`).
- Tight circuit: 11,249 live columns (1 + 832 + 10,416), `block_len`, `flags` folded to constants (64, 11), `b_new`/`d_new`/outputs not slots. nnz(A0) 26,676,918, nnz(B0) 18,447,570; mean carry-row weight 2561 / 1771 (Flock's 991); max 5464.
- XOR DAG (no sharing beyond the structure): 58,922 gates tight vs 58,982 Flock form; Flock's code quotes ~55K interned nodes for its plan.
- Checks: 20 random inputs, 0 violations (tight rows `(Az)(Bz) = z`, tight output forms equal the reference compression, Flock rows hold); adjoint of the XOR DAG (the `LincheckCircuit::fold_alpha_batched` semantics) equals direct evaluation over GF(2^8), 10 trials each, 0 failures, for tight and Flock circuits. **This is built and checked in Python, not as a Rust `LincheckCircuit` inside Flock's plan format.**
- Consequence: lincheck's per-block adjoint costs the same through a DAG; through a CSC matrix route it would be 2.1x (45M vs 21M nonzeros). The 2^25-cell pass part of lincheck was assumed to shrink with cells (central) and was not measured; "lincheck unchanged" adds 0.055 s.

## 5. (e) Re-run with measured units (`step1_target20.py`, `step1_target20.out`)

Row-by-row (central, ZK on, fastest-run basis, seconds):

| row | T88 | T44 | T22 | source |
|---|---:|---:|---:|---|
| witness + packing | 0.986 | 0.986 | 0.986 | Flock phase, unchanged (central) |
| column arrangement | 0.016 | 0.016 | 0.016 | copy unit |
| level-0 encode | 0.549 | 0.577 | 0.939 | measured NTT groups x 0.927 |
| leaf interleave copy | 0.008 | 0.008 | 0.008 | counted (new) |
| level-0 Merkle | 0.428 | 0.445 | 0.473 | measured batched kernel (new kernel needed) |
| salts | 0.009 | 0.018 | 0.036 | XOF 0.927 GB/s |
| levels >= 1 | 0.055 | 0.110 | 0.224 | per-shape profile [C] |
| level-0 folds | 0.172 | 0.170 | 0.166 | 4 K0 (m-1) mul-adds |
| kernel update, blinders, coins | 0.009 | 0.017 | 0.032 | counted |
| zero-check | 1.729 | 1.729 | 1.729 | 2.297 x 0.753 [M] |
| lincheck | 0.121 | 0.121 | 0.121 | 0.176 x cells/2^25 |
| sigma1 + link operand | 0.218 | 0.218 | 0.218 | 5 x cells mul-adds |
| **total** | **4.301** | **4.415** | **4.950** | |

Sensitivity (fastest-run, total s; ratio vs Fast): T88: witness x0.688 3.99 (0.749); scalar generator 4.37 (0.820); zero-check 0.854 4.53 (0.851); unbatched Merkle 4.82 (0.904); pessimistic corner 4.65 (0.873). T44: 4.11 (0.771); 4.48 (0.841); 4.65 (0.872); 4.94 (0.927); 4.77 (0.895). T22: 4.64 (0.871); 5.02 (0.941); 5.18 (0.973); 5.51 (1.033); 5.30 (0.995). ZK off removes salts, one transform layer and the blinder row: 1.5% / 2.0% / 1.7%.

Compared with `target20_tight.out`/the review's corrected table, the measured units move T88 +0.37 s (3.94 -> 4.30) and T44 +0.35 s (4.06 -> 4.42): zero-check 0.753 instead of 0.730 (+0.05 s), Merkle tuned kernel (+0.04 s for T88's two-chunk leaf), interleave copy and leaf assembly (+0.01 s), and the witness: the review's "scaling" case is now the optimistic case, the central case keeping 0.986 s as in the TARGET20 "witness unchanged" column (4.20 / 4.33 s). T22 4.29 -> 4.95 s (encode +0.33 s from small lane groups, levels >= 1 per shape).

## 6. Statements required with these numbers

- Against a Flock re-arithmetized with the same tight circuit (own commitment layout; 4.76 s with witness unchanged) the advantage is **T88 9.7% / T44 7.3% faster** (4.30 / 4.42 s); with the witness scaled by bytes on both sides (4.45 s vs 3.99 / 4.11 s) 10.3% / 7.7%. That is TARGET20's "8 to 10%" (T44 slightly below). The 20% claim is against Flock as it exists.
- M1 run provisional; Flock's x86 kernels do not run on aarch64; the target needs x86 before it is claimed. Medians drifted 31% above fastest runs; both bases shown.
- Everything exploits Flock's batch structure; the zero-column commitment, the tight layout, the 128/64/32-column full-width profiles (fold widths 7/6/5 are beyond the SPEC's mu <= 4 rule) and packed Bizook are unproved.

## 7. Inconsistencies noticed in `target20_tight.py` (noted, not fixed; some already in `REVIEW_TARGET20.md`)

- Line 33: 64-lane NTT unit for every layout; measured now (§2). Line 39: T22 charges 7 blocks plus internal per leaf, real 6 + internal with the salt inside the padding; also the Merkle formula takes `(lanes*16+63)//64` blocks for T88 although a 1408 B leaf is two chunks (one extra parent compression).
- Lines 22, 26, 43, 49: reference (64-column) profile for later levels and proof bytes, wrong for T88 (128 columns) and T22 (32 columns).
- Line 44: zero-check scaling 176/241 = 0.730 assumed; measured 0.753 (basic) / 0.854 (production).
- "Witness scales" uses the whole 0.986 s phase, of which the generator is 0.195 s.
- `TARGET20.md` §3 cites the module-doc layout of `blake3.rs` (const at slot 0, cv at 1..257); the code's actual layout is the I/O-aligned one (cv 0.., const 512).
- `step1_target20.py` labels say "zc 0.757"; the computed ratio is 0.753 (rounding of the label only).

## 8. Not obtainable / not done

- Decomposition of the 0.79 s non-generator part of Flock's witness phase; a SIMD tight generator; a Rust `LincheckCircuit` for the tight circuit in Flock's plan format; a built two-chunk batched Merkle kernel; a zero-check kernel specialised for the tight layout (the 0.854 bound shows what falling back costs); the reserve lever (deliberately not spent).
