# PROTO progress (crate: /Users/zitek/Documents/GitHub/bizook/rust/bizook-pk)

Packed Bizook, the tight layout, the zero-column commitment and the masked-C opening are UNPROVED. Single thread, Apple M1 Pro, same kill
switches as steps 1/1b, BLAKE3, medians of 7 after warm-up; `ckN_*.txt` are the raw outputs. [M] measured, [E] estimate.

## Verdict first

**No verdict can be given: there is no end-to-end prover or verifier. Checkpoints 1, 2 and 3 are done and measured; checkpoint 4 (masked-C opening) and the end-to-end B^pk protocol are not built.** The kernels that exist did not miss their estimates in a way that makes 0.80x impossible, so I did not stop for a gap; I stopped because the remaining work (back end, masks, gadget, link, verifier) is far larger than this session (see "What is missing").

Mixed sum, NOT a measurement: measured kernels 0.234 (witness) + 1.92 (zero-check) + 1.17 (level-0 commit, ZK on) = **3.32 s**, plus the unbuilt parts at their step-1b model values (lincheck 0.121, sigma1 + link 0.218, masked-C claim 0.044, level-0 folds 0.170, levels >= 1 0.110, kernel update/blinders 0.017 = 0.68 s) = **about 4.0 s [E]**, i.e. 0.75 of Flock Fast (5.33 s fastest-run), 0.69 of Flock Secure (5.78 s), against the 4.26 s / 4.62 s thresholds. The unbuilt 0.68 s is exactly the part that would carry the glue overhead; do not read this as a result. Security targets unequal (Bizook 2^-100 unique decoding without grinding; Flock Fast 100-bit Johnson + OOD + grinding; Flock Secure 120-bit unique decoding).

## Checkpoint 1: tight witness generation [done]
- `src/tight.rs`: 11,249 irreducible slots, 163 live rows + 13 input rows = 88 cells per block; a, b, masked c tables at Flock's 2,048-byte block stride (only 163 rows written; calloc pages untouched), compact committed vector 1,408 B per block.
- Tests: output equals a reference compression, row identity a&b = c on every live row, zero tail, sizes. 2^18 blocks: **0.234 s [M]** (estimate in step 1b: builder 0.15 + copy 0.08).
- The "projection with dead-row skip" is not a separate pass here: the vendored basic-path zero-check does its own round-1 projection with the padding skip (its time is inside checkpoint 2), which on this host is faster in total than the shipped witness-phase projection (0.86 s).

## Checkpoint 2: tight-layout zero-check [done with the vendored kernel; own all-round-skipping kernel NOT written]
- `zerocheck::prove_packed_padded` (vendored, unmodified) with `PaddingSpec{14, 10432}` on the tight tables: **1.92 s [M]** at 2^18 blocks (step-1b estimate 1.63 s from a production-path ratio; the basic path measured 1.905 s in step 1b). Verifier accepts, claim equal.
- Tests (`tests/zerocheck_tight.rs`): honest proofs verify at 2^3..2^8 blocks; a flipped carry bit in c rejected; a flipped bit in b rejected; tampering of round1_ab, round1_c, first and last round messages, final a and final c evaluations rejected.
- Not done: a kernel skipping dead rows in all within-block rounds (Flock's skips rounds 1-4 partially: measured ratios 0.68/0.70/0.74 of the 15,409 times, tail fixed); no masks.

## Checkpoint 3: batched salted-leaf Merkle and level-0 commit [done]
- `src/commit0.rs`: 44 lanes as groups 32+8+4 (the vendored transform needs power-of-two lanes), pads (249 + 1 carried per column) and salts when ZK is on, one skipped layer and 704-byte leaves when off; leaf = row 704 B || salt 16 B || 48 zero bytes = 768 B through the extended batched kernel.
- Tests: tree leaf hashes equal the generic per-leaf hash and a path verifies (both modes), lane groups equal single-column transforms, salts fresh per commitment and per leaf.
- 2^18 blocks (n0 = 2^20, 2^19 message rows): ZK on **1.16 to 1.19 s [M]** = gather 0.038 + NTT 0.62-0.64 + leaf assembly 0.036 + salts 0.023 (BLAKE3 keyed XOF, 16 MiB) + Merkle 0.44; ZK off **1.09 s** (NTT 0.596, Merkle 0.410). Step-1b model for the same rows: encode 0.577 + Merkle 0.445 + salts 0.018 + copies 0.024 = 1.06 s: the measurement is 0.10 s higher, mostly the NTT (+0.05) and the gather/assembly passes (+0.05).

## Checkpoint 4: masked-C opening [NOT built]; end-to-end B^pk [NOT built]
Findings that matter for whoever continues:
1. The vendored zero-check cannot be masked from outside: it computes messages, absorbs them and samples challenges internally, and it ends by sending the final a, b, c evaluations in the clear (not zero knowledge). The front mask, skip-round mask and hidden product gadget need either a fork of the round kernels or a wrapper that rewrites observed messages and post-processes the proof, plus the claims L1-L3 routed into the batched linear claim instead of being revealed.
2. Address mapping: the zero-check works in a 2^14-bit block address space, the commitment is compact (88 cells per block). Every claim becomes `eq_block(r_blk) (x) w_pos` with a public position weight vector w_pos over the 11,264 committed bits; the c claim has w_pos = eq_pos masked to rows < 163, and the mask boundary falls inside cell 81 (rows 162/163), so one cell needs bit-level weights. The captured round-1 C tensor of the vendored zero-check (`prove_packed_padded_capture_s_hat_v_c`) is computed from the (masked) c table, so the ring-switch vector for the masked claim comes for free; the kernel side (sigma1 dense, +1 pass) is not written.
3. Back end (SPEC v3.4 section 5): level-0 code switching over 44 live lanes, fold masks (sum-zero), per-level fresh pads, W2 auxiliary word, blinded terminal, kernel updates by transposed encodes, query/opening phase and Merkle multiproofs; none of it is in `rust/bizook` in a form that matches v3.4 (B02: 23 of 36 delta rows are implementation mismatches). RUST_ADAPT planned about 60 engineer-days for the crate and PACKING_STUDY about 30-50 more for packing.

## Tests run
`cargo test --release --offline`: 5 unit tests + 3 integration tests pass (`tests.txt`). Required end-to-end verifier tests (false witness at the protocol level, tampered full proof, wrong block count, non-Boolean cell, 2^18 acceptance) cannot exist without the protocol; only the zero-check-level analogues above exist.

## What an x86 16-thread run needs
An x86-64 Linux host with AVX-512 (the vendored zero-check/NTT specialisations), `RAYON_NUM_THREADS=16`, the `_parallel` NTT entry points for the lane groups (currently single-threaded calls), a per-thread-count warm-up, and the thread-pool/NUMA pinning Flock's ranked worker uses; the new code is rayon-based and portable. The same hash (BLAKE3) and the 0.80x thresholds must be re-measured against Flock on that host.


## Apple baseline (2026-11-23, STEP1C): STOP POINT, read before continuing

The user's target is the Apple Silicon track. Re-measuring Flock from the Apple tree (`Layr-Labs/flock-challenge` @ 13f9c4b2, the leader's commit) on this M1 Pro gives **2.08 s (Secure) / 2.12 s (Fast) single thread, fastest run** (medians 2.11 / 2.36 s), against the 5.78 / 5.33 s of the x86-track tree used above. The 0.80x thresholds become **1.66 s / 1.70 s** (fastest-run basis). Details, track facts and sources: `../STEP1C.md`.

Consequences for this crate:
1. The vendored `flock-core` is the x86-track tree. Its zero-check (checkpoint 2: 1.92 s) is about 3.5x slower than the Apple tree's (0.55 s on the 15,409 layout, about 0.39 s estimated for 163 live rows). The checkpoint numbers above are valid only against the old baseline.
2. Estimate for the full ZK prover against the new baseline (`../step1c_estimate.out`): central T44 2.25 s (1.09 of Secure, 1.06 of Fast: SLOWER), optimistic 1.66 s (0.80 / 0.78). The gap to 0.80x in the central case is about 0.55 s; it closes only if all of these hold: vendored kernels replaced by the Apple tree's, a NEON tight witness generator (0.09 s instead of 0.234 s), a dead-line-skipping AB projection arm, a zero-check that scales 0.708 with live rows in the Apple kernel (unmeasured), and the Bizook-specific open-side rows (sigma1, masked-C, folds, later levels: 0.56 s at my measured generic units) at Apple-tree efficiency (0.10 s).
3. Stop rule applied: no further build of checkpoints 4 to 8 (masked zero-check fork, masked lincheck, link, back end, end-to-end verifier) was started. They remain unbuilt; the restart list, in order, is:
   a. replace `vendor/flock-core` by `flock-challenge`'s `flock-core` (licence and file list as in README) and re-run checkpoints 2 and 3 against it (measure the tight zero-check, the NTT-to-Merkle commit at 44 lanes, the AB arm with dead-line skipping);
   b. only if the re-measured sum (witness + zero-check + commit + lincheck, ZK-off kernels) is below about 1.2 s, continue with the masked front end, back end and verifier (a ZK-on prover has roughly 0.4 to 0.5 s of Bizook-specific work on top); otherwise report the gap;
   c. open design points recorded in the Checkpoint 4 section above (masking inside the vendored kernels, masked-C claim, cell 81 boundary) still apply.

## Restart step (a) done (2026-11-23): Apple flock-core vendored; kernels re-measured; GATE FAILED, STOP

`rust/bizook-pk/vendor/flock-core` is now `flock-core` of `Layr-Labs/flock-challenge@13f9c4b2` (one edit: merkle leaf dispatch 384/448/704/768; README lists files and attribution). Builds, 8 tests pass (`cargo test --release --offline`). Single thread, no GPU, STEP1C kill switches, medians of 7, `ck_apple_1.txt`, `ck_muladd_apple.txt`, `apple_kernel_sum.py/.out`:
- tight witness (own scalar generator): **0.232 s** [M] (NEON generator 0.09 s not built)
- zero-check at 163 live rows incl. its internal round-1 AB projection (basic path `prove_packed_padded`, Apple kernels): **0.991 s** [M] (x86 kernels 1.92 s), verifier accepts; the Apple tree's separate AB arm cannot be reused: `Round1AbInner` has no public constructor in this tree (the AB arm is fused into the private NEON witness builders), so "AB arm with dead-line skipping" is only an estimate (0.358 x 21/32 + zero-check 0.553 x 0.708 = 0.627 s fused)
- commit, 44 lanes (32+8+4), 768-byte salted leaves, ZK on: **0.882 s** = gather 0.038 + NTT 0.329 + assembly 0.035 + salts 0.024 + Merkle 0.441; ZK off (704-byte leaves, skipped layer): **0.867 s** (the Apple `from_layer` path is slower than its full transform: NTT 0.386 vs 0.329). The Merkle tree (0.44 s, 32 ns per 64-byte block) is not sped up by the Apple tree and is half of the commit.
- lincheck on the tight XOR DAG: **not built** (Python adjoint only, step 1); estimate 0.082 s
- generic F128 mul-add unit with Apple tree code: 1.82 ns (operator*), NEON const-multiplier kernel 3.05 ns in a plain loop (slower). The Apple tree's cheap opening (0.097 s) comes from non-generic algebra.
**ZK-off kernel sum (witness + zero-check incl. AB + commit + lincheck [E]) = 2.17 s against the 1.2 s gate: over by 0.97 s.** With the three kernel levers (NEON generator -0.14, fused AB arm + zero-check with dead-line skipping -0.36, [commit lever 0]) 1.67 s: over by 0.47 s. Full ZK-on estimate: 2.70 s as built (1.30 of Flock-Apple Secure), 2.19 s with levers (1.06), 1.97 s with the rate-2/3 coset lever (0.95), 1.55 s (0.74) only if the open side (0.53 s of generic mul-add rows) also reaches Apple-tree structured-kernel efficiency. Thresholds 1.66 / 1.70 s.
Stop rule applied: checkpoint 4 (maskable zero-check fork) not started. Cheapest levers, by seconds: structured open-side kernels 0.43, fused AB+zero-check 0.36, coset rate 0.22, NEON generator 0.14.
