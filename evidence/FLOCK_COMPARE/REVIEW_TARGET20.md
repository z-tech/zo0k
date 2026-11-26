# Review of target20_tight.py / target20_zkoff.py

Reviewer: independent, read-only. Labels: [M] measured unit, [C] counted/computed with the SPEC generator, [E] estimate. Packed Bizook is UNPROVED.
Scratch: /private/tmp/claude-502/-Users-zitek-Documents-GitHub-bizook/6cfec05f-ccfc-41f9-b7ca-bc6253fb8af3/scratchpad/r/{gen.py,fix.py}

## 0. Reproduction
Both scripts, run unchanged (`python3 -B`), reproduce target20_tight.out and target20_zkoff.out byte for byte [M]. The arithmetic is internally consistent. The defects are in what is reused.

## 1. Units imported from model.py
- Correct: BLOCK_NS, MULADD_NS, F_PROD, copy_ns, xof_GBps, and the salt-block rule; zero-check/lincheck/witness are Flock fastest-run phases.
- target20_tight.py:33. `NTT_NS[(logn0,64)]` is a 64-lane unit. (19,64) is absent, so T88 uses a hard-coded 1.31. 22/44/88 lanes were never measured (micro2 has only 8/16/32/64); at k=21 the 32-lane unit is 1.419 vs 1.361 (+4%). Unmeasured, about +-0.03 s.
- Merkle leaf bytes: T88 leaf = 1408 B + 16 B salt = 2 BLAKE3 chunks, so about 24 compressions (one parent), not 23; micro2 only measured leaves up to 1024 B (one chunk). About +0.02 s. T22: 352+16 = 368 B = 6 blocks, but line 39 charges 6+1 = 7. Overcharge about 0.07 s.
- Line 43. The level-0 and later-level kernel and blinder row is copied from the 64-column profile, but it depends on the shape. Corrected [C]: T88 0.008 (was 0.017), T22 0.036.

## 2. t_0, later levels, budget (generator re-run, prof(mu0,4,2), q=2^25-64) [C]
Reasoning on zero columns: a fixed-zero column is a known zero codeword. The interleaved-code distance, the query bound and the fold error are those of the full-width m-column profile, or better. Using the full-width profile is a valid (conservative) bound. But "full width" is 128 columns for T88 and 32 for T22, not 64. The 64-column profile is exact only for T44 (K0 = 2^19+pads, same code length and later levels).

| shape | profile | t_0 | levels | lambda_q | margin f1 / col-union | proof (live cells only) |
|---|---|---|---|---|---|---|
| T88 | 128 cols, n0=2^19 | 247 | 4 (K1=16524) | 102 | 0.54 / **0.11 bit** | 642 KB (author 669) |
| T44 | 64 cols, n0=2^20 | 249 | 4 | 103 | 1.23 / 0.60 | 502 KB (matches) |
| T22 | 32 cols, n0=2^21 | 249 | 4 (K1=65677) | 103 | 1.16 / 0.57 | 439 KB (author 422) |

Budget holds at all three. T88 margin is thin (0.11 bit column-union).
Defect, tight.py:22,26,49: later levels depend on K0 = rows. T88 later levels cost 0.053 s (author 0.103); T22 cost 0.218 s (author 0.103). The proof formula at line 49 also ignores the different later levels.

## 3. Scaling arithmetic
- Zero-check x176/241 (line 44). Flock skips at 128-bit chunk granularity: `useful_chunks = div_ceil(useful_bits,128)` (blake3.rs / common.rs:651), so 121 vs 88 chunks (0.727, not 0.730; immaterial). Unverified: whether rounds 3+ and the tail skip. Function names show padded variants for rounds 1-4. If only rounds 1+2 scale, T44 is about 4.27 s (19.8%); round 1 only, about 4.47 s (16%). Measure step 1(a).
- Omitted: later-level folds, 0.0155 s [C] (the "masked folds, all levels" row) and the front-end masks (56 us). Both negligible.
- Risk not covered by the "pessimistic" witness case: the tight circuit inlines b_new/d_new. The blake3.rs docs say that makes the matrices much denser. a,b,c packed rows are built in the witness phase, so witness and zero-check inputs can get slower than 1.0x. The "50,000 gates" figure for the lincheck adjoint is not evidenced in the repo.
- The hypothetical Flock (line 62) scales zero-check and witness but not lincheck. Reading is ambiguous; it is not double counting.

## 4. ZK-off
Removed: salts, salt block, one transform layer (K0 from 2^19+249 to exactly 2^19 gives L 20 to 19), blinder/W2/G2/G_a row, masks.
- Defect, zkoff.py:29: the "blinders + ... queries/openings" row (about 2 ms) also holds the query/opening work that a non-ZK proof still needs; the masks row includes the trace-dual link and the hidden-product work, which may still be required. Numerically about 2 ms.
- The layer saving needs K0 <= n0/2 exactly. The generator's C0=1 (3l+1 extra cells) must also be ZK-only. If one cell remains, encode keeps L=20 and the T44 saving drops from 0.082 to about 0.054 s (about 1.3%).
- The 4x in "4 K (m-1)" folds (B01 section 5.2) is probably mask-induced; a plain fold is K(m-1). Not removed, so the ZK-off saving may be understated by about 0.13 s at T44 (level 0) [E, unconfirmed].
- The profile was not regenerated without ZK (t_0 would shift by about 1).

## 5. Corrected numbers (fix.py; per-shape profile, T22 Merkle 6 blocks, folds ge1 included, zero-check 176/241, ZK on) [E]
| | witness 0.73 | witness 1.0 |
|---|---|---|
| T88 | 3.935 s, 26.2% / 31.9% faster (Fast / Secure) | 4.201, 21.2% / 27.3% |
| T44 | 4.064, 23.7% / 29.7% | 4.330, 18.7% / 25.1% |
| T22 | **4.294, 19.4% / 25.7%** | **4.560, 14.4% / 21.1%** |

T22 misses 20% vs Fast even with witness scaling (author: 20.7%). T44 and T88 stand only if witness scales. T44 with witness 1.0 misses vs Fast (18.7%).

## 6. Defect list
1. tight.py:22,26,43,49 (and TARGET20.md section 3 assumption 5): later levels, t_0, kernel row and proof bytes reused from the 64-col profile; wrong for T88 (128 cols) and T22 (32 cols). T22 proof 439 KB, later levels +0.115 s, so 4.29 s. T88 proof 642 KB.
2. tight.py:39: T22 salted Merkle over-charges one block per leaf.
3. tight.py:33: 22/44/88-lane NTT units unmeasured; 1.31 hard-coded for k=19.
4. tight.py:42-43: later-level folds omitted.
5. tight.py:44: zero-check scaling unmeasured for rounds 3+; sensitivity 0.2-0.4 s.
6. zkoff.py:29: drops query/opening and link rows with ZK-only rows; the ZK-off layer saving hinges on C0=0.
