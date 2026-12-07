# RMFE skip vs AG skip for the first zero-check round (x86 screen by count, 2026-11-30)

**Verdict: (b) not competitive on this machine, in the implementation style of our AG kernel.**
This is a count plus an estimate scaled from measured AG step times; no RMFE kernel was written or run.
The estimate is about 7 to 8 ns per 64 constraints (both arms), against the AG kernel's measured 4.22 ns.
At 16 threads that is about 46 to 50 ms, compared with the 38.6 to 39.0 ms control. Even with optimistic
assumptions (lower bound 4.8 ns, about 30 ms) it stays slower than AG's measured 25.6 to 26.6 ms.
There are four reasons:
1. The suffix is 287/96 = 2.99 bits per constraint against AG's 158/64 = 2.47. That means 21% more F128
   mul-adds and slice transposes.
2. The 96 -> 192 extension is dense and not systematic. With gf2p8affine on byte planes, cost scales with
   input bytes times output bytes: 12 x 24 per 64 blocks, against AG's 8 x 20 per 64 words. That is
   1.2x per constraint.
3. The product is a 192 x 192 polynomial product in GF(2)[x], so it needs vpclmulqdq in row/limb layout.
   This adds a byte-plane to row transpose that AG avoids. AG's product is a bytewise AND/XOR block
   convolution done in the plane layout.
4. The raw product is 383 bits per 96, or 4 bits per constraint. The kernel has to bring it back into
   bit slices.

## Sources (all public; nothing private was sent)

| Source | URL | Status |
|---|---|---|
| AG paper (Dalal, Bünz, Hemo, Rothblum, ePrint 2026/2494), Sec. 1.4 "Concurrent work", refs [Sou26a], [Sou26b] | https://raw.githubusercontent.com/succinctlabs/AG-skip-Verification-Certificate/main/F2_human_audit/paper.pdf | read |
| [Sou26b] L. Soukhanov, "RMFE-skip" (HackMD note) | https://hackmd.io/@levs57/HJkT2mEXMx (fetched via `/download`, 13,606 B markdown) | read in full |
| [Sou26a] L. Soukhanov, Hashcaster2 (Rust, Keccak GKR) | https://github.com/levs57/hashcaster2, HEAD `f52c8ef51f7245d82203695557d843d87144090f` (commit date 2026-07-05) | read `README.md`, `src/rmfe.rs`, `src/boolpoly.rs`, `src/chi_round/{prover,verifier}.rs`, `src/util.rs` |
| Background RMFE definition [CCXY18] | cited in the AG paper and HackMD | not fetched (not needed) |

Nothing was blocked. There is no ePrint or arXiv version of RMFE-skip. The HackMD note and the repository
are the primary sources, and they are the ones the AG paper cites.

## Construction (extracted)

**Origin.** The AG paper (Sec. 1.4) describes it as follows: "Bits are encoded into low-degree
polynomials over F2 by gluing together small RMFEs via the Chinese remainder theorem, products are
computed as products of binary polynomials, and the pointwise product of the bits is recovered by a
linear projection." It is genus 0, with data on higher-degree places. "Encodes 96 bits into polynomials
of degree less than 192, so that products have at most 383 bits. In prefix form, the suffix of the
product message therefore has at most 383 − 96 = 287 bits, or about 2.99 bits per data bit, compared to
158/64 ≈ 2.47 for our code. (The protocol as described in [Sou26b] sends the full product.)"

**The RMFE is in a polynomial ring, not a field** (HackMD "New plan: RMFE-skip").
- It has an embedding e: F2^s -> F2[x]_{<192} and an F2-linear projection
  π: F2[x]_{<383} -> im(e), with a∧b = e^{-1} π(e(a)·e(b)).
- It is built in F2[x]/P(x) for a square-free P = ∏ P_i. CRT reduces it to one small RMFE per field
  F2[x]/P_i, which is then lifted to the canonical representative.
- **Message length per block: s = 96 bits.** It is embedded into 192 coefficients (degree ≤ 191).
- The product has degree ≤ 382, so 383 coefficients. The code stores 384 (`PRODUCT_BITS = 384`).
- **Factor parameters differ between the two sources:**
  - The HackMD note says 24 of the 30 degree-8 irreducibles, each with a (4 bits, degree 8) RMFE. That
    RMFE comes from the supersingular curve y²+y = x³+x and was found by exhaustive search.
  - The code (`src/rmfe.rs`, `FACTORS`) uses all 30 irreducibles of degrees 4, 5, 6 and 8 that it lists:

    | Degree | Factors | Local RMFE bits each |
    |---|---|---|
    | 4 | 3 | 2 |
    | 5 | 6 | 3 |
    | 6 | 9 | 3 |
    | 8 | 12 | 4 |

    The degrees sum to 12+30+54+96 = 192. The local bits sum to 6+18+27+48 = 99, truncated to 96.
  - Either way, the result is a single public 96 -> 192 Boolean matrix (`embedding_matrix`) and a
    384 -> 192 Boolean matrix (`projection_matrix`).

**π-skip protocol (HackMD).**
- The claim is (πC)(r,s) = c with C(x,t) = A(x,t)B(x,t).
- The prover sends U(t) = Σ_x eq(r,x) A(x,t)B(x,t), which has degree ≤ 382.
- The verifier checks (πU)(s) = c, picks s', and continues with a normal sum-check on A(x,s')B(x,s')
  with claim U(s').

**What the prover computes per block, per arm:**
- e(a) and e(b) (96 -> 192 linear map). The code uses 12 byte tables of 256 x 192-bit entries.
- One clmul_192, a 3-limb Karatsuba with six 64x64 carry-less products, giving 384 bits.
  - Nothing is reduced modulo P, and no ψ/π is applied by the prover.
  - The weighting is done with a Pippenger-style bucket method. eq values are split into 6- to 8-bit
    limbs, and the 384-bit product is XORed into 2^b buckets per limb (128/b limbs), so each block needs
    16 to 22 bucket XORs of 48 B.
  - The HackMD note says "there is no packing, we need to actually multiply our boolean polynomials by
    eq-table".

**Verifier (`chi_round/verifier.rs`).**
- Reads 384 F128 elements (6,144 B).
- Applies the 384 -> 192 projection to them in F128.
- Evaluates the degree-191 result at t to check the claim, then evaluates the full U at the new
  challenge.

**Soundness of the round.** It is a univariate identity of degree ≤ 382 over GF(2^128), so the error is
382/2^128 ≈ 2^-119.4. This is derived here by the Schwartz-Zippel lemma, not stated as a number in
either source. AG: product-code distance > 1 − 2^-119 (geometric argument), or 1 − 2^-116 (elementary
argument). Packing / γ-power error terms are additional for both and were not analysed here.

**Implementation numbers reported.** Hashcaster2 README: "~220k / s Keccak permutations" on the author's
32-core x86. That figure covers the full 24-round Keccak GKR, without commitments, and needs AVX2 or
Neon+AES. No isolated first-round time is published. The AG paper reports no RMFE timings, only the
parameter comparison above. **None of these is comparable to our 39 ms.** None was reproduced.

## Per-constraint counts in our AG kernel's style (estimates, except where marked measured)

Style:
- Packed constraint bits are turned into byte planes.
- Linear maps use gf2p8affine with broadcast 8x8 blocks.
- Products are computed, then transposed into bit slices of 128 blocks.
- Each group has one `zook_add_scaled` (an F128 mul-add per suffix coordinate) with one weight per group.

For RMFE, the 287-coordinate suffix can be produced by accumulating 287 raw product coefficients chosen
so that, together with the 96 prefix functionals (rows of e^{-1}π), they form a basis of the 383-dimensional product space. Such a set exists by linear
algebra.
- The prefix is zero in the zero-check, as it is for AG.
- The C arm's contribution is linear in c and costs the same per constraint as AG's C arm, which was also
  excluded from the AG screen.
- Under this choice the message differs from the AG-paper "prefix form" only by a public F2 change of
  basis.

This was not verified in code. Whether the 287 coordinates can be byte-contiguous (36 bytes instead of
all 48) was not checked, so the table below gives that step as a range.

Unit: **one 4,096-constraint batch** (64 AG words, or 42.7 RMFE blocks), both arms, in 512-bit
instructions. AG rows are from the kernel description in `../X86_TASKS/T1-ag-skip.md`; RMFE rows are
counted the same way.

| Step | AG (64-bit blocks) | RMFE (96-bit blocks) | Ratio |
|---|---|---|---|
| Pack bits into byte planes | 2 x (8 vpermb + 24 permutes) = 64 | 2 x 12 planes/64 blocks, same work per byte, about 64 | 1.0 |
| Extension, gf2p8affine | 2 x 8 in x 20 out = 320 | 2 x 12 in x 24 out x 2/3 = 384 | 1.2 |
| Planes -> row/limb layout for clmul | none | 2 x 24 planes, about 4 ops/plane x 2/3, about 128 | new |
| Product | bytewise AND/XOR p1, p2, p3, about 93 | 6 Karatsuba clmul64/block: 12 vpclmulqdq + about 28 xor/unpack per 8 blocks, about 213 (64 of them vpclmulqdq) | about 2.3 |
| Product -> 128-block bit slices | 20 bytes x (affine + vpermb) = 40 | 36 to 48 bytes x (byte transpose about 4 + affine + vpermb) x 2/3, about 144 to 192 | 3.6 to 4.8 |
| **Accumulation: suffix coordinates per constraint** | 158/64 = **2.47** -> 79 F128 mul-adds | 287/96 = **2.99** -> 95.7 F128 mul-adds | 1.21 |
| Total SIMD ops before accumulation | about 517 | about 933 to 981 | 1.8 to 1.9 |

**Traffic per constraint:**

| Item | AG | RMFE |
|---|---|---|
| DRAM read (packed a and b, 1 bit each) | 0.25 B | 0.25 B |
| DRAM write (streamed design) | 0 | 0 |
| Per-thread accumulators, L1 | 158 x 16 = 2,528 B | 287 x 16 = 4,592 B |
| Group slice buffer per 128 blocks | 2,528 B | 4,592 B |
| In-core intermediates: extension output | 2 x 2.47 bits | 2 x 2.0 bits |
| In-core intermediates: raw product | 2.47 bits | 4.0 bits |
| Stored-suffix variant (like T1 "stored") | 0.31 B | 0.37 B (S only), 0.50 B (raw 384 bits) |

The kernel is core-bound (T1: 16-thread over 8-thread time = 0.92; about 30 of 96 GB/s), so traffic does
not decide this. The instruction count does.

**Proof bytes in the first message.**

| | First message |
|---|---|
| AG | 158 x 16 = 2,528 B |
| RMFE-skip, prefix form | 287 x 16 = 4,592 B |
| RMFE-skip as implemented in Hashcaster2 | 384 x 16 = 6,144 B |

The sizing model leaves 3,808 B of room under 500,000 B (`../X86_TASKS/B1-sweep.md`). Assume, without
checking, that today's first message is about 64 F128 (1,024 B). Then RMFE adds about 3,568 B, leaving
about 240 B of room, and the full-product variant does not fit. AG adds about 1,504 B under the same
assumption. **This is an unchecked side risk.**

## Time estimate (ESTIMATE, scaled from measured AG single-core step times)

Measured AG step times (T1, one core, data in cache, both arms, ns per 64 constraints):

| Step | Time |
|---|---|
| Planes + extension | 2.45 |
| Products + transpose | 1.08 |
| Accumulation | 0.70 |
| **Total** | **4.22** |

This calibrates to about 0.38 ns per op for the extension step and about 0.5 ns per op for the
product/transpose step.

| RMFE step (ns per 64 constraints) | Basis | Estimate |
|---|---|---|
| Planes + extension | 2.45 x (64 + 384)/(64 + 320) | 2.86 |
| Planes -> rows | 2 ops/64 c at 0.38 to 0.52 | 0.77 to 1.04 |
| Karatsuba clmul + recombination | 3.3 ops/64 c at about 0.52 | about 1.7 |
| Product -> slices | 2.25 to 3 ops/64 c at about 0.52 | 1.2 to 1.6 |
| Accumulation | 0.70 x 2.99/2.47 | 0.85 |
| **Total** | | **about 7.4 to 8.0 (central about 7.5)** |
| Optimistic lower bound | extension 2.86 + accumulation 0.85 + all product/transpose work at no more than AG's 1.08 | **4.8** |

At 16 threads (8 cores, T1 scaling 4.22 ns -> 26.1 ms over 50.3 M word-equivalents):
- Central RMFE estimate: **about 46 to 50 ms**, worse than the 38.6 to 39.0 ms control.
- Lower bound: **about 30 ms**. That would still save about 9 ms against the control, but it is
  3 to 4 ms worse than the measured AG kernel.

Hashcaster2's own accumulation (Pippenger buckets, 16 XORs of 48 B per block) would be far more
expensive than our grouped mul-add, at about 13 ns per 64 constraints by count alone. It is not the right
way to port the method.

## Points in RMFE's favour (recorded, not decisive here)

- No curve or certificate is needed. The code is public F2[x] with CRT, soundness is a plain degree bound
  (about 2^-119.4), and the verifier is simpler.
- The block size fits our statement: 3·2^30 / 96 = 2^25 blocks, a power of two. AG has 3·2^24 words.
  How the eq/hypercube indexing would map constraints into 96-blocks was not worked out.
- Each arm's extension output is smaller per constraint (2.0 bits against 2.47). The cost loss comes from
  the 12-byte input width under byte-plane affine, the clmul/layout round trip, and the larger suffix.
- The 2.99 ratio is intrinsic to genus 0: a k-bit message needs at least 2k coefficients and 4k−1
  product coefficients, so the suffix is about 3k. The README says a 64-bit/128-coefficient variant has
  the same ratio (191/64). It would not change the verdict.

## What would reopen this

- A layout that computes the 192 x 192 polynomial product without leaving the byte-plane layout. No
  GFNI/AVX-512 instruction does a per-byte carry-less multiply, so no such route is known.
- Or an RMFE-in-ring construction with a suffix under about 2.2 bits per constraint and a systematic
  embedding. The AG paper lists combining the techniques as open.

No action is proposed until one of these exists. Idea-log row 2 ("RMFE skip alternative") can move to
REJECTED (count-based, x86, AG-kernel style). `IDEA_LOG.md` and `CURRENT_STATE.md` were not edited,
because this task restricts writing to this file.
