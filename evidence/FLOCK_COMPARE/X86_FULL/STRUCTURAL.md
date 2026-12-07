# Structural design budgets for the remaining gap (X86_FULL track 7, 2026-11-30)

Status: **paper design and arithmetic only.** Nothing here was built or run. No server was used.
Labels on every number:
- **[M]** measured (source given),
- **[C]** counted from parameters, source code or formulas,
- **[E]** estimated (the assumption is stated next to it).

Two papers were checked at abstract level only: Blaze (2024/1609) and Diamond-Posen (2023/1784). Neither
abstract gives the constants used here, so none of the arithmetic below relies on them. The arithmetic script
is `budget.py` in the session scratchpad; it is not kept in the repository.

Target for this session: Flock 0.1431 s [M, T0] / 1.5 = **95.4 ms**. Zook today: **184.5 ms** [M, X86_FULL logs].
Historical target 77.7 ms.

Machine constants [M, T0]:
- read 96 GB/s;
- write 71 GB/s;
- non-temporal (NT) write 157 GB/s;
- clock under load 2.7 to 3.25 GHz.

Where this document converts cycles to time it assumes 8 cores at 3.0 GHz, that is 24 G core-cycles/s [E].

## Bottom line

1. **Memory traffic alone does not rule out 95 ms. Compute does, at every kernel rate measured so far.**
   - Assume the 384 MiB witness is committed in full at rate 2/3, with a zero-check and an opening, and that
     every inherent pass runs at peak bandwidth. Those passes then take **29 to 47 ms**, which is 31 to 49% of
     95.4 ms [C].
   - Add the compute-bound work that cannot be avoided: encoding 377 M butterflies, hashing 623 MB, the
     bit-to-field projection and trace generation. At the best rates measured on this machine, any such
     variant comes to **about 121 ms** or more [E].
   - Only an idealized composite reaches 90 to 98 ms. In it, every pass sits at its floor at the same time and
     the NTT runs at the instruction-throughput floor of vpclmulqdq. That leaves no margin, and no stage runs
     at its floor today (measured/floor ratios are 1.0 to 1.9).
2. **No identified structural design reaches 95 ms credibly.** Of six alternatives:
   - four are rejected by count (two of them on proof size against the 500 KB cap);
   - one is marginal: a single witness stream, worth 0 to 8 ms;
   - one is worth prototyping: **an encoding domain whose twiddles lie in subfields**, a Cantor-basis subspace
     inside GF(2^32) with a GFNI byte-plane butterfly. It saves an estimated **15 to 30 ms** [E], with no
     change to proof bytes or query counts.
3. **Best achievable estimate: about 131 ms, range 120 to 145 ms [E].** This includes AG skip, the subfield
   encoding, the remaining engineering items, and a Flock-level opening. That is around parity with Flock
   (143 ms), not 95 ms.

---

## 1. Lower-bound budget of today's design

Sizes [C]:

| Item | Formula | Size |
|---|---|---|
| Witness z | 3·2^23 cells × 16 B | 402.7 MB (384 MiB) |
| Packed a = A·z, packed b = B·z | same size as z, each | 402.7 MB each |
| Level-0 codeword | 9·2^17 rows × 32 lanes × 16 B (sixteenth 7 plus the upper half of the 2^21 ambient domain) | 604.0 MB |
| Hashed leaf bytes | 1,179,648 leaves × 528 B | 622.9 MB |
| AB-inner storage for round one | from `circuit-assessment.txt` [M/C] | 0.365 GB |
| Level-0 NTT butterflies | 20 layers × 2^19 × 32 lanes (upper half) + about 20 × 2^16 × 32 (lower sixteenth) | about 377 M (upper bound; Flock's sparse first layers trim a few %) |

### 1a. Bytes per pass, today

The floor is the bytes divided by peak bandwidth: reads at 96 GB/s, writes as NT at 157 GB/s.

| Pass | Read | Write | Bandwidth floor | Today, measured | Bound by |
|---|---|---|---|---|---|
| Generation: copy-out of z, a, b | 0 | 1,208 MB | 7.7 ms | 7.8 ms [M] | memory (at the floor) |
| AB projection (round-one table) | in cache | 365 MB | 2.3 ms | about 32 ms [M] | compute |
| Commitment pass 1 (layers 1 to 8, fused into the generator) | in cache | 604 MB | 3.9 ms | about 14 ms (by difference) | compute (NTT) |
| Commitment pass 2 (12 layers, leaf hashing) plus parent nodes | 604 MB | 604 MB | 10.1 ms | 29 + 3 ms [M] | compute (NTT and BLAKE3) |
| Zero-check round one | 365 MB | — | 3.8 ms | 13 ms [M] | compute |
| Zero-check round two (rereads packed a, b) | 805 MB | — | 8.4 ms | 12 to 17 ms [M] | memory, at 1.4 to 2x the floor |
| Zero-check rounds 3 to 5 (rereads packed a, b) | 805 MB | — | 8.4 ms | 11 to 13 ms [M] | memory, about 1.4x |
| z-fold (lincheck) | 403 MB | — | 4.2 ms | 8 ms [M] | memory plus compute, 1.9x |
| Opening, level-0 witness fold | 403 MB | — | 4.2 ms | 4.5 ms [M] | memory (at the floor) |
| Opening, everything else | small | small | about 0 | about 25 ms [M] | compute and latency |
| **Total** | **3.38 GB** | **2.78 GB** | **53.0 ms** | **184.5 ms** [M] | |

The 53.0 ms total floor is counted [C].

### 1b. Passes inherent to "commit 384 MiB at rate 2/3, zero-check over it, open it"

The minimal pass set [C]:

- **Commitment.** The 576 MiB codeword is far larger than the cache, so the NTT needs at least two memory
  passes: an NT write of 604 MB, then a read and an NT write of 604 MB. That is **14.0 ms**.
  - Storing the codeword cannot be avoided by recomputing it at query time. After pass 2, one output row
    depends on 2^12 intermediate rows (2 MiB). 320 queries therefore touch about 640 MiB and redo about
    250 M butterflies [C].
- **The z write**, needed by the later passes: **2.6 ms**.
- **Zero-check.** Round one is fused into generation and adds no traffic. Rounds two onward need at least one
  read of z, provided a and b are recomputed in the core rather than stored. Rounds two to five as two
  passes: **8.4 ms**. As one pass: **4.2 ms**.
- **Lincheck z-fold.** It needs the final zero-check point, so it is a separate read: **4.2 ms**.
- **Opening, level-0 fold.** Its challenge comes after the lincheck claims, so it is a separate read:
  **4.2 ms**.

Result:

| Pass shape | Inherent bandwidth time | Share of 95.4 ms |
|---|---|---|
| Minimum (z only, rounds 2 to 5 in one pass) | **29.1 ms** | 31% |
| Rounds 2 to 5 in two passes | 33.3 ms | 35% |
| Today's shape (a and b stored and reread) | **46.8 ms** | 49% |

All three are counted [C].

### 1c. Compute floors that the bandwidth numbers hide

- **Level-0 NTT, 377 M butterflies [C].**
  - Today: about 10 to 11 G butterflies/s. This is derived from the measured pass times with hashing removed,
    an estimate. It comes to about 35 to 38 ms, consistent with Flock's 2.1 cycles/butterfly
    (X86_ZOOK, perf) [M].
  - Instruction floor for a dense GF(2^128) twiddle: about 5 vpclmulqdq per element, 4 elements per zmm,
    so 1.25 clmul per butterfly on one port. At 1.25 to 1.5 cycles/butterfly that is **19.7 to 23.6 ms** [E].
- **BLAKE3 over 623 MB of leaves: about 6 to 9 ms [E].** This assumes about 0.3 to 0.35 cycles/byte at
  16-way AVX-512. Parent nodes take 3 ms [M] ("merkle 0.003").
- **Projection plus round one.** The best measured stage is AG skip at **25.6 to 26.6 ms** [M, T1]; it is
  core-bound. The incumbent costs 38.6 to 39.0 ms [M].
- **Trace generation: about 10 ms** [M, by switching parts off].
- **Opening beyond the level-0 fold.**
  - Flock's whole opening is 15.1 ms [M, T2, instrumented worker].
  - Zook's level-1 encode alone is 38 M butterflies [C], about 3.6 ms at today's rate [E].
  - Assumed optimistic floor for the rest: about 8 ms [E].

### 1d. Composite budgets for any variant that commits the full carry witness (rate 2/3, 384 MiB)

All values in ms.

| Component | (a) Best measured rates, today's pass shape | (b) Dense-twiddle NTT at 1.5 cycles, every pass at its floor | (c) As (b) at the 1.25-cycle floor, rounds 2 to 5 in one z-only pass |
|---|---|---|---|
| Input, trace generation | 10 | 10 | 10 |
| Projection and round one (AG) | 26 | 26 | 26 |
| Commitment pass 1: max(NT write, 8 NTT layers) | 13.2 | 9.4 | 7.9 |
| Commitment pass 2: max(10.1 memory, 12 layers + 7 hashing) | 26.8 | 21.2 | 18.8 |
| Parent nodes | 3 | 1 | 1 |
| Zero-check rounds 2 to 5 | 16.8 | 8.4 | 4.2 |
| z-fold | 4.2 | 4.2 | 4.2 |
| Tails (zero-check, lincheck) | 6 | 6 | 6 |
| Opening | 15 (Flock level) | 12 | 12 |
| **Total** | **121** | **98** | **90** |

All three columns are estimates [E]. Each uses measured or counted inputs and assumes perfect overlap within
a pass and no overlap between passes. Passes cannot overlap because each needs the previous challenge.

**Conclusion of section 1.**
- With full-carry commitment at rate 2/3, the only ways to land under 95.4 ms are composites in which every
  stage runs at its floor at the same time, and the NTT runs at or below the clmul instruction floor. Today
  that kernel is measured 1.4 to 1.9x slower than that floor.
- At the rates actually measured on this machine, the budget is at least about 121 ms.
- Today's memory-bound stages run at 1.0 to 1.9x their floors. Applying even 1.3x to the memory passes in
  column (b) gives about 104 ms.
- **Verdict: not credibly reachable [E].** No variant of this shape reaches 95 ms with today's dense-twiddle
  encoding.
- The largest compute item under the designer's control without changing the witness is the encoding's cost
  per butterfly. That is what design S3 attacks.

---

## 2. Structural alternatives with complete budgets

### S1. Carry-witness compression (commit only some carries, raise the constraint degree): REJECTED by count

**Mechanism.** Commit c_i only at every k-th position. The carries in between follow
c_{i+1} = x_i·y_i + c_i·(x_i + y_i), which has degree j+1 after j steps.

**Why it fails [C, argued; not a theorem].**
- The sum bits s_j = x_j + y_j + c_j are **operands of later additions**. In BLAKE3 every addition output
  feeds another addition through XOR and rotation (dependency depth 84).
- With half the carries committed, s_{i+1} has degree 2. At the next addition the operands have degree 2, so
  the uncommitted carries there have degree 4. The degree doubles at every addition level unless that
  addition commits all of its carries again.
- Keeping downstream operands linear requires 31 fresh committed bits per 32-bit addition: the carries, or
  equivalently the sum word.
- Three-operand additions (a + b + m) need 2-bit carries, which is 62 bits: no saving.
- Byte-addition lookups commit the sum word (32 bits) plus carry-outs: 35 bits or more, more than today.

**What it would remove and add.**

| | |
|---|---|
| Best case removed | commitment ≤ 50% if degree 4 to 6 were tolerated in alternating additions. Even this does not stabilize: the degree grows again two additions later. |
| Added | zero-check degree d instead of 2, so (d+1) evaluation points per round and d linear-form arms in the skip round. Round one already costs 26 to 39 ms at degree 2 [M]. |
| Proof bytes | small (skip message 64·d cells) |
| Privacy | unchanged mask count |

**Verdict.** The committed witness of 10,416 + 896 bits per compression is at the floor for any
commit-and-check arithmetization with linear dataflow. Today's 384 MiB includes 7.94% padding [C]. That
padding is the only removable committed data short of a layered (GKR-style) proof.

### S2. Layered proof (GKR) for the adders, full or hybrid: REJECTED by proof bytes and by prover work

**The mechanism that would change the unfavourable counts in `circuit-assessment.txt`** is fewer layers per
addition through a higher prefix radix r:
- layers = 84 · ceil(5 / log2 r);
- gate degree is about r + 1, so a layer's sumcheck sends about (r + 2) cells per variable over about 26
  variables (18 copy variables plus about 8 gate variables).

Sumcheck bytes alone [C], before any polynomial-commitment, layer-evaluation or mask bytes:

| Radix | Layers | Sumcheck bytes |
|---|---|---|
| 2 | 420 | 698,880 B |
| 4 | 252 | **628,992 B** (minimum) |
| 8 | 168 | 698,880 B |
| 32 | 84 | 1,188,096 B |
| Assessment's count (6 layers per addition) | 504 | 838,656 B |

Every row is above the 500,000 B cap with zero bytes spent on the opening. Today's opening alone is
about 476 KB [M].

**Prover work [C].**
- The gate count is 2^18 × 336 additions × about 290 ANDs (Kogge-Stone): about **2.6·10^10 gates**.
- Ripple carry instead is 5.5·10^9 gates, but it needs 2,604 layers (about 4.3 MB of sumcheck).
- At even one F128 operation per gate and about 10 G operations/s on 16 threads [E], that is 0.5 to 2.5 s.

**Hybrid: GKR for a fraction f of the additions, commit the rest.**
- It saves about f × (46 ms commitment + 30 ms opening) at most.
- It costs f × 629 KB of proof.
- Only about 4 KB of proof room exists (B1-sweep: 3,808 B), so f ≤ 0.006.

**GKR for the linear parts only** (rotations and XOR, the prompt's option (b)).
- The linear parts are not committed today. They are covered by the lincheck: z-fold 8 ms plus tail 3 ms [M].
- The cost of the linear parts that matters is in the skip projection, which AG addresses.
- Maximum removable: about 11 ms. Added: a sequence of layer sumchecks. Not worth a protocol change.

**Privacy.** This needs Libra-style layer masks. As `circuit-assessment.txt` section 4 notes, the published
construction is over prime fields; a characteristic-2 sum-of-univariates mask is a new obligation.

### S3. Subfield-twiddle encoding domain (Cantor basis inside GF(2^32)) with a GFNI byte-plane NTT: RECOMMENDED for a stage screen

**What it changes.** The level-0 (and level-1 and later) Reed-Solomon codes keep the same length n, dimension
k, rate, query counts and Merkle layout. Only the evaluation **subspace** changes, together with the
representation of the coordinates inside the NTT.

**Today [C, read from source].**
- Flock's additive NTT (`flock-core/src/ntt/additive_ntt_f128.rs`) uses the LCH novel basis over the
  standard basis {x^i} of GF(2^128) with the GHASH polynomial (0x87).
- The twiddles are normalized subspace-polynomial values, generally dense in F128. They are multiplied with
  vpclmulqdq.
- The x86 kernels already have a cheaper path for "low" twiddles with `hi == 0` (`FLOCK_NO_LOW_TWIDDLE`
  switch), so part of the clmul work is already removed.

**New.**
- Take the domain basis β_0..β_20 to be the Cantor basis: β_0 = 1, β_i² + β_i = β_{i-1}.
- For this basis, Ŵ_i(β_j) = β_{j-i}. The twiddles of layer i therefore lie in span{β_1..β_{20-i}}.
- Each span lies in a subfield, so the twiddles fall into three classes [C]:

| Layers | Twiddles lie in | Number of layers |
|---|---|---|
| 0 to 4 | GF(2^32) | 5 |
| 5 to 12 | GF(2^16) | 8 |
| 13 to 19 | GF(2^8) | 7 |

**Byte-plane butterflies.**
- Each F128 cell is written as 16 GF(2^8) coordinates over a basis adapted to the tower. A zmm holds the same
  coordinate of 64 cells.
- Multiplying by a subfield twiddle is block-diagonal: 1, 2 or 4 gf2p8affineqb per output plane.

Instructions per butterfly, both outputs, u' = u + t·v and v' = v + u' [C]:

| Twiddle field | Affine ops | XOR ops | Instructions per butterfly |
|---|---|---|---|
| GF(2^8) | 16 | 32 | 0.75 |
| GF(2^16) | 32 | 48 | 1.25 |
| GF(2^32) | 64 | 80 | 2.25 |
| Weighted over the 20 layers | | | **1.33** |

For comparison, the dense-twiddle butterfly needs 1.25 vpclmulqdq on one port plus reduction and XOR work.
It is measured at about 2.1 cycles [M, Flock].

**Removed and added.**

| | Change |
|---|---|
| Removed | dense multiplies by GF(2^128) constants in: level-0 passes 1 and 2 (377 M butterflies [C]), the level-1 encode (38 M butterflies [C]), and the opening's transposed-transform kernel updates (6.3 ms [M]) |
| Added: conversion | one fixed field-representation change ψ per message cell, from GHASH coordinates to tower coordinates. About 4 affine ops per cell over 25.2 M cells, about 100 M instructions, fused into pass 1 in cache: **+2 to 4 ms** [E] |
| Added: layout | byte-plane transposes at pass-1 entry, absorbed in the same pass |
| Added: tables | new twiddle tables; a verifier-side ψ^-1 on opened rows (320 × 32 cells: negligible) |
| Hashing | leaves are hashed in tower coordinates; the verifier converts |
| Unchanged | the rest of the protocol keeps GHASH arithmetic. ψ is a field isomorphism, so the codeword is ψ(Enc(z)) coordinate-wise. |

**Bytes per pass.** Unchanged: pass 1 NT write 604 MB; pass 2 read 604 MB and write 604 MB. **Proof bytes:
unchanged (0 B), no pressure on the cap.**

**Time [E].** Assumptions:
- 0.8 to 1.2 cycles/butterfly achieved;
- 512-bit gf2p8affineqb at 1 per cycle or better, and XOR on the second 512-bit port. Both are unverified
  for Sapphire Rapids here.

| Stage | Today | With S3 |
|---|---|---|
| Commitment pass 1 (compute) | about 13 ms | 5 to 8 ms |
| Commitment pass 2 | 29 ms | max(10.1 memory, 9 to 14 NTT + 7 hashing) = 16 to 21 ms |
| Opening: level-1 encode plus kernel updates | 11.9 ms [M] | 6 to 8 ms |

Net saving after the +2 to 4 ms for ψ: **15 to 30 ms, central about 22 ms.**

**Security.** This is a Reed-Solomon code on a different F2-subspace of the same size.
- Distance, the unique-decoding query counts and the proximity statements depend only on n, k and the field,
  not on which subspace is used.
- The level-to-level folds use subspace polynomials in the same way.
- Obligations:
  - restate the profile and statement digest with the new domain;
  - check that the Lean or unique-decoding capstone is generic in the evaluation subspace (not checked here);
  - keep the skip domain S/Λ (φ_8 points) separate; it is a front-end choice.
- Privacy: masks and pads are unchanged.

**Overlap with other tracks.** Pass 1 shares the fused generator pass with the AB/AG projection. The saving
is in NTT compute, so it adds to AG's saving. It overlaps with the opening track (3b) only in the level-1
encode, about 3 ms.

### S4. Single witness stream (no stored a and b), optionally merged passes: MARGINAL, worth 0 to 8 ms

**Mechanism (prompt options (d) and (e)).**
- Store only z.
- Recompute the bits of a = A·z and b = B·z in the core, block by block, wherever round two and rounds 3 to 5
  need them, by replaying the word dataflow from z's carry words.
- Optionally fuse the z-fold with the level-0 fold. That needs the level-0 fold challenge to be drawn no later
  than the lincheck point: a protocol reorder that needs review.

**Removed [C].**
- The NT write of a and b: 805 MB, 5.1 ms at the floor.
- Half of the round-two and rounds-3-to-5 rereads: 2 × 4.2 ms.
- With the fold fusion, one z read: 4.2 ms.

**Added [E].**
- A recompute of a and b per pass, including the transposes into the slot layout: about 5 to 10 ms per pass.
  This is scaled from trace generation (about 10 ms), which does the same transposes.

**Net, proof bytes, security.**
- Net: **−8 to +7 ms.** This is a gain only if rounds 2 to 5 become one pass, a design that belongs to the
  LATER_ROUNDS track and is not counted here.
- Proof bytes: 0.
- The z-only part is prover-internal: fixed-proof identity is possible and there is no security change. The
  fold fusion is a transcript-order change and needs a soundness review.

### S5. A different code family: RAA (Blaze) or other XOR-only encoders: REJECTED by proof bytes

**Mechanism.** Encoding by XOR (accumulate passes and permutations) instead of a 20-layer NTT.

**Distance.** A binary-structured code at rate 1/2 sits near the Gilbert-Varshamov bound, δ ≈ 0.11. At rate
1/4 a generous δ is 0.19.

**Unique-decoding queries for 100 bits**, t = 100 / −log2(1 − δ/2) [C]:

| δ | Queries | Bytes of opened rows alone (32 lanes, 528 B) |
|---|---|---|
| 0.11 | 1,225 | 647 KB |
| 0.19 | 694 | 367 KB |

Merkle paths then add 150 to 400 KB.

The codeword is 2 to 4x the message (1.2 to 1.6 GB). The permutation passes scatter randomly over memory far
larger than the cache, so they are bound by DRAM latency, not bandwidth.

**Verdict.** Over the cap before any other part of the proof. List-decoding analyses for such codes would be a
new security argument.

**Addendum (2026-12-01).** Re-assessed after reading the Blaze text and the 2026 abstracts: see `IDEA_LOG.md`, entry
S5'. The table above uses half the distance; Blaze's own proximity lemma holds only below a third (1,060 queries, not
694). "DRAM latency" above is too strong for 512-byte rows with known indices (software prefetch); the passes are still
full trips through memory. Large-field variants (ePrint 2026/524, 2026/1903) can meet the cap, so for them the
rejection rests on rate (codeword bytes hashed) and on the global permutation passes, not on proof bytes.

### S6. A smaller committed field (GF(2^8) or GF(2^16) cells, Reed-Solomon over the small field): REJECTED by count

- A Reed-Solomon code over GF(2^16) has length at most 2^16.
- Committing 37.7 M codeword cells then needs at least 576 lanes. Each leaf is 9.2 KB, and 320 queries cost
  2.95 MB [C].
- The useful part of this idea, cheap small-field arithmetic in the encoder, is kept by S3 without the
  length limit, because there the symbols stay F128 and only the twiddles are in subfields.

### Also considered (option (d): fold the three sub-instances or batch more compressions per row)

- The dummy quarter is already skipped in the commitment and in the large zero-check passes [M].
- Padding deletion is bounded by 7.94% of slots [C].
- Lane changes were swept and show no gain under the unique-decoding model [M/C, B1].
- Maximum structural gain is about 3 ms. Not a separate track.

---

## 3. Ranking, recommendation, cheapest rejecting experiment

| Rank | Design | Change against today (184.5 ms) | Proof bytes | New security work | Status |
|---|---|---|---|---|---|
| 1 | S3 subfield-twiddle (Cantor) encoding | −15 to −30 ms [E] | 0 | domain restatement; capstone generic in the subspace (to check) | **prototype the stage screen** |
| 2 | S4 single witness stream (plus fused folds) | −8 to +7 ms [E] | 0 | none for z-only; a review for the fold reorder | only after LATER_ROUNDS fuses rounds 2 to 5 |
| — | S1 carry compression | — | — | — | rejected (degree doubles at each addition level) |
| — | S2 GKR, full or hybrid | — | ≥ 629 KB [C] | — | rejected (cap; 2.6·10^10 gates) |
| — | S5 RAA / XOR codes | — | ≥ 367 to 647 KB of rows [C] | — | rejected (cap) |
| — | S6 small-field cells | — | 2.95 MB [C] | — | rejected (cap) |

### Best-achievable estimate from today's 184.5 ms [E], without double-counting

| Step | Change |
|---|---|
| AG skip replacing round one | −10 (stated stage estimate) |
| S3 | −22 (−15 to −30) |
| Remaining identified engineering (CURRENT_STATE estimate, minus its partial-AB part, which AG overlaps) | about −5 |
| S4 | 0 to −8 |
| An opening at Flock's level (track 3b; S3 already took about 6 ms of the 15 ms gap) | ≤ −9 |
| **Result** | **about 131 ms (range 120 to 145)** |

That is around parity with Flock's 143 ms and **about 35 ms above 95.4 ms**. No identified structural design
closes that gap. Section 1d shows that full-carry commitment reaches 95 ms only in an idealized composite
with every stage at its floor. A real route to 95 ms needs at least one of:
- a committed witness at least 2x smaller, which under S1 and S2 requires a non-GKR mechanism not identified
  here;
- or a commitment and opening at about half of S3's estimate, together with every memory pass near its floor.

### Cheapest experiment that can reject S3

It needs server time, which is not authorized in this task. It runs in three steps, cheapest first.

1. **Port check, about 1 hour.** A single-core microbenchmark of 512-bit gf2p8affineqb plus vpxorq
   throughput on the c7i host.
   - Reject if the sustained rate is below about 1.2 affine+XOR pairs per cycle. In that case the weighted
     1.33 instructions/butterfly costs at least about 1.1 cycles, too close to the clmul path.
2. **Stage screen, 1 to 2 days.**
   - A stand-alone 16-thread LCH NTT on today's shape: 2^20 rows × 32 lanes plus the 2^17-row sixteenth, the
     same 8 + 12 layer two-pass schedule, leaf hashing on and off.
   - Byte-plane GFNI butterflies with Cantor-basis twiddles, including the ψ conversion at pass-1 entry.
   - Oracle: scalar evaluation of the same coefficient vectors at the Cantor-domain points, compared after
     ψ^-1 on random rows.
   - Control: the production `zc::p1`/`p2` kernels on the same shape, same session.
   - **Reject if the projected saving on commitment pass 1 + pass 2 (with ψ) is under 10 ms.** That
     corresponds to less than about 1.4x per butterfly.
3. **Paper check, before any integration.**
   - Confirm that the profile's sizing model and the Lean or unique-decoding capstone are parametric in the
     evaluation subspace.
   - Confirm that the verifier's domain-point computation is unchanged in cost.

Adopt into an integrated build only if step 2 passes. Then require fixed-proof tests on the new domain,
tamper and false-witness checks, and A/B/B/A timing against the same-session baseline.

### What this document does not establish

- No kernel was run. The 0.8 to 1.2 cycles/butterfly figure and the GFNI port assumptions are unverified on
  Sapphire Rapids.
- The opening floor (8 to 12 ms) and BLAKE3's cycles/byte are estimates.
- The section 1d composites are budgets, not forecasts.
- The S1 argument shows degree growth along the dependency chain. It is not a lower-bound theorem for every
  arithmetization.
- S2's count assumes a uniform data-parallel layer of about 26 variables. A wiring-specialized GKR with fewer
  variables per layer would need its own count.
