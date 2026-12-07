# T7: affine-combiner opening ledger (Round 5, worker D, 2026-11-30)

Labels:
- **[P]**: published statement (theorem number given).
- **[Z]**: Zook ePrint 2026/391, rev. 2026-11-16, as used in LIST_DECODING.md and LD_IMPL.md.
- **[Mod]**: sizing-model arithmetic (`model.py`, `ld_model.py`, `src/affine/affine_ledger.py`). This is not a proof.
- **[E]**: time estimate scaled from measured stage medians (`logs/hash_geom/abba_summary.txt`, `logs/ld`, `logs/final2`).
- **[M]**: measured.
- **[ours]**: our own protocol step or argument, unreviewed.

Scripts and outputs:
- `src/affine/affine_ledger.py` → `affine_ledger_output.{txt,json}`;
- `src/affine/grind_trade.py` → `grind_trade_output.txt`.

Run each with `python3 -I -B`.

## 0. Outcome first: bounded negative result, nothing implemented

1. **The theorem gives what it promises.** At every zx6-comb level, the per-round MCA error falls from n/q-type terms to
   about 2^-120 to 2^-123 [Mod, §2]:
   - L0: 2^-102.9 for the 5 rounds summed today, against about 2^-120.1 per round;
   - L1-L3: 2^-107 / -110 / -113 today, against 2^-122.3 / -123.3 / -123.4 per round.

   The paper's own example (n = 2^20, ρ = 1/4, η = 0.05: 2^-121.7, ℓ0 = 5) reproduces exactly.
2. **On today's all-UD profile it buys nothing in bytes or queries.** It only moves the ledger from 100.789 to
   101.18 bits (A3).
   - zx6-comb has **no fold grinding and no OOD work to remove**. Both belong to the list-decoding profile.
   - The ~10 KB of byte headroom (modeled maximum 489,884 B) can already buy query-grinding relief **without any new
     theorem** (§4).
3. **It does not map onto Zook's folds as published.** Our folds are sumcheck-coupled lane folds against a
   *lane-dependent* kernel. The paper handles only common-weight linear claims (Thm 5.1). Making it fit needs a new
   round protocol (§3, [ours]). At L0 that protocol also breaks the statistics-form fold (7 ms) that avoids
   materializing the kernel.
4. **Using it to free bytes (list-decoded later levels without fold grinding) cannot pay off.**
   - The best fitting profile, assuming the affine folds cost **nothing** extra, gains **≤ 0.79 ms** [E]: L0 35/64 and our
     unreviewed no-OOD argument. With OOD the best is −0.63 ms (L0 34/64).
   - With a realistic affine fold overhead (×1.5 to ×2.5 on the L1-L3 fold stages) every such profile is **+0.5 to
     +3.1 ms slower** [E].
   - The same headroom spent on grinding relief gives about **−0.8 ms with no protocol change**.
   - L0 33/64 and 32/64 do not fit in any variant.
5. **Carry-save geometry** (B0 = 2^19 rows, 21 carried rows, 642 front cells; logs/carry_save/gateB_budget.log; no
   CARRY_SAVE.md yet):
   - the all-UD scalar profile already fits at L0 rate 2/3 (n0 = 786,432): 494,076 B, 100.93 bits [Mod];
   - no smaller L0 domain (720,896 or 655,360) fits with affine folds and/or list decoding;
   - so affine folds do not enable that design either.
6. **Grinding and OOD.**
   - Fold grinding (which only exists in list-decoded profiles) becomes unnecessary under the affine bound.
   - Query grinding stays: the query error is (1−δ)^t, made slightly worse by the agreement loss.
   - OOD stays: the theorem is a proximity gap; [Z] Thm 9.12 still needs t_ood ≥ 1. Dropping OOD needs a separate list
     union argument that costs log2(L′) bits per later query round ([ours], §3.6).

## 1. The theorem (arXiv 2611.15128v2, Chiesa-Weissenberg-Yogev-Zheng, 14 Nov 2026), read in full

Downloaded on 2026-11-30 from https://arxiv.org/html/2611.15128v2 (HTTP 200, CC BY).

- **Thm 1.1 [P].** Affine combiner w = f + (α + βz)g, with deg F ≤ d and deg G ≤ d − 1. Hypotheses:
  - ρ = d/n, with ρn an integer;
  - 0 < η < 1 − √ρ;
  - A = ⌈(√ρ + η)n⌉;
  - **nη² ≥ 4/ρ**;
  - q ≥ n; any domain, any field (binary included).

  Then the MCA error with agreement loss s = 1 is ≤ 4/(ηq) + 2^14 n²/(ρ³η^10 q²).
- **Thm 5.1 [P], equal-degree form.** w = g + (α + βz)(f + θg), both inputs of degree ≤ d − 1, output of degree ≤ d.
  The error is ε_aff + ℓ0/q, with ℓ0 the Johnson list at A − 1.
  - For **common-weight** claims ⟨m_f, v⟩ = γ0, ⟨m_g, v⟩ = γ1: after θ the prover sends
    c = ⟨coef(X(F + θG)), v⟩, and the new claim is γ1 + α(γ0 + θγ1) + βc (5.3). The error is ε_aff + 2ℓ0/q (5.5).
  - The paper notes one extra interaction round per fold, which can be removed at one extra field element per
    functional.
- **Thm 5.2 [P], interleaving.** k rows are folded in r = log k rounds with shared challenges. The error is
  r·max ε with **no factor in the number of rows** (packing argument over F_{q^t}). Agreement loss is r coordinates per
  r rounds, and the degree grows by one per round.
- **§6 [P].** Scalar combiners have worst-case error Ω(n/q). Without the one-coordinate loss, affine combiners also
  have Ω(n/q).
- **Remark 5.3 [P].** For Flock/Ligerito parameters, 3-5 grinding bits reach 2^-128 per fold. Full-system composition
  (folds, queries, commitments, Fiat-Shamir) is left to the user.

Polygero (ePrint 2026/2481) was not needed for this mapping and was not consulted.

## 2. Mapping to the zx6-comb opening, item by item

Shape: 32 lanes, 9/16; domains 2^21·9/16, 2^17, 2^14, 2^11; K = 786,758 / 49,329 / 3,198 / 367; all UD; 19-bit grinding
before each of the 4 query rounds; 28-byte nodes.

| Item | Today | Affine version | Status |
|---|---|---|---|
| Fold round error | UD (Σ_j (2^μ/2^j)·n + 2)/q (Lemma 3.20 K-factor, model.py). Totals: L0 2^-102.88, L1 2^-107.09, L2 2^-110.09, L3 2^-113.09 | per round ε_aff + ℓ0/q + 3ℓ0/q (our claim round, §3) + 2L/q ([Z] mask term, kept). Totals: L0 2^-117.63, L1 2^-119.92, L2 2^-120.83, L3 2^-120.90 | [P] + [ours] |
| Hypothesis nη² ≥ 4/ρ | — | Satisfied at the UD threshold: η = 0.0168 (L0), 0.0747 (L1), 0.156 (L2), 0.165 (L3). **Fails for list-decoded later levels with small η.** L2 at 2^14 needs η ≥ 0.035, L3 at 2^11 needs η ≥ 0.11, so list decoding at the small levels needs large slack. | [P] binding constraint |
| Degree growth | none | +1 per round, so the folded message has K + μ coefficients, absorbed by the next level's carried rows (C_s recomputed: L1 21, L2 12 unchanged, L3 8→9) | [ours], counted in the model |
| Interleaving loss | none | μ coordinates per level: queries test threshold A + μ, i.e. survival ((n − e + μ)/n)^t. Effect ≤ 1 query per level. | [P Thm 5.2] |
| Linear claims involving X | sumcheck (c0, c2) | 8 inner products per round (§3): +5 cells (80 B) per affine round | [ours] |
| Masks / pads | 2 W2 coins per round; pads κ_s ≥ t_s | 7 masked values per round, so +5 coins per round in W2 (K2 265 → 331 for the 12 later rounds, 358 with L0 too; W2 t 102 → 108/110). The pad rows shift by one coefficient per round under X: the PAD rank argument must be redone. | [ours], open ZK obligation |
| Basis work | none | Multiplication by X in the novel (LCH) basis is a carry-chain map S. The prover applies it to the dense later-level message (≤ 789 K cells at L1). The verifier evaluates it only at query points ((α + βz) per round). | [E] cost §4 |
| Sampling / FS | 1 challenge per round | θ, α, β, ω per round (4 draws), one round-trip | [ours]; RBR composition with [Z] Thm 10.2 not proved |
| Bytes | max 489,884 B | A2 (L1-L3 affine): 492,692 B; A3 (all affine): 493,788 B | [Mod] |
| Bits | 100.789 | A2 100.794 (L0 fold terms still dominate); A3 101.182 | [Mod] |

## 3. Protocol gap and our repair [ours]

**3.1 The gap.** A Zook fold round reduces the claim ⟨m_0, k_0⟩ + ⟨m_1, k_1⟩ = γ by sumcheck. The two lane halves carry
different kernels k_0 ≠ k_1: the batched kernel is a sum of up to t_s + 1 tensors, plus the carried front-end kernel.

Under the affine fold, the folded message is m′ = m_0 + (α + βS)(m_1 + θm_0), where S is multiplication by X on each
lane's coefficient vector. No single weight vector k′ makes ⟨m′, k′⟩ derivable from γ. Thm 5.1 covers only k_0 = k_1.

**3.2 Repair.**
- The prover sends a_ij = ⟨m_i, k_j⟩ and b_ij = ⟨S m_i, k_j⟩ for i, j ∈ {0, 1}. That is 8 values; the verifier checks
  a_00 + a_11 = γ, so 7 are free.
- The verifier samples θ, α, β and ω.
- The new kernel is k′ = k_0 + ωk_1, an ordinary scalar fold. The kernel side and the factored verifier engine are
  therefore unchanged except that ω replaces θ.
- The new claim ⟨m′, k′⟩ is a fixed polynomial of degree ≤ 3 in (θ, α, β, ω) in the 8 values.
- For each list pair of the MCA list (ℓ0 pairs), a wrong value survives with probability ≤ 3/q. We add 3ℓ0/q per round.
- This does not use S^T on the kernel, so the front-end kernel's structure is preserved.

**3.3 L0 is excluded.**
- The L0 stage never materializes the kernel. It evaluates round messages as quadratic forms in the lane weights from
  Gram statistics, then streams the witness once (`qopen_fold::stage0`, 0.8 + 6.9 ms [M]).
- The b_ij at L0 need ⟨S m_c, k_{c′}⟩ for all lane pairs. That is a second statistics pass over the 384 MiB witness, with
  rows mixed across blocks by the carry chain of S: at least several ms [E].
- That cost buys only the L0 fold term (2^-102.9 → 2^-117.6), i.e. ≤ 0.4 ledger bits.
- **Rejected for L0.**

**3.4 Later levels.** The dense fold stages (1.89 / 0.50 / 0.10 ms [M]) roughly double: they need 8 inner products plus the
S-shift instead of 3 products. The model uses ×1.5 / ×2.0 / ×2.5, i.e. +1.24 / +2.49 / +3.73 ms [E].

**3.5 Unproved.**
- The RBR composition replacing [Z] Thm 10.2's fold terms;
- ZK of the 7 masked values and of the shifted pads;
- the interaction of the agreement loss with code switching.

**3.6 OOD without sampling [ours, unreviewed].**
- At a switch into a list-decoded level, every codeword u′ in the new oracle's list is fixed before the queries.
- If the old state is doomed, any u′ with a true claim lies outside the old folded word's list. All t queries then
  land in their agreement with probability ≤ (1−δ)^t.
- A union over L′ gives an L′ factor on the query term instead of an OOD round.
- This variant is computed as "tood0". It costs 2.6-3.3 bits on the L0 query round when L1 is list-decoded (queries
  320 → 350).

## 4. What freed bits and bytes buy (concrete time)

Measured anchors:
- 0.39 ms per 19-bit query-grinding round [M] (0.36-0.43);
- L1 kernel update 3.23 ms per 320 L0 queries [M];
- L0 commitment (transform + leaves) 32.3 ms [M].

### 4.1 Grinding relief (`grind_trade_output.txt`, [Mod] + [E])

| Ledger | Best per-round PoW (Q0..Q3) | Queries | Max bytes | Bits | Est. Δ |
|---|---|---|---|---|---|
| today's terms | 17/18/18/18 | 324/158/115/112, W2 104 | 495,232 | 100.562 | **−0.82 ms** |
| Jo26 factor-2 UD fold terms ([Z] Lemma 3.20 remark; ledger tightening only) | 17/17/18/18 | same | 495,232 | 100.532 | −0.92 ms |
| affine, all levels | 17/17/18/18 | 324/158/115/113, W2 111 | 499,376 | 100.584 | +1.57 ms (overhead) |

The byte headroom of today's profile can be spent on lower query grinding. That trade does not need the affine theorem,
and it is the best use of the headroom found here.

It is a parameter change: `pow_bits`, κ_s/t_s and the W2 shape on both sides, with tests. It is a **separate,
non-affine candidate** for the coordinator. Grinding time is geometrically distributed, so a 0.8 ms gain needs several
A/B/B/A sessions to resolve.

### 4.2 Freeing bytes by list-decoded later levels without fold grinding

Search space: L0 32-36/64; L1 2^16-2^17; L2 2^13-2^14; L3 2^10-2^11; per-level η ∈ {UD, 0.02-0.15}; t_ood ∈ {0, 1, 2}.
There are 414 fitting profiles, including the C-family UD controls.

| Profile | Queries | Lists | Bits | Max B | L0 cells | Δ, zero affine overhead | Δ central (×2.0) | Δ range |
|---|---|---|---|---|---|---|---|---|
| L0 35/64, η (0.02, 0.05, UD), no OOD [ours] | 350/131/84/114 | 1/10/6/1 | 100.731 | 492,372 | 36.70 M (−2.8%) | **−0.79 ms** | +1.70 | +0.46 to +2.94 |
| L0 34/64, η (0.02, 0.05, 0.125), t_ood 1 | 367/128/82/95 | 1/10/6/3 | 100.55 | 495,644 | 35.65 M (−5.6%) | −0.63 ms | +1.85 | +0.60 to +3.09 |
| L0 35/64, all UD, scalar (control, HASH_GEOM rank 2) | 341/112/114/111 | 1 | 100.778 | 487,296 | 36.70 M | — | +2.45 (needs L1 2^18) | — |

Δ components for the first row [E]:
- L0 commitment −0.90;
- L1 kernel update and O_0 answers +0.32 (350 queries);
- L2 and L3 kernel updates −0.21;
- affine fold overhead +1.24 / +2.48 / +3.72;
- OOD +0.88 when present (measured in LD_IMPL).

The old list-decoding encoding gain (L1 halving) is already in zx6-comb and is not counted again.

Conclusion: even if the affine folds were free, these profiles gain no more than the grinding trade of §4.1, and both
spend the same headroom. Neither L0 33/64 nor 32/64 fits.

### 4.3 Carry-save candidate geometry (conditional; T1 Gate B numbers)

| Variant | n0 | Queries | Max B | Bits |
|---|---|---|---|---|
| scalar UD | 786,432 (rate 2/3) | 320/125/128/168 | 494,076 | 100.93 |
| affine L1-L3 UD | 786,432 | 320/125/128/111 | 480,592 | 100.92 |
| affine + list decoding (η 0.035/0.075) | 786,432 | 320/198/71/111 | 489,876 | 100.95 |
| affine + list decoding, no OOD | 786,432 | 328/96/113/114 | 467,140 | 101.25 |

- No variant fits at n0 = 720,896 or 655,360. All variants fit at n0 = 1,048,576, which is more cells.
- Affine folds therefore change bytes, not the L0 domain, of this design.
- The front numerator was raised by Gate B's added 2^-115.95.
- Recheck once CARRY_SAVE.md is final.

## 5. Grinding / OOD removal: exact answer

| Work | zx6-comb today | Under the affine bound |
|---|---|---|
| Fold grinding | none (UD) | none needed, including for list-decoded later levels: per-level fold totals 2^-118 to 2^-121 with lists up to 10, against 2^-85 with [BCHKS] Thm 4.6 |
| OOD samples | none (UD) | required for any list-decoded level ([Z] Thm 9.12). Removable only via §3.6 [ours] at +log2 L′ bits on the preceding query round. |
| Query grinding (4 × 19 bits) | 1.56 ms [M] | unchanged by the theorem. It can be lowered by spending byte headroom (§4.1), with or without the theorem. |

## 6. Open obligations if anyone revisits

- RBR composition of the affine-folded, sumcheck-coupled stage (§3.2) into [Z] Thm 10.2.
- ZK of the 7 masked per-round values and of X-shifted pads.
- The PAD rank check under degree growth.
- The §3.6 no-OOD argument.
- [Z] Lemma 3.20's factor 2 (Jo26) in place of the model's K-factor (A1: +0.26 bits).
- All existing open items of SEC_MERKLE28.md §7.

None of this was implemented, so no server validation or timing was run for T7. The T8 microbenchmark was the only
server job.
