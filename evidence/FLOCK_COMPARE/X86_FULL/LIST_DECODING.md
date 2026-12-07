# List-decoding (Johnson-regime) query bounds for Zook's opening (2026-11-30)

**Status: modeled bound from published theorems plus our own composition steps. Not a machine-checked proof,
not a protocol change, and no prover, verifier or serializer was run.** Reproduce with
`python3 -I -B ld_model.py`. Its output is saved in `ld_model_output.txt` and `ld_model_output.json`.

Keep three objects apart:
- **Zook paper (ePrint 2026/391):** list-decoding RBR knowledge soundness and HVZK for its own construction (Sections 9 to 11). This is what we quote.
- **Our packed implementation** (x86 Zook, 32 lanes, packed front end, W2/G2 oracles, merged blinders, 19-bit grinding): no paper covers it. Its sizing ledger is `model.py`, and every term specific to it is marked [ours] below.
- **The Lean capstone:** a unique-decoding (UD) instantiation of the ideal IOP. Nothing here changes or extends it.

## 1. Results first

Every comparison holds the shape, grinding and serializer model fixed and changes only the decoding regime of some levels.

1. **Level 0 (L0) at today's rate 2/3 gains nothing from list decoding.** The per-query factor is sqrt(rho)+eta ≥ 0.816 at every allowed eta, against the UD factor of about 0.833. The admissible eta values are also constrained, because the [BCHKS] Thm 4.6 error is about 2^-80 per fold round over GF(2^128) with n0 = 1.18 M. L0 list decoding pays off only at rate ≤ about 1/2, and then only modestly: at 32 lanes and 13/16, 186 queries drop to 179 (printed m) or 167 (half m).
2. **The later levels gain a lot.** They run at rate about 0.19, where the factor is sqrt(rho)+eta ≈ 0.47-0.48 instead of 0.59. Today's 112/114/111 queries become about **77/78/70** (printed m, eta = 0.035) or 73/74/66 (half m). This needs:
   - OOD samples at each code switch, and pads to hide them;
   - fold grinding of up to 19 bits on the later levels.
3. **Today's shape (32 lanes, 9/16, domains 2^21·9/16, 2^18, 2^14, 2^11), with L0 kept UD and the later levels list-decoded:**
   - modeled maximum 442,568 B and expected 425,281 B, against 496,192 / 475,412 B today (−54 KB);
   - 100.54 modeled bits;
   - queries 320/77/78/70 and W2 102;
   - 2 OOD answers per switch;
   - fold grinding 19/17/14 bits on levels 1-3.

   The estimated proof-of-work (PoW) cost is 4.4 ms, against 1.9 ms today. That is an estimate scaled from the measured 0.48 ms per 19-bit round.
4. **The freed bytes are enough to halve the level-1 and level-2 domains (2^17, 2^13) under 19-bit query grinding.** The modeled maximum is 497,016 B (printed m) or 486,648 B (half m), with 100.53/100.58 bits. Later-level encoded cells fall from 4.49 M to 2.26 M, close to Flock's largest later oracle (2.10 M, T2). Under UD the same move needed 22-bit grinding (B1: 499,584 B). The margin under the cap is only about 3 KB with the printed constant.
5. **Level-0 encoded data does not drop at 32 lanes.** 8/16 (rate 3/4) stays over the cap: 534,680 B (printed) or 530,216 B (half), with L0 still UD at 437 queries.
   - With 16 lanes, 8/16 fits: 456,680 B (printed) or 451,720 B (half). L0 cells fall to 33.55 M from 37.75 M, but later cells double to 8.95 M, so the total (42.50 M) is not lower than today's 42.24 M.
   - With 64 lanes, list decoding makes 11/16 fit (454,576 B), against 505,632 B under UD.
6. **Flock's own numbers are reproduced.** The [BCHKS] Thm 4.6 constant with Flock's m rule and row-union factor gives 81.04 bits at Flock's L0 (n = 2^20, rate 1/2, eta = 0.02; Flock's TOML says 81.0). 100/−log2(sqrt(1/2)+0.02) gives 218 queries, as in Flock.

## 2. Sources (obtained 2026-11-30)

| Key | Document | How obtained | Version / hash |
|---|---|---|---|
| [Z] | Chiesa, Fenzi, Weissenberg, *Zero-Knowledge IOPPs for Constrained Interleaved Codes*, ePrint 2026/391 | `eprint.iacr.org/2026/391.pdf` returns HTTP 403 to automated clients. The abstract page (https://eprint.iacr.org/2026/391) lists "Received 2026-02-25, Revised 2026-11-16". We used the copy already on the user's machine, `~/Desktop/2026-391.pdf`. No access control was bypassed. | PDF CreationDate 2026-11-16 22:09:50 CET, 102 pp., sha256 `472f52b29d65d898c6b0dc9854ff4a25928467a14133eb77be5ca60357c2a0b1`. Matches the abstract page's revision date. |
| [BCHKS] | Ben-Sasson, Carmon, Haböck, Kopparty, Saraf, *On Proximity Gaps for Reed–Solomon Codes*, ePrint 2025/2055 = ECCC TR25-169 | https://eccc.weizmann.ac.il/report/2025/169/download (public, HTTP 200). The ePrint PDF returns 403. | PDF dated 2025-11-07, 49 pp., sha256 `f1be50e43e26809f868c7d042104063a4f7353a7923f68b98ba8a6912e500206` |
| [Jo26] | S. Jo, *Interleaving Stability for Mutual Correlated Agreement and Curve Decodability*, ePrint 2026/891 | abstract page https://eprint.iacr.org/2026/891 (PDF not fetched) | revised 2026-08-19 |
| [FL] | Bünz, Rothblum, Wang, *Flock*, arXiv 2607.27491v1 (= ePrint 2026/1329) | https://arxiv.org/html/2607.27491v1, App. C.1 and C.3, Sec. 5 | v1, 2026-07-29 |
| [FLc] | Flock code: `flock-challenge-multi/crates/flock-core/src/pcs/ligerito.rs` (lines 727-900) and `configs/ligerito/m32_fast.toml` | local checkout | `analysis_version = "johnson_ood_row_union_over_bchks25_thm_4_6"` |
| prior | our deleted LD_STUDY (git `46ef064:evidence/LD_STUDY/`) and `DESIGN_Q/q_shape2.py` / `q_shape2_ld.out` | repo history | see §7 |

The WHIR, STIR and Ligerito security sections were not fetched separately. Zook's Thm 10.2 generalizes WHIR's analysis, and Flock App. C is the Ligerito-style analysis we compare against.

## 3. Theorem statements used (paraphrased precisely)

**[BCHKS] Thm 4.6 (list correlated agreement up to Johnson).** Setting:
- RS code over F_q of dimension k+1 on any domain D with |D| = n;
- rho := k/n (the paper calls it "slightly reduced rate");
- any gamma ∈ (0, 1 − sqrt(rho)) and words u_0..u_M.

Let E be the set of z for which some A ⊆ D with |A| ≥ (1−gamma)n has (u_0 + z u_1 + ... + z^M u_M)|_A ∈ C|_A but [u_0..u_M]|_A ∉ C^{M+1}|_A. Then

  |E| ≤ M · [ (2(m+½)^5 + 3(m+½)·gamma·rho) / (3 rho^{3/2}) · n + (m+½)/sqrt(rho) ],
  with m = max(⌈sqrt(rho)/(1 − sqrt(rho) − gamma)⌉, 3), as printed.

Notes on the statement:
- It has no hypothesis on the characteristic or the domain. The negative results of its Sec. 5 apply beyond the Johnson radius, in characteristic 2.
- Thm 1.5 (correlated agreement, M = 1) has the same bound but m = max(⌈sqrt(rho)/(2 eta)⌉, 3), eta = 1 − sqrt(rho) − gamma. Sec. 3.2 derives that m from the condition m ≥ sqrt(rho)/(2 eta). Flock's code uses this smaller m for Thm 4.6. Ours uses the printed m as primary and the Thm 1.5 m ("half") as sensitivity.
- Our 2026-11-21 study recorded that Thm 4.6 has only a proof sketch, credited to Haböck's note [Hab25], and restricted to the separable case.

With M = 1 and a uniform z, the MCA error is eps_mca(C, gamma) = |E|/|F|.

**Johnson list bound (alphabet-independent).** Suppose distinct codewords agree on ≤ D = K−1 coordinates. Then at most ⌊n(A−D)/(A²−nD)⌋ codewords agree with any word on ≥ A = n−e coordinates, if A² > nD.
- The bound uses only agreement counts, so it also bounds the interleaved code's list (alphabet F^m).
- It is formalized in ArkLib as `Code.finset_card_le_pairwiseJohnson`, per our Nov 21 study.
- [FL] Eq. 10 uses the looser L ≤ 1/(2 eta sqrt(rho)).
- [Z] Lemma 3.18 (GGR) is an alternative for interleaved lists. We do not need it below the Johnson radius.

**[Z] Def. 3.19, Lemma 3.20, and the remark after it.** MCA is defined for the generator gamma ↦ (1, gamma), the same event as above.
- eps_mca(C^{≡K}) ≤ K·eps_mca(C) (Lemma 3.20).
- For F-additive codes, eps_mca(C^{≡K}) ≤ 2·eps_mca(C), independent of K, citing [Jo26].
- [Jo26]'s abstract gives the factor 1 + 1/q + ... + 1/q^{s−1} < q/(q−1), and equality when the seed set has size ≤ q.
- We use the factor 2.

**[Z] Lemma 3.10.** eps_pil(C, 1, d) ≤ (d−1)/|C|: degree-1 and degree-2 masks give 1/|F| and 2/|F|.

**[Z] Lemma 9.1 (OOD samples).** For a zero-evader with error eps_zero, the probability that two list codewords encoding distinct messages agree on the OOD answers is ≤ Λ(C,δ)²/2 · eps_zero.

**[Z] Lemma 9.4 / 9.5 (private zero-evaders).** Appending r ≥ t·d_M uniform columns makes a zero-evader (r, 0)-private, with error max{eps_zero, eps_mat}, where eps_mat ≤ 1/(|F|^t − 1) for M = R = F.

**[Z] Thm 9.8 / Lemma 9.11 (code switch).** The RBR errors are:
- OOD round: Λ(C′,δ′)²/2 · eps_ood;
- final round: (1−δ)^t + Λ(C′,δ′)·eps_zero.

The prover sends t_ood OOD answers. The next message is (f, r, r_ood) with r_ood fresh.

**[Z] Thm 9.12 / Thm 10.2.** Valid for any δ_i ∈ (0, δ(C_i)). The stage-i error vector is:
- Λ(C_i^{≡2^{k_i}}, δ_i)·eps_pil(C,1,2);
- for each j ∈ [k_i]: eps_mca(C_i^{≡2^{k_i−j}}, δ_i) + Λ(C_i^{≡2^{k_i−j+1}}, δ_i)·eps_pil(C,1,d_s);
- Λ(C_in,i+1, δ_{i+1})²/2 · eps_ood,i;
- (1−δ_i)^{t_i} + Λ(C_in,i+1, δ_{i+1})·eps_zero,i.

Base case: eps_mca(C_n,δ_n) + Λ(C_n^{≡2},δ_n)·eps_pil(C,1,2), and (1−δ_n)^{t_n}.

Hypotheses:
- t_ood,i ≥ 1 at every switch;
- 2^{k_{i+1}} a_{i+1} = a_i + p_i + r_i + r_ood,i.

HVZK holds if zeood,i is (r_ood,i, ζ)-private and each Enc_{C_i} is t_i-query ZK. The HVZK clause does not depend on δ. Section 11 is the implemented form, with the last stage per Thm 8.1. Its RS instance uses:
- t_ood,i = 1, with answer ev(f̄,z) + z^ℓ·ev(...) + ⟨β, r_ood⟩;
- r_ood,i ≥ 1;
- seeds r_i = t_i (plus 1 for unsalted Merkle leaves).

The revision covers characteristic 2: the mask of Sec. 2.5 and Sec. 6 is stated to work "over every finite field, including fields of characteristic two".

**[Z] Thm 12.2 (R1CS reduction).** Every RBR error carries a factor Λ(C, δ) of the input code. There is no OOD sample on the input oracle. Flock's Remark 11 makes the same choice.

**[Z] parameters.** The paper's own implementation uses F_{2^256}, BLAKE3, 24-bit PoW before every query round, and "the Johnson bound MCA result [BCHKS25]" (Sec. 1.3). It requires "F large enough" relative to list sizes and MCA, and gives no explicit field-size condition. Over GF(2^128) at n ≈ 2^21 that condition binds, as §4 shows.

## 4. Derived formulas (implemented in `ld_model.py`)

Notation:
- level i has domain n, dimension K (message plus pads, as in `model.py`) and 2^mu lanes;
- rho = (K−1)/n;
- e = ⌊n(1 − sqrt(rho) − eta)⌋, decreased until A² > nD;
- δ = e/n;
- a level is list-decoded only if e exceeds the UD radius ⌊(n−K)/2⌋.

| Quantity | Formula | Source |
|---|---|---|
| (a) per-query factor | (1−δ) = (n−e)/n ≈ sqrt(rho)+eta; t = least integer with ((n−e)/n)^t ≤ 2^−lam (exact) | [Z] Lemma 9.11, Thm 10.2 |
| (b) MCA error per fold round | 2·a46(n,K,e)/|F| + 2L/|F| (+ L/|F| once per level) | [BCHKS] 4.6, [Z] Lemma 3.10 / 3.20 remark / Thm 10.2 |
| (b) base MCA, last level | a46/|F| + L/|F| | [Z] Thm 8.1 / 7.1 |
| (c) list size | L = ⌊n(A−D)/(A²−nD)⌋ with A = n−e, D = K−1 (L = 1 in UD) | Johnson bound |
| (d) OOD round at the switch into a list-decoded level | L_next²/2 · max(((N−1)/|F|)^{t_ood}, 1/(|F|^{t_ood}−1)), with N = 2^mu′·K′ | [Z] Lemma 9.1, 9.4/9.5, Sec. 11 |
| (d) pads for OOD privacy | r_ood ≥ t_ood fresh coordinates in the next message: c_{i+1} = ⌈(K_i − b_i + t_ood)/2^mu⌉ | [Z] Eq. (10), Lemma 9.4 |
| batching | L_next·(t + t_ood + 1)/|F| | [Z] Lemma 9.11 (powers of rho) |
| front end | FRONT · L_0/|F| | [Z] Thm 12.2 pattern, applied to the packed front end [ours] |
| UD levels | `model.py`'s terms unchanged: ((2^mu/2^j)·n + 2)/|F| per fold, n/|F| base | `model.py` |
| ledger | sum of all terms; query rounds ÷ 2^19; list-decoded fold rounds and the last base challenge ÷ 2^gf; gf is the least value making the level's ground terms ≤ 2^−106, capped at 19; total < 2^−100.5 | [ours] (the `model.py` convention; Flock instead requires 100 bits per round) |
| bytes | `model.proof_bytes` + 16 B per OOD answer + 8 B per ground fold round | [ours] |

**Answer to (d).** In the list-decoding regime, Zook's theorem requires:
- t_ood ≥ 1 OOD samples at every code switch into a list-decoded code;
- for ZK, r_ood ≥ t_ood fresh pad coordinates per switch. These are not extra masked rows: they are coordinates of the next message, at most one extra column per lane in our layout.

The existing ZK requirements (seed ≥ t_i per row, two spare mask coordinates) are unchanged. No OOD sample is needed on the input oracle; the front-end errors are multiplied by L_0 instead.

The model picks t_ood = 2 in most best rows. With t_ood = 1 the OOD term is about 2^−104 at level 1 and uses up the budget. The second sample costs 16 B.

When the next code is uniquely decoded, the OOD round is omitted (list size 1 makes the collision event empty). Thm 10.2 as stated always has t_ood ≥ 1, so the omission is our protocol deviation, shared with today's UD implementation.

**Field-size consequence (GF(2^128)).**
- At L0 (n0 ≈ 1.2-1.6 M), a46/|F| ≈ 2^−80 to 2^−88 per fold round for eta ≤ 0.04. Each of the 5 L0 fold rounds therefore needs about 19 bits of grinding. eta ≥ 0.043 at rate 1/2 falls back inside the UD radius.
- At later levels, 12-19 bits per fold round suffice.

## 5. Table (from `ld_model_output.txt`; printed m; fold grinding ≤ 19 bits; all rows > 100.5 modeled bits)

Abbreviations: q = queries per level; W2 = W2 queries; L = list sizes; gf = fold grinding bits; exp/max = modeled bytes; cells = L0 + later encoded field cells; PoW = estimated grinding time. "today" = `model.py` control.

| Profile | Regime | q | W2 | L | gf | bits | exp B | max B | cells | PoW ms (est) |
|---|---|---|---|---|---|---|---|---|---|---|
| 32 lanes 9/16, today's domains | UD (control, = `model.py`) | 320/112/114/111 | 102 | 1 | 0 | 100.785 | 475,412 | 496,192 | 37.75 M + 4.49 M | 1.9 |
| same | L0 UD, later eta 0.035, t_ood 2 | 320/77/78/70 | 102 | 1/8/8/9 | 0/19/17/14 | 100.544 | 425,281 | 442,568 | same | 4.4 |
| same (half m) | later eta 0.03 | 320/76/77/69 | 102 | 1/10/10/10 | 0/18/14/11 | 100.693 | 423,885 | 441,112 | same | 3.0 |
| 32 lanes 9/16, domains 2^17, 2^13 for L1/L2 | L0 UD, later eta 0.035 | 320/135/142/70 | 102 | 1/6/5/9 | 0/19/17/14 | 100.530 | 476,035 | 497,016 | 37.75 M + 2.26 M | 4.4 |
| same (half m) | later eta 0.015 | 320/126/132/66 | 102 | 1/13/13/20 | 0/19/18/15 | 100.580 | 466,082 | 486,648 | 37.75 M + 2.26 M | 5.0 |
| 32 lanes 8/16 | UD | 437/112/114/111 | 103 | 1 | 0 | 100.904 | 569,693 | 593,552 OVER | 33.55 M + 4.49 M | 1.9 |
| 32 lanes 8/16 | L0 UD, later eta 0.03 | 437/76/77/62 | 103 | 1/10/10/11 | 0/19/18/15 | 100.575 | 514,561 | 534,680 OVER | same | 5.0 |
| 32 lanes 12/16 | UD | 203/112/114/111 | 103 | 1 | 0 | 100.790 | 379,777 | 397,552 | 50.33 M + 4.49 M | 1.9 |
| 32 lanes 12/16 | L0 eta 0.04, later 0.04 | 203/79/81/64 | 104 | 4/7/7/8 | 19/19/16/13 | 100.533 | 329,089 | 343,392 | same | 6.5 |
| 32 lanes 12/16 (half m) | L0 eta 0.025, later 0.015 | 187/73/74/59 | 103 | 6/19/19/22 | 19/19/18/15 | 100.506 | 306,572 | 320,016 | same | 7.4 |
| 16 lanes 8/16 | UD | 437/112/113/101 | 103 | 1 | 0 | 100.842 | 480,656 | 503,744 OVER | 33.55 M + 8.98 M | 1.9 |
| 16 lanes 8/16 | L0 UD, later eta 0.035 | 437/77/78/89 | 103 | 1/8/8/8 | 0/19/18/15 | 100.640 | 435,834 | 456,680 | 33.55 M + 8.95 M | 5.0 |
| 16 lanes 9/16 | L0 UD, later eta 0.035 | 320/77/78/89 | 103 | 1/8/8/8 | 0/19/18/15 | 100.612 | 367,938 | 385,752 | 37.75 M + 8.95 M | 5.0 |
| 64 lanes 11/16 | UD | 227/112/115/111 | 103 | 1 | 0 | 100.805 | 487,823 | 505,632 OVER | 46.14 M + 2.24 M | 1.9 |
| 64 lanes 11/16 | L0 UD, later eta 0.025 | 227/75/78/61 | 103 | 1/12/11/13 | 0/19/18/16 | 100.539 | 440,370 | 454,576 | same | 5.0 |
| 64 lanes 10/16 | L0 UD, later eta 0.025 | 262/75/78/61 | 103 | 1/12/11/13 | 0/19/18/16 | 100.554 | 485,867 | 501,120 OVER | 41.94 M + 2.24 M | 5.0 |

All 3 × 9 lane/sixteenth profiles, under both m rules, are in `ld_model_output.txt`, with the best "L0 UD + later LD" and "L0 LD" choices per profile. The search grid was eta ∈ {0.01, 0.015, 0.02, 0.025, 0.03, 0.035, 0.04, 0.05, 0.075, 0.1, 0.15} ∪ {UD}, separately for L0 and for the later levels, with t_ood ∈ {1, 2}. Rows with a 64-lane or 16-lane layout use `model.py`'s automatic domain rule (later rate ≤ 1/4), not tuned domains.

**What reduces what versus today (32 lanes, 9/16):**
- **Queries:** every list-decoded later level saves 35-41 queries (112/114/111 → 77/78/70). L0 queries drop only at L0 rate ≤ about 1/2 with L0 list decoding, which encodes more data.
- **Encoded data:** level-0 cells drop only at 8/16. That fits only with 16 lanes, where the later levels double, so the total is flat. The one real encoded-data reduction is at the later levels: halving the L1/L2 domains (4.49 M → 2.26 M cells) now fits at 19-bit query grinding.
- **Bytes:** about −54 KB maximum at fixed shape. The headroom can buy the domain halving, or lower query grinding (not modeled).
- **Added prover work (not measured):**
  - fold grinding of about 2-5 ms (estimate);
  - one or two OOD evaluations per switch, each O(next message length) GF(2^128) multiply-adds (about 0.8 M at level 1);
  - padding columns, negligible.

## 6. Proof obligations and what is not covered

Published theorems:
- [BCHKS] Thm 4.6, with its printed constant. Its proof is a sketch (separable case; [Hab25]).
- The Johnson bound.
- [Z] Lemmas 3.10, 3.20 (factor 2 via [Jo26]), 9.1, 9.4, 9.5, 9.11, and Thms 8.1, 9.12, 10.2, 12.2, for Zook's construction over any field, including characteristic 2.

Our composition argument, which nobody has checked:
1. Mapping `model.py`'s level shapes (pad rules, b/c/kap, merged G_a, W2/G2 front-end oracles) onto [Z] Section 11's (ℓ_i, a_i, p, r_i, r_ood,i). In particular, r_ood is counted from the folded pad slack plus t_ood.
2. Keeping W2 uniquely decoded, and adding the `model.py` W2 terms to the last stage.
3. Applying the Λ(C_0) multiplier of [Z] Thm 12.2 to the packed front end's FRONT numerator, which is not Zook's Section 12 reduction.
4. Grinding credit:
   - 19 bits before each query round (as today);
   - up to 19 bits before each list-decoded fold challenge and the last base challenge (new; not in today's implementation or in [Z]).
5. The sum ledger with a 2^−100.5 target instead of per-round 100 bits. The sum is stricter for RBR; Fiat–Shamir with hash-query budgets is not analysed here.
6. Omitting OOD rounds at UD switches; Thm 10.2 as stated has t_ood ≥ 1.
7. The t_ood = 2 zero-evader (two independent RS-generator rows). [Z] Sec. 11 instantiates only t_ood = 1, though Thm 9.12 allows any t_ood with the stated error.
8. The m rule: "half" goes beyond the printed Thm 4.6 statement. It is justified only by Sec. 3.2's derivation for Thm 1.5, which Flock also relies on.

Not covered:
- the Rust implementation (no code was changed or run);
- the Lean capstone (UD instantiation);
- Merkle/Fiat–Shamir compilation;
- the inherited `model.py` UD radius ⌊(n−K)/2⌋, which ignores [BCHKS] Cor. 1.4's 3/(δn) backoff, in both control and UD levels;
- prover-time effects, which are only estimated.

## 7. Relation to earlier work in this repo

The hybrid idea (L0 UD, later levels list-decoded with one OOD sample each) was already modeled in `DESIGN_Q/q_shape2.py`. That model used ArkLib's Thm 4.6 constant, and its output `q_shape2_ld.out` reports maxima of 421-435 KB at rate 2/3.

The deleted LD_STUDY (git `46ef064`) audited [BCHKS], BCIKS20, BCGM25, the Feb. 2026 Zook text, and binary-field counterexamples beyond Johnson (ECCC TR26-237).

This file:
- re-derives the bounds from the **2026-11-16 Zook revision**: theorem numbers moved (Thm 9.10 → 9.12/10.2), the char ≠ 2 restriction is gone, and Section 11 gives r_ood/t_ood;
- adds the [Jo26] interleaving factor, the r_ood pads, t_ood = 2 and the fold-grinding cap;
- sweeps lanes 16/32/64 and 8-16 sixteenths;
- finds the halved-later-domain profile.

Its numbers agree with q_shape2 to within about 10 KB, which comes from modeling differences.
