# G02 — Characteristic-two ZK ingredients for the Bizook general-R1CS IOP

Gate task G02 (research and written plan; no Lean). Date 2026-11-19.
**Status: needs-resolution.** The research is complete and a construction is recommended. Two things block marking the gate closed: the current (Nov 16) Zook revision could not be obtained, and the ZK of the recommended construction rests on adaptation obligations. Those obligations have paper proof sketches, checked by computation, but no published theorem covers them. See §8 and §9.

Sources, URLs and hashes: `SOURCES_FETCHED.txt`. Computational checks: `checks/` (run with `python3 -I`).

---

## 0. Bottom line

1. **Where characteristic two breaks Zook (Feb 25 text).** Every ZK clause carrying `char(F) ≠ 2` traces back to the same point: the **sum-of-univariates sumcheck mask** `ŝ1(X1)+…+ŝk(Xk)` (Constr. 6.3, and the outer masks of Constr. 11.4). Its hypercube partial sums carry the factors `2^{k−j}` and `2^{k−j−1}`. In characteristic 2 the mask therefore vanishes completely from rounds `1..k−2`, and those round messages reveal witness partial sums. Theorem 11.3 has a second dependency: its value claim `v_M = const_M + 2·ξ̄_M(α)` (extract line 4341). The composition, base-case, code-switching and ZK-code statements (Thm 4.5, Lemma 7.3, Lemma 9.3, Lemma 9.8, Prop 3.19, Claim 3.23) carry no characteristic hypothesis.
   I confirmed both the obstruction and the repair computationally (§2.3):
   - Over GF(2^8) the Zook mask map is rank-deficient (for example rank 4 instead of 13 at k=4, ℓzk=4).
   - Over GF(4), two witnesses with the same public claim give **different** transcript distributions, an explicit counterexample.
   - Over GF(5) the same experiment gives identical distributions, as Lemma 6.4 predicts.
2. **The repair.** Replace the mask by the **suffix-selector mask** `M(X) = tail + Σ_j s_j(X_j)·Π_{l>j} X_l` with `s_j(0)=0`. This is the local Bizook design: `MaskAlgebra.lean` and `Mask*.lean`. Its compressed transcript map, from the `Dk+1` coins to the `1+Dk` transmitted scalars, is a **bijection that does not depend on the challenges**. So for every fixed challenge vector and every witness, the masked transcript is exactly uniform.
   I checked the round formula, the bijection and the final value by brute force for k≤4 and D∈{1,2,3,5}. Lean already proves the cubic inverse and the challenge-free bijection (M01–M06). It does not yet prove the link from the multivariate mask to the round formula.
3. **Recommended construction, "B0".** It is Spartan-style, has one masked cubic sumcheck, and is all-characteristic for ZK. Its parts:
   - a ZK-encoded witness+mask codeword;
   - the row point τ;
   - the suffix-masked zero-check sumcheck;
   - a **hidden product gadget** (Cramer–Damgård / BCL22 style) instead of revealing `Az~(α), Bz~(α), Cz~(α)`;
   - one batched **hidden** linear claim;
   - a Zook Construction 7.2 / Ligero / Aurora-style terminal: full-length blinders, one aggregate scalar, full coefficient responses and paired spot-check queries.

   Every verifier-visible scalar is absorbed by exactly one fresh coin block, so the whole view is a witness-free function of a uniform vector. That gives **perfect HVZK (ζ = 0) jointly for the entire view**: sumcheck, product responses, responses, aggregate, and all queried codeword cells. The argument is a single triangular change of variables, not marginal uniformity.
   I checked it on a GF(2^8) R1CS with arbitrary field witnesses, including zero challenges:
   - an explicit invertible coin bijection maps `view(w1)` to `view(w2)` exactly (60/60);
   - a witness-free `Φ(ρ, Y)` reproduces the honest view exactly (60/60);
   - undoing any one coin adjustment breaks the equality (negative controls).
4. **What is known and what is new.** These ingredients have known proofs: the ZK code over binary fields (Aurora §7.1, Dia25 Lemma 4.4, local `NovelPadPrivacy`), the blinder/terminal (Zook Lemma 7.3, Aurora Thm 5.7, Dia25 Thm 4.3), and the product gadget (BCL22 Lemma 4.17 pattern). The char-2 small-mask sumcheck and the whole-B0 joint simulator are **not proved in any inspected source**. They are adaptation obligations with verified sketches (§9 A1–A8).

---

## 1. Source versions

| Source | Version used | Status |
|---|---|---|
| Zook ePrint 2026/391 | **Feb 25 2026** PDF, Wayback capture with byte digest matching the origin. Stored at `fetch/wayback/`; its `pdftotext` output is identical to the G01 extract. | Current Nov 16 revision **not obtained**: Cloudflare 403 on every eprint route, no Wayback capture after Nov 16, no mirror. Bot check not bypassed. |
| BCL22 ePrint 2020/1527 | Oct 14 2021 | read §4, Thm 9.1 |
| CFS17 ePrint 2017/305 | Apr 6 2017 | read §2.2, §4.4, Thm 5.1/6.4 statements |
| Libra ePrint 2019/317 | 2020-06 PDF | read §4.1, Thm 3 |
| Aurora ePrint 2018/828 | 2019-05 PDF | read §5.1, §7.1, §9 |
| RW24 ePrint 2024/816 | 2024-05 PDF | read Thm 5.2 statement, binary-field remarks |
| Dia25 ePrint 2025/1015 | 2025-06 PDF | read Constr 4.1, Thms 4.2–4.3, Lemma 4.4 |
| ArkLib Spartan | 608f550b (Spartan dir identical to 51a35e41) | stage list and terminal oracle type |

Line numbers `Lnnnn` below refer to `evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt`.

---

## 2. Zook (Feb 25): exact characteristic-two dependencies and repairs

### 2.1 The mechanism

In Construction 6.3 (L2129–2183) the honest round message is

`ĥ_j(X) = Σ_{b_{j+1..k}} [ŝ1(γ1)+…+ŝ_{j−1}(γ_{j−1}) + ŝ_j(X) + Σ_{i>j} ŝ_i(b_i)] + ε·(witness part)`.

Summing over the free variables gives

`2^{k−j}·(Σ_{i<j} ŝ_i(γ_i) + ŝ_j(X)) + 2^{k−j−1}·Σ_{i>j}(ŝ_i(0)+ŝ_i(1)) + ε·(…)`,

and `µ̃ = 2^{k−1}·Σ_i(ŝ_i(0)+ŝ_i(1))`.

The proof of Lemma 6.4 says the non-constant coefficients of ĥ_j are `2^{k−j}` times those of s_j, and then uses `char(F) ≠ 2` (L2237) to conclude that the mask map has kernel dimension k−1, image `T`, and uniform fibres.

In characteristic 2 this fails:
- for j ≤ k−2 the mask contributes nothing, so ĥ_j equals ε times the witness partial-sum polynomial and is revealed **exactly**;
- for j = k−1 only a constant is masked;
- for k ≥ 2, µ̃ = 0.

Measured (`checks/mask_checks.out`, E1):

| GF(2^8) | rank of masks → transcript | needed 1+k(ℓzk−1) | rounds with zero mask part |
|---|---|---|---|
| k=2, ℓzk=3 | 3 | 5 | – (non-constant part of ĥ1 unmasked) |
| k=3, ℓzk=3 | 3 | 7 | round 1 |
| k=4, ℓzk=4 | 4 | 13 | rounds 1, 2 |
| k=5, ℓzk=3 | 3 | 11 | rounds 1, 2, 3 |

Over GF(257) every rank equals the needed value. E3 enumerates exhaustively:
- **GF(4)**, Zook masks: two degree-2 witness polynomials with the same public claim give **different** transcript distributions (support 64 = 4^3, not 4^5). This contradicts Lemma 6.4's conclusion when `char 2` is allowed.
- **GF(5)**: identical distributions.

### 2.2 Per-statement table (Feb 25 text)

| Statement | Characteristic dependency | Source of the dependency | Char-2 repair |
|---|---|---|---|
| Lemma 2.11 (L824–841, overview of 6.3) | `char ≠ 2`, stated: "mask contribution … does not cancel" | sum-of-univariates mask | suffix-selector mask (§2.3) |
| Thm 6.2 / Constr 6.3 / **Lemma 6.4** (L2088–2270) | `char ≠ 2`, ℓzk ≥ 2 | factor 2^{k−j} (L2237) | §2.3; also ℓzk ≥ 3 needed, see §2.5(a) |
| Lemma 6.5 (RBR) | none | – | must be re-derived for the changed mask relation (S1 only) |
| Thm 7.1 / Constr 7.2 / **Lemma 7.3** (L2467–2618) | **none** | – | use as is: B0 terminal |
| Thm 8.1 (= 6.3 ∘ 7.2) (L2779–2887) | `char ≠ 2` | inherited from Thm 6.2 only | 6.3 with suffix masks + 7.2 |
| Thm 9.6 / Constr 9.7 / **Lemma 9.8** (L3108–3300) | **none** | – | use as is if code switching is ever used |
| Lemma 9.3, private zero-evader (L2941–3020) | none | – | usable as is |
| Thm 9.10 (= 6.2 then 9.6) (L3520–3625) | `char ≠ 2` | inherited from Thm 6.2 (proof at L3600–3615) | as for 6.2 |
| Thm 10.2 (iterates 9.10, base 7.1) (L3646–3830) | `char ≠ 2` | inherited from Thm 9.10 | as for 6.2 |
| **Thm 11.3** / Constr 11.4 (L3962–4355) | `char ≠ 2`, ℓ_out ≥ 2ℓ_in, ℓ_in ≥ 4 | (i) outer masks `ξ1(a1)+…` are sum-of-univariates (Constr 11.4 step 4–6); (ii) value claim `v_M = const_M + 2·ξ̄_{M,log ℓ+1}(α)`, "multiplication by 2 is a bijection" (L4341–4343) | (i) suffix-selector outer masks; (ii) B0 product gadget, or A0 coefficient-1 inner masks (§2.4) |
| Thm 4.5, HVZK composition (L1834–1945) | none | – | not needed by B0 (direct single-IOP proof); reusable |
| Def 3.16, Prop 3.19, Claim 3.23 (ZK codes) | none | – | B0 code ZK (but see §2.5(b)) |

The RBR clauses of these theorems carry no characteristic hypothesis (G01 §6). Their adaptation to changed masks is not a ZK question; see §5.9.

### 2.3 Repair A — suffix-selector sumcheck mask (verified algebra)

**Coins** (named `m` throughout, to avoid clashing with `a = Ãz(α)`). `m_{j,e}` for j ∈ [k], e ∈ [1..D], plus `tail`. That is `Dk+1` field elements, with D at least the per-round degree of the summand.

**Mask.** `M(X) = tail + Σ_{j=1}^k s_j(X_j)·Π_{l>j} X_l` with `s_j(X) = Σ_{e=1}^D m_{j,e} X^e`, so `s_j(0)=0`.

**Round polynomial in characteristic 2**, writing `R_0=0` and `R_j = R_{j−1}·γ_j + s_j(γ_j)`:

`h^M_j(X) = Σ_{x_{>j}∈{0,1}} M(γ_{<j},X,x_{>j}) = s_j(X) + X·R_{j−1} + [j<k]·s_{j+1}(1) + [j=k]·tail`.

Derivation. Over the free variables `Σ Π_{l>j} x_l = 1`. Terms i > j+1 carry the factor `2^{i−j−1} = 0`. The tail carries `2^{k−j}`, which is nonzero only for j=k. Term i = j+1 contributes `s_{j+1}(0)+s_{j+1}(1) = s_{j+1}(1)`. This is exactly the local `maskRound s R_{j−1} nextSum` (`MaskAlgebra.lean`, `MaskTargets.roundPolynomial`).

**Initial sum and final value.**
- `Σ_{x∈{0,1}^k} M(x) = s_1(1)` (`observe.initial`).
- After k rounds the running value is `M(γ) = tail + Σ_j s_j(γ_j)·Π_{l>j}γ_l`. This is local `suffixEvaluation`, proved as M02 (`Mask2.terminal_suffix`).

**Observation map.** The verifier sees:
- the initial sum `µ̃ = Σ_e m_{1,e}`;
- per round the compressed message `(c_0, c_2..c_D)`, where `c_1 = running + Σ_{e≥2} c_e` is reconstructed (char 2; `MaskAlgebra.decompress_consistent`).

The mask part of the observation is `(Σ_e m_{1,e}; [j<k]·Σ_e m_{j+1,e} or tail; m_{j,2..D})`. It contains **no challenge**. The inverse is
- `m_{j,e} = c_{j,e}` for e ≥ 2;
- `tail = c_{k,0}`;
- `m_{j,1} = (j=1 ? µ̃ : c_{j−1,0}) + Σ_{e≥2} m_{j,e}`.

This is local `recover` (M03/M04), generalized to degree D. So it is a linear bijection `F^{Dk+1} → F^{Dk+1}`, independent of γ, for every k ≥ 1.

**Transcript.** For `Q = εP + M`, the compressed transcript equals `ε·compress(P-rounds(γ_{<j})) + observe(m, tail)` by linearity of partial sums and of coefficient extraction. For each fixed full challenge vector this is a translation of a bijection, so it is uniform on `F^{Dk+1}` for every witness, every ε (including 0) and every γ (including 0 and 1).

**Checks** (`mask_checks.out` E2/E3). Over GF(2^8), for k ∈ {1..4}, D ∈ {1,2,3,5} and challenges including all-0 and all-1:
- brute-force partial sums equal the formula;
- the initial sum equals `s_1(1)`;
- the final value equals `suffixEvaluation`;
- the rank is `Dk+1` and the observation matrix is identical across challenges.

Exhaustively over GF(4) (k=2, D=2) the transcript distribution is uniform and identical for two different witnesses. The same holds over GF(3), so the construction is in fact characteristic-agnostic, but only characteristic 2 is needed.

**Limit: no extra degree of freedom.** The `Dk+1` coins are used up by the transcript. Revealing **any** additional independent functional of the mask breaks ZK unless more coins are added: for example an individual `s_j(γ_j)` (Zook reveals `µ̃_j = ξ_j(α_j)`, Constr 11.4 step 7, L4166), or `M(γ)` when `M(γ)` is not determined by already revealed data. This is a hard constraint for G03.

### 2.4 Repair B — hiding the evaluation claims `Az~(α), Bz~(α), Cz~(α)`

Spartan reveals `v_M = M̃z(α)`, which is three witness functionals. Zook masks them with inner masks and then needs `·2` (L4341). Two char-2-safe options follow.

**B0 (recommended): hidden product gadget.** The values `a, b, c` stay hidden.
- After the last sumcheck challenge the prover commits `aux = (ρ1, ρ2, π = ρ1ρ2, σ = ρ1·b + ρ2·a)` in a padded codeword.
- The verifier sends `λ`.
- The prover sends `T = ρ1 + λa` and `U = ρ2 + λb`.
- Honest identity: `T·U = π + λσ + λ²·ab` (characteristic-free).
- ZK: `(T, U)` is a translation of uniform `(ρ1, ρ2)` for every `(a, b, λ)`, including λ = 0.
- Known pattern: BCL22 Constr. 4.14 sends α-masked vectors `αz_A+y_A` with `µ1, µ0`, and Lemma 4.17 proves ZK by linear algebra "for every finite field F", needing only `α ∈ F∖{0}` and nonzero tensor entries.
- Soundness: the identity is a degree-≤2 polynomial in λ whose coefficients are fixed before λ, so the error is ≤ 2/(|F|−1) for λ ≠ 0. Not verified here; producer R07/R08.

**A0 (alternative, Zook-aligned): coefficient-1 inner masks.**
- `V_M(X) = M̃z(X) + c_M·X_k(X_k+1)`. Since `X(X+1)` vanishes on {0,1}, `V_M = Mz` on the cube.
- Reveal `v_M = V_M(α) = M̃z(α) + c_M·α_k(α_k+1)`. This is uniform iff `α_k ∉ {0,1}`.
- Either sample `α_k ∈ F∖{0,1}` (perfect ZK, as Zook does at L4163), or accept `ζ ≤ 2/|F|`.
- The coefficient is 1, so no division by 2 occurs.
- Cost: the summand degree in X_k becomes 5 (checked: round degrees [3, 5], `b0_protocol_check.out` C3). The outer mask needs degree 5 in round k, so the local cubic algebra must be generalized to a per-round degree vector.

### 2.5 Other discrepancies found in the Feb 25 text

These are not fatal for B0. Whether the Nov 16 revision fixes them is unknown.

**(a) Mask length too small for the honest round polynomial.** Construction 6.3 sends `ĥ_j ∈ F_{<max{2,ℓzk}}[X]` (L2151) and assumes ℓzk ≥ 2 (L2129, L2187). But the honest witness part `⟨f(γ,X,…), ⊙_j sl(st,(γ,X))⟩` is a product of two linear-in-X polynomials, so it has degree 2. Completeness and full masking therefore need ℓzk ≥ 3. The Plonky3 `p3-sumcheck` implementation of Constr 6.3 independently states "ell_zk must be at least 3 … covers the degree-2 plain round polynomial".

**(b) RS encoding needs `0 ∉ L`.** Lemma 9.5 (L3036–3039) calls `(f̂ + X^ℓ·r̂)(L)` an r-query perfect ZK encoding "from prior work". This needs `0 ∉ L`, because `X^ℓ` vanishes at 0. More generally the pad factor must not vanish on L. Additive (char-2) FFT domains are subspaces and contain 0, so use an affine coset disjoint from the pad-factor zeros:
- local `NovelPadPrivacy.affine_highPad_uniform` and `Pad.basis_eval_affine_ne_zero`;
- Dia25 Lemma 4.4, domain `S^(0)` disjoint from `⟨β_0..β_{ℓ−1}⟩`;
- Aurora §7.1 "L affine so that 0 ∉ L".

**(c) Coefficient of the inner masks.** Thm 11.3's value claim writes `v_M = const_M + 2·ξ̄(α)` (L4341). The honest `ĝ(α,X,a)` formula in step 6 adds the inner masks **once** (L4117–4162). The extracted text is ambiguous about where the factor 2 comes from. In any case, A0 defines the masked polynomial with coefficient 1 and proves uniformity directly.

---

## 3. Other characteristic-agnostic ZK constructions inspected

| Source and theorem | Field / characteristic hypotheses (exact) | ZK notion and mask style | Usable for Bizook |
|---|---|---|---|
| **BCL22** Thm 4.2/4.13, Constr 4.14, Lemma 4.17; Thm 9.1 | "For every finite field F" (tensor IOP); point-query IOP needs \|F\| = Ω(N) for soundness O((M+k^t)/\|F\|). Challenges α, ρ_i ∈ F∖{0}. **No characteristic restriction.** | Semi-honest-verifier ZK (bounded-query with ZK codes); **full masks** y, y_A, y_B (≥2× overhead) + random R1CS gadget rows `(p, q, p∘q)`; soundness only (no RBR or knowledge statement found) | The α-masking / scalar-product gadget pattern behind B0's product step. Not a drop-in protocol: tensor queries + holography; different code model. |
| **CFS17 / BCFGRS16** (Thm 5.1, Thm 6.4) | "Let F be a field"; sums over H ⊆ F with \|F\| ≥ const·\|H\|; notes the multilinear commitment is not hiding when char ≠ 2 (CFS17 §2.2 p. 9 and §5 opening; CFS17 text, not the Zook extract) | Perfect ZK in the IPCP model; full random mask A summing to 0, oracle of size \|F\|^m | Only the principle: a full mask with the same individual degree is characteristic-agnostic. Exponential-size oracle; not usable. |
| **Libra** Constr 1, Thm 3 | Protocol 2 header "Let F be a prime field"; the ZK proof counts "ℓd+1 independent constraints" for `g = a0 + Σ g_i(x_i)` | Small sum-of-univariates mask, the **same structure as Zook**; reveals `g(r)` and hence `f(r)` (masked later by GKR randomizers) | **Not usable in char 2**: same 2^{ℓ−i} collapse as §2.1. Only a sketch-level proof. |
| **Aurora** Thm 5.7 / Prot 5.8 (ZK univariate sumcheck); Thm 7.4 / Prot 7.5; **Thm 9.2** | Additive cosets (affine subspaces) in F; **Thm 9.1/9.2 explicitly "over binary fields F"**, with L a subspace satisfying 2max(m,n+1)+2b ≤ ρ\|L\| | ZK against b-query **malicious** verifiers; full random RS codeword q, sumcheck on `c·f + q` (c ∈ F incl. 0); witness LDE randomized with b extra coefficients; L disjoint from H | A **known char-2 ZK R1CS IOP** (univariate, FRI-based). Fallback if the multilinear route fails. Its Thm 5.7 ZK proof is the characteristic-free blinder argument B0 reuses. |
| **Dia25** Constr 4.1, **Thm 4.3** (perfect ZK), Lemma 4.4 | Binary field L/F2, novel basis, domain S^(0) affine and disjoint from ⟨β_0..β_{ℓ−1}⟩; explicitly characteristic 2 | Perfect ZK for a multilinear PCS (BaseFold/FRI-Binius); full random mask t' + combination α·t + t'; the **simulator is given the evaluation s** | Known char-2 proof of (i) high-pad ZK in the novel basis (matches local `NovelPadPrivacy`) and (ii) the full-mask-plus-combination trick. Its PCS reveals s, so it fits only where the opened value is already simulatable (S1 option). |
| **RW24** Thm 5.2 | "constructible finite field ensemble", binary base codes and extension fields used explicitly | Malicious t-restricted ZK; random shift R + γ·c on tensor codes; **constant soundness** | Technique reference only. |
| **Zook** Thm 4.5, Lemma 7.3, 9.3, 9.8, Prop 3.19 | none | HVZK for IORs with distinguisher classes | Lemma 7.3 is the B0 terminal argument. |
| **ArkLib Spartan** (A4–A10) | Field, Fintype, SampleableType; any characteristic | **not ZK**: WitnessAttachment sends the witness oracle; the terminal queries MLE-evaluation oracles (`Terminal.lean`: `Query := point`) | R1CS embedding, zero-check and sumcheck RBR stay reusable. The second sumcheck and the ideal MLE terminal are replaced in B0. |

No inspected source gives a **small-mask** (sub-linear-coin) ZK sumcheck valid in characteristic 2. The suffix-selector mask is local Bizook mathematics, and its proof obligation is A1.

---

## 4. Local mask algebra: what it proves, and what the simulator still needs

**Proved in Lean (local):**
- `PadPrivacy`: `prob_bijective`, `prob_surjective_addHom` (counts fibres, kernel allowed), `prob_masked_surjective`, `triangularMask`, `prob_joint_mask` (two blocks: a surjective additive pad plus a translation whose shift may depend on the first block), and `prob_adaptive_joint_mask` (the observation map may be chosen after seeing the masked vector).
  - `prob_product` (average over a product space) is **private**.
  - High-monomial specialization `highPadding_uniform`: needs q ≤ r, injective, **nonzero** points.
- `MaskAlgebra` (char 2), cubic only: `decompress_consistent`, `decompress_compress`, `maskRound_booleanSum`, `maskRound_eval`, `maskRound_next`, `final_mask_opening`.
- `Mask.lean` / `Mask2.lean` (M01–M06), for 3k+1 normalized cubic coins with k > 0:
  - `compressed_round`: the compressed round of `maskRound` equals `observe`;
  - `terminal_suffix`: the running mask equals `suffixEvaluation`;
  - `recover_observe`, `observe_recover`, `observation_bijective`;
  - `translated_bijective`: translation by any fixed observation.
  - `observe` takes **no challenge**.
- `NovelPadPrivacy`: `highPad_surjective` and `highPad_uniform` (q ≤ p distinct points, normalizer and factor premises); `affine_highPad_uniform` discharges the factor premise on the affine domain.
- `NovelPadQueries.raw_queries_source_independent`: full raw-tuple answer distribution, repeated positions kept.

**Missing pieces for the B0 simulator** (each is an obligation in §9):
1. The **partial-sum link**: the honest round polynomial of `Q = εP + M`, as a hypercube partial sum of the multivariate suffix-selector `M`, equals `ε·h^P_j + maskRound(...)`. Local proofs cover only the recurrence side. Checked numerically (E2). → A1, A2.
2. The honest view written as `Φ(x, ρ, Y)`, with `Φ` witness-free and `Y` an explicit tuple of six blocks. → A6, A7.
3. An **n-block triangular uniformity lemma**: iterate `prob_joint_mask` with per-block surjective maps that may depend on ρ (query sets), and average over ρ (expose `prob_product`). → A6.
4. Pad surjectivity for the **actual** C00 code and domain, for two codewords with independent pads, at the actual query sets with repeats. → A4.
5. Product-gadget and blinder translations. These are trivial uses of `prob_bijective`. → A3, A5.
6. Finite nonempty simulator coins, including a random function on each domain so repeated reads are handled. → A7.
7. A0/S1 only: per-round degree generalization of `Data`, `observe` and `recover` (local `Data` has fixed linear, quadratic and cubic fields). → A9.

The local results are joint statements: whole vectors and dependent shifts. They are the right tools, but no current statement covers the whole adaptive view (the README warning is confirmed).

---

## 5. Recommended construction B0 (general R1CS, arbitrary field witness, char 2)

### 5.1 Notation

- `F = GF(2^128)`.
- `z = (x, w)` per `Review/R1CS.lean`; x is public and includes any constant coordinate; w is private (arbitrary field values). Row and column padding laws come from F03.
- Rows are padded to `m = 2^k` with `k ≥ 1`; padded rows are zero.
- `eq(i,X) = Π_l (i_l X_l + (1+i_l)(1+X_l))`.
- `M̃z(X) = Σ_i eq(i,X)(Mz)_i`.
- `P(X) = eq(τ,X)·(Ãz(X)·B̃z(X) + C̃z(X))`, individual degree ≤ 3. In char 2, `−` is `+`.
- Row combinations `r_M(α)_j = Σ_i eq(i,α) M[i,j]`, split into public and private parts. Then `a = Ãz(α) = ⟨r_A^pub,x⟩ + ⟨r_A^w,w⟩`, and b, c likewise.
- Mask `M(X)` per §2.3 with D = 3, giving `3k+1` coins `(m_{j,e}, tail)`.
- `E = eq(τ,α)`.
- Encoding: `Enc_L(c)` evaluates `Σ c_i·B_i(X)` on domain L in a fixed basis (monomial or novel). The message coefficients come first, then `κ` **high pad** coefficients. **Domain condition:** the pad-evaluation map must be surjective onto `F^{S}` for every set S of ≤ κ distinct points of L.
  - Monomial basis: `0 ∉ L` (`PadPrivacy.highPadding_uniform`).
  - Novel basis: affine domain per `NovelPadPrivacy.affine_highPad_uniform` or Dia25 Lemma 4.4.

### 5.2 Message schedule (each prover message is a proof string of field cells, followed by a challenge)

| Round | Prover message (cells) | Fresh prover coins | Verifier challenge |
|---|---|---|---|
| 1 | `W1 = Enc_{L1}(w ‖ (m_{j,e}) ‖ tail ‖ p1)` | masks (3k+1), pads `p1 ∈ F^{κ1}` | `τ ∈ F^k` |
| 2 | `µ̃ = Σ_x M(x) = m_{1,1}+m_{1,2}+m_{1,3}` (1) | – | `ε ∈ F^×` (soundness; ZK holds for all ε) |
| 2+j, j=1..k | `(c_{j,0}, c_{j,2}, c_{j,3})` of `h_j(X) = Σ_{b∈{0,1}^{k−j}} Q(α_{<j},X,b)`, `Q = εP + M` (3) | – | `α_j ∈ F` |
| k+3 | `W2 = Enc_{L2}(ρ1, ρ2, ρ1ρ2, ρ1b+ρ2a ‖ p2)`, with a = Ãz(α), b = B̃z(α) | `ρ1, ρ2`, `p2 ∈ F^{κ2}` | `λ ∈ F^×` |
| k+4 | `T = ρ1+λa`, `U = ρ2+λb` (2) | – | `η ∈ F^×` |
| k+5 | `G1 = Enc_{L1}(g1)`, `G2 = Enc_{L2}(g2)`, `µ' = ⟨g1\|msg, σ1⟩ + ⟨g2\|msg, σ2⟩` (1) | `g1 ∈ F^{n_w+3k+1+κ1}`, `g2 ∈ F^{4+κ2}` | `γ ∈ F` (or F^×) |
| k+6 | `u1 = g1 + γ·(w‖m‖tail‖p1)`, `u2 = g2 + γ·(aux‖p2)` (full vectors) | – | `S1 ⊆ L1`, `S2 ⊆ L2` (t positions each; with or without replacement) |

**Verifier reconstruction.**
- `c_{j,1} = run_{j−1} + c_{j,2} + c_{j,3}`, with `run_0 = µ̃` (public zero-check claim 0, so `ε·0 + µ̃`) and `run_j = h_j(α_j)`.
- `R = run_k`.
- Compression soundness is producer R05.

**Hidden linear claims** on the committed messages, batched with `(1, η, η²)`:
- L1: `ρ1 + λ⟨r_A^w,w⟩ = T + λ⟨r_A^pub,x⟩`
- L2: `ρ2 + λ⟨r_B^w,w⟩ = U + λ⟨r_B^pub,x⟩`
- L3: `εE·π + εEλ·σ + λ²εE⟨r_C^w,w⟩ + λ²·M(α) = λ²R + εE·T·U + λ²εE⟨r_C^pub,x⟩`

where `M(α) = tail + Σ_j Π_{l>j}α_l·(m_{j,1}α_j + m_{j,2}α_j² + m_{j,3}α_j³)` is a linear form on the mask coins. L3 is the final sumcheck relation `R = εE(ab+c) + M(α)` multiplied by λ², with `λ²ab` replaced by `TU + π + λσ` (char 2).

This gives:
- `σ1` on `(w, m, tail)`: w-part `λ r_A^w + ηλ r_B^w + η²λ²εE r_C^w`; mask part `η²λ²·(Π_{l>j}α_l·α_j^e)`; tail `η²λ²`.
- `σ2 = (1, η, η²εE, η²εEλ)` on `(ρ1, ρ2, π, σ)`.
- `µ = T + λa_pub + η(U + λb_pub) + η²(λ²R + εE·TU + λ²εE·c_pub)`.

**Decision.**
- (i) `⟨u1|msg,σ1⟩ + ⟨u2|msg,σ2⟩ = µ' + γµ`.
- (ii) For every s ∈ S1, `Enc(u1)(s) = G1(s) + γ·W1(s)`; likewise for S2.

The read program should be non-adaptive: all designated cells are read, then the decision is made.

This is a general-R1CS simplification of the audited Rust ZK01 frontend (product auxiliary oracle, T/U responses, one aggregate, full coefficient responses, paired queries). The Boolean packing, Horner and square stages are dropped. The README says Rust does not fix the construction; the overlap only explains why the local algebra fits.

### 5.3 Completeness

Every check passes for every satisfying arbitrary-field witness and every challenge value, including zeros (`b0_protocol_check.out` C1, 60/60, two witnesses, zero/one challenge patterns). Producers: P02, P03, R03–R05, R07, C09.

### 5.4 Leakage ledger and budget (joint, entire view)

| Verifier-visible block | Cells | Absorbing fresh coins | Mechanism (local tool) |
|---|---|---|---|
| `µ̃`, `(c_{j,0},c_{j,2},c_{j,3})_{j≤k}` | 3k+1 | masks `(m_{j,e}, tail)`, 3k+1 | challenge-free bijection `observe` translated by `ε·Δ(w,ρ)` (`observation_bijective`, `translated_bijective`) |
| `T, U` | 2 | `ρ1, ρ2` | translation (`prob_bijective`) |
| `W1[S1]` (distinct positions) | ≤ t | pads `p1`, κ1 ≥ t | surjective pad evaluation + shift by earlier coins (`highPadding_uniform` / `highPad_uniform` / `raw_queries_source_independent`) |
| `W2[S2]` | ≤ t | pads `p2`, κ2 ≥ t | same |
| `u1` | n_w+3k+1+κ1 | blinder `g1` | translation (`triangularMask`) |
| `u2` | 4+κ2 | blinder `g2` | translation |
| `µ'` | 1 | – | determined: `⟨u,σ⟩ + γµ` |
| `G1[S1], G2[S2]` | ≤ 2t | – | determined: `Enc(u)[S] + γ·W[S]` |
| challenges, `c_{j,1}`, R, µ, σ | – | – | public functions of the above |

**The budget is tight.** Each independent visible scalar consumes exactly one coin dimension, and the only slack is `κ − t`. Hence:
- each of W1 and W2 may be queried at most **κ distinct positions over the whole protocol** (here only in the terminal);
- the values `M(α)`, `a, b, c`, `π, σ`, any individual `s_j(α_j)` and any second opening of W1/W2 must **never** be revealed. In B0, `M(α)` is not determined by visible data, because it would expose `εE(ab+c)`.

**Illustrative sizing (not frozen).** Unique decoding at rate 1/2 with δ = 0.24 gives `(1−δ)^t ≤ 2^−128` for t = 324, so κ1, κ2 ≥ 324 and `|L1| ≥ 2(n_w+3k+1+κ1)`.

### 5.5 HVZK claim for B0 and its proof sketch (perfect, joint)

**Claim (proposed M08 target, not yet a theorem).** Assume:
- k ≥ 1;
- κ1 ≥ t and κ2 ≥ t;
- the pad-evaluation maps of L1 and L2 are surjective at every set of ≤ t distinct points;
- coins are uniform over their full product spaces;
- challenges are uniform over their declared finite nonempty types (ZK needs no zero exclusions).

Then for every statement x, every satisfying w and every Boolean test of `Review.View`, the honest view distribution equals the simulator's, so `ZeroKnowledge` holds with `ζ = 0`.

**Simulator.** `S(x; ρ, Y)`:
- sample ρ uniformly from the challenge sequence;
- sample `Y = (T_sc ∈ F^{3k+1}, (T,U) ∈ F², u1, u2, f1: L1→F, f2: L2→F)` uniformly; the random functions answer queries, so repeated positions are consistent;
- output `Φ(x, ρ, Y)`, where Φ computes `µ = µ(x,ρ,T_sc,T,U)`, `µ' = ⟨u,σ⟩ + γµ` and `G_i(s) = Enc(u_i)(s) + γ f_i(s)`, and assembles `Review.View`.

Φ uses only public data.

**Proof sketch.** Fix ρ and w, and order the coins as (masks, (ρ1,ρ2), p1, p2, g1, g2). The map from coins to the visible block `Y_real = (T_sc, (T,U), W1|S1, W2|S2, u1, u2)` is block-triangular. Each block equals a surjective additive function of its own coins plus a shift depending only on earlier coins, w and ρ:
- `T_sc = observe(masks) + εΔ(w,ρ)`;
- `(T,U) = (ρ1,ρ2) + λ(a,b)`;
- `W1|S1 = Pad_{S1}(p1) + Enc(w‖masks‖0)|S1`;
- `W2|S2 = Pad_{S2}(p2) + Enc(aux(ρ1,ρ2,a,b)‖0)|S2`;
- `u1 = g1 + γ(w‖masks‖p1)`;
- `u2 = g2 + γ(aux‖p2)`.

Iterating `PadPrivacy.prob_joint_mask` (`triangularMask` + `prob_surjective_addHom`) shows `Y_real` is uniform on its codomain for every w. Since `view = Φ(x, ρ, Y_real)` identically (honest µ' and G answers satisfy the same formulas), averaging over ρ (`prob_product`) gives equality for every test. The argument is a single joint change of variables over the whole view. It never uses marginal uniformity of a single message.

**Numerical confirmation** (`b0_protocol_check.out`, GF(2^8), k=2, n_w=4, t=κ=3, 60 trials including zero and one challenges):
- C2: an explicit coin map makes `view(w2, coins₂, ρ) = view(w1, coins₁, ρ)` in 60/60 trials, and mapping back recovers the original coins (bijection);
- C4: `view = Φ(ρ, Y)` with witness-free Φ in 60/60 trials;
- N1: putting back any one original coin block makes the views differ in ≥19/20 trials, so every ingredient is load-bearing.

### 5.6 Variants

**A0 (Zook-aligned).**
- No aux codeword or gadget.
- W1 contains masks of per-round degrees `(3,…,3,5)` (3k+3 coins) and `c_A, c_B, c_C`.
- Reveal `v_A, v_B, v_C`. Then `M(α) = R + εE(v_A v_B + v_C)` is determined and can be a public-target linear claim.
- Linear claims: `v_M = ⟨r_M^pub,x⟩ + ⟨r_M^w,w⟩ + c_M α_k(α_k+1)`.
- ZK is perfect if `α_k ∈ F∖{0,1}`, else ζ ≤ 2/|F|.
- Needs A9 (degree-vector mask algebra). One fewer oracle round, larger last-round degree (soundness 5/|F|).

**S1 (succinct; not recommended for the first capstone).**
- Replace the full-response terminal by Zook Thm 8.1's shape: an interleaved code with the 6.3 fold sumcheck carrying **suffix masks** (degree 2, so ℓ ≥ 3 is respected: 2k'+1 coins, committed in a C_zk oracle before ε'), followed by Lemma 7.3 on the folded code.
- ZK: Lemma 6.4 is replaced by A1/A2 with D=2. Lemma 7.3 is unchanged. Claim 3.23's query accounting covers every column read.
- RBR: Lemma 6.5 must be re-derived (U5).
- Dia25 Thm 4.3 is a known char-2 ZK multilinear PCS, but its simulator receives the opened value. It fits only after a masked second sumcheck whose opened value is simulatable. Not analysed further.
- Code switching (Zook 9.x): Lemma 9.8 is characteristic-free. It inherits char ≠ 2 only through 6.2; deferred.

### 5.7 Soundness-side notes caused by the ZK design (NOT verified here; producers named)

- The mask is committed in W1 before τ and ε, and `µ̃` before ε. The mask-combination error is ≤ 1/(|F|−1) (R06).
- The sumcheck on `Q` has degree 3 per round (R03/R06; ArkLib A11–A16 applies to a fixed polynomial). Compression is covered by R05.
- Gadget λ: ≤ 2/(|F|−1). Batch η: ≤ 2/(|F|−1) (R07/R08).
- If `E = 0` the L3 claim reduces to the mask claim. The sumcheck argument still binds `R = Q(α)`, so this needs no extra error term. The argument must be written out in R07/S03.
- Terminal: Zook Lemma 7.4 errors `(ε_mca(C)+ε_mca(C_zk^{≡n}) + |Λ||Λ|/|F|, (1−δ)^t)`, or ArkLib ToyProblem A28–A30 for one code. Two codewords need interleaving (A27) or two parallel instances (C03–C07).

---

## 6. Dependency map: ZK claims → tasks

| ZK claim (B0) | Lean producer task(s) | Reused local/library facts | New work |
|---|---|---|---|
| Z1 sumcheck transcript uniform, challenge-free bijection | **M01**, R03, R05, M04 | `Mask.observation_bijective`, `translated_bijective`, `compressed_round`, `Mask2.terminal_suffix`, `MaskAlgebra.decompress_*` | A1 partial-sum link; A2 transcript = translation |
| Z2 `(T,U)` uniform | **M04**, R07 | `PadPrivacy.prob_bijective` | gadget identity (R07) |
| Z3 queried cells of W1, W2 uniform jointly | **C08**, C00, M05 | `highPadding_uniform` or `NovelPadPrivacy.highPad_uniform` / `affine_highPad_uniform`; `NovelPadQueries.raw_queries_source_independent` | A4: actual domain; two codewords; shared positions |
| Z4 responses uniform; µ', G-answers determined | **M05**, C09, R07 | `prob_joint_mask`, `triangularMask`; encoder linearity | A5: Lemma 7.3 with two codewords and one aggregate |
| Z5 whole view = Φ(ρ, uniform Y); average over ρ | **M00**, M02, M03, M06 (may reduce to one triangular lemma), **M07**, **M08** | `prob_joint_mask`, `prob_adaptive_joint_mask`, `prob_product` (make public) | A6 n-block lemma; A7 View projection and finite simulator coins |
| Privacy budget ζ = 0 | V02, V03 | – | nonnegativity is trivial |
| Supporting (not ZK) | P00 coins, P01 non-adaptive Query verifier, I03 cell flattening, V01 query bound (t per codeword + full reads) | – | – |

M00 can start now (generic, no protocol dependency). M01's Lean core for cubic masks exists already; only A1/A2 remain.

---

## 7. Implications for G03 (freeze) and G04 (extractor)

**G03 must freeze (if B0 is adopted):**
1. The exact mask polynomial: suffix-selector, normalized (`s_j(0)=0`, one global tail), D = 3, 3k+1 coins in W1's message, k ≥ 1.
2. The message order in §5.2. In particular: masks committed before τ and ε; µ̃ before ε; W2 after α_k and before λ; blinders and the single aggregate before γ; full responses before the queries.
3. Compressed round format `(c0, c2, c3)` with verifier-derived `c1`.
4. A list of values that must never be revealed or opened: `M(α)`, `a, b, c`, `π, σ`, any individual `s_j(α_j)`, and any extra cell of W1/W2 beyond the terminal query set.
5. Code basis and domain satisfying the pad-surjectivity condition (§5.1), pad counts `κ_i ≥ t`, and the query sampling law. With replacement is fine for ZK; repeats are handled by distinct-position answers.
6. Challenge domains: `ε, λ, η` (and optionally γ) in `F^×` for soundness; τ and α in F. ZK needs no exclusions in B0. A0 needs `α_k ∈ F∖{0,1}` or ζ = 2/|F|.
7. The exact batched claim vectors `σ1, σ2, µ` (§5.2).
8. A non-adaptive verifier read program, which simplifies M07.
9. Whether the terminal uses unique decoding or list decoding (C02). This interacts with G04.

**G04 interplay:**
- The witness sits in the **first** oracle W1, before any challenge, as a message block of an RS-type code. A contract extractor `E(x, proof strings, coins)` can therefore decode W1 and project out w (masks and pads are discarded) without challenges. ZK adds no extractor-access requirement.
- **Conflict risk.** If G03 picks a list-decoding radius (Johnson/MCA list regime, as Zook does), the RBR selection of the list element in Zook/ArkLib uses verifier challenges (OOD/zero-evaders, transcript). The contract's E cannot see challenges, so a challenge-free selection rule is needed. Example: among the decoded candidates, output one whose w-part satisfies the original relation. Whether that is acceptable is for G04/I04 to decide.
- ArkLib Spartan's extractor reads an **ideal** witness oracle. In B0 the witness is code-encoded with pads, so extraction goes through C07 (decoding arbitrary words). This is independent of ZK but changes which ArkLib certificates transfer.

---

## 8. UNRESOLVED CLAIMS

- **U1 — Nov 16 Zook revision not inspected.** It is unknown whether the revision removed `char(F) ≠ 2` or fixed §2.5(a)–(c). **Action:** a human downloads `https://eprint.iacr.org/2026/391.pdf` and the versions page, then stores them with sha256 under `evidence/G01/zook-paper/`. B0 does not depend on it.
- **U2 — No inspected source proves HVZK for a small-mask sumcheck in characteristic 2, or for B0 as a whole.** The B0 perfect-HVZK claim (§5.5) has a paper sketch and computational checks, but it is **not a known theorem**. It stands or falls with obligations A1–A7.
- **U3 — The suffix-mask partial-sum identity (§2.3) is checked only numerically** (GF(2^8), k ≤ 4, D ∈ {1,2,3,5}). It is not proved in Lean or on paper beyond the derivation given here.
- **U4 — Feb-25 Zook text discrepancies** (ℓzk ≥ 2 versus degree-2 rounds; `0 ∈ L` in Lemma 9.5; the `2·ξ̄` coefficient) are unresolved for that text. They matter only if A0 or S1 import Zook statements verbatim.
- **U5 — RBR knowledge soundness of B0's ZK-modified stages** (committed mask, gadget, batched hidden claims, two-codeword terminal) is not established here; it is outside G02 (§5.7). If S1 is chosen, Zook Lemma 6.5 must be re-derived for suffix masks.
- **U6 — Contract-extractor compatibility** with any list-decoding radius chosen in G03 (G04/I04).

---

## 9. ADAPTATION OBLIGATIONS (each has a verified sketch; none is assumed)

| ID | Precise statement | Basis | Producer |
|---|---|---|---|
| **A1** | For k ≥ 1 and every challenge vector γ, the compressed transcript of the suffix-selector mask M (coins `F^{3k+1}`) is `observe(m, tail)`. That is: `Σ_{x∈{0,1}^k} M(x) = Σ_e m_{1,e}`, and the compressed hypercube partial-sum polynomial of round j equals `compress(maskRound(s_j, R_{j−1}, s_{j+1}(1) or tail))`. | §2.3 derivation; E2 brute force; Lean has `compressed_round`, `observation_bijective` | M01 (+R03) |
| **A2** | For fixed (w, ρ), the compressed transcript of `Q = εP + M` equals `ε·compress(P-rounds) + observe(m,tail)`. With A1 and `translated_bijective`, it is uniform on `F^{3k+1}`. | linearity; C2/C4 checks | M01, M04 |
| **A3** | `(T,U) = (ρ1,ρ2) + λ(a,b)` is uniform for every (a, b, λ). Honest identity `TU = π + λσ + λ²ab`. L3 is equivalent to the final sumcheck relation for honest aux. | algebra; C1 | M04, R07 |
| **A4** | For the frozen code (C00), the pad-evaluation map at any ≤ κ distinct domain points is surjective; for two codewords with independent pads, the joint queried-cell vector is uniform given the messages, with repeated raw positions consistent. | `highPadding_uniform` / `highPad_uniform` / `raw_queries_source_independent`; Dia25 Lemma 4.4; Aurora §7.1 | C08 |
| **A5** | Zook Lemma 7.3 adapted to two committed codewords, one aggregate `µ'`, per-codeword query sets, and a public target µ that is itself a simulated value: `u_i` is uniform and `µ'`, `G_i[S_i]` are determined. | Zook Lemma 7.3 (characteristic-free), Aurora Thm 5.7 ZK proof, Dia25 Thm 4.3 hybrid argument | M05, C09 |
| **A6** | Generic n-block triangular uniformity: if `Y_i = f_i(c_i) + h_i(c_{<i})` with each `f_i` a surjective additive map (which may depend on the fixed ρ), then Y is uniform for uniform c. Uniform ρ independent of c lets the probability be averaged. | iterate `prob_joint_mask`; expose `prob_product` | M00 (generic), M06 |
| **A7** | The contract view (`Review.View`: x, ρ, QueryAnswers on read cells only) equals `Φ(x, ρ, Y)` for the honest execution. The simulator has finite nonempty coins (challenge sequence × F-blocks × random functions on L1, L2) and outputs `Φ` on its own Y. Hence `ZeroKnowledge R (fun _ => 0)`. | C4 check | M02, M03, M07, M08 |
| **A8** | Admissibility: k ≥ 1 (row padding to ≥ 2), κ_i ≥ t, domain condition, `|L_i| ≥ |msg_i| + κ_i` plus rate. | – | F03, F04, C00 |
| **A9** *(A0/S1 only)* | Generalize `Bizook.Mask.Data`, `observe` and `recover` to a per-round degree vector `(D_j)`, giving a bijection on `F^{1+ΣD_j}`. For A0 also: `c ↦ c·α_k(α_k+1)` is bijective iff `α_k ∉ {0,1}`. | E2 (D up to 5), C3 | M01 |
| **A10** *(S1 only)* | Zook Lemma 6.4 restated with suffix masks (D=2) for the fold sumcheck; Claim 3.23 accounting for every column read; Lemma 6.5 RBR re-derived. | §2.3, Zook §6 | (new child tasks under M01/R06/C03) |

Explicitly **not** claimed:
- ZK from ordinary sumcheck;
- ZK from marginal uniformity of any single message;
- malicious-verifier ZK, Fiat–Shamir/Merkle hiding, or multi-session privacy;
- any statement from the unseen Nov 16 Zook revision.

---

## 10. COMPLETION TEMPLATE

**Task ID and status:** G02 — **needs-resolution.** The research deliverable is complete and construction B0 is recommended. The gate stays open on U1 (Nov 16 Zook text unobtainable) and U2 (B0's ZK rests on A1–A7, which have verified sketches and numerical checks but no published theorem). The coordinator should decide whether to accept B0 as the G03 baseline with A1–A7 registered as producer obligations.

**Files changed and intended eventual repository:** these are evidence only and stay in this repo. No `.lean`, `tasks.json`, lakefile or manifest edits.
- `evidence/G02/PLAN.md`
- `evidence/G02/SOURCES_FETCHED.txt`
- `evidence/G02/fetch/wayback/zook-391-wayback-20260226163803.pdf` (CC BY)
- `evidence/G02/checks/{gf.py, mask_checks.py, mask_checks.out, b0_protocol_check.py, b0_protocol_check.out}`

**Exact theorem names and complete types/hypotheses:** none. G02 is not a proof task. Proposed targets: §5.5 (M08 claim) and §9 (A1–A10).

**Existing theorems reused, source commit and license/provenance if ported:** nothing ported.
- Local Lean, cited only: `PadPrivacy.{prob_bijective, prob_surjective_addHom, prob_masked_surjective, prob_joint_mask, prob_adaptive_joint_mask, highPadding_uniform}`, `Mask.Proofs.{compressed_round, recover_observe, observe_recover, observation_bijective, translated_bijective}`, `Mask.Proofs2.terminal_suffix`, `MaskAlgebra.{decompress_consistent, decompress_compress, maskRound_*}`, `NovelPadPrivacy.{highPad_uniform, affine_highPad_uniform}`, `NovelPadQueries.raw_queries_source_independent`.
- Papers: Zook (CC BY) Lemma 7.3, Thm 4.5, Lemma 9.3, Lemma 9.8, Prop 3.19; BCL22 Lemma 4.17; Aurora Thm 5.7 / 7.4 / 9.2; Dia25 Thm 4.3 / Lemma 4.4.

**Proof outline:** Zook's `char ≠ 2` comes only from sum-of-univariates masks (factor 2^{k−j}) and, in Thm 11.3, a factor-2 value claim. Replace the masks by challenge-free bijective suffix-selector masks. Hide the evaluation claims with a product gadget, or coefficient-1 inner masks. Prove the terminal with full-length blinders. The whole B0 view is then a witness-free function of a block-triangular, hence uniform, image of the prover coins, which gives perfect joint HVZK.

**Validation commands and results:**
- `python3 -I evidence/G02/checks/mask_checks.py`:
  - E1: rank deficiency in GF(2^8); full rank in GF(257).
  - E2: all identities True; rank = Dk+1; challenge-independent.
  - E3: suffix masks uniform and identical over GF(4) and GF(3); Zook masks over GF(4) give *different* distributions (counterexample); GF(5) identical.
- `python3 -I evidence/G02/checks/b0_protocol_check.py`:
  - C1 60/60, C2 60/60 plus inverse 60/60, C4 60/60, N1 ≥19/20 for each block, C3 True, True, degrees [3, 5].
- Text reproducibility: the `pdftotext -layout` output of the Wayback PDF is byte-identical to the G01 extract.

**Transitive `#print axioms` results:** N/A (no Lean produced).

**Remaining assumptions, with producer task IDs:**
- A1 → M01/R03
- A2 → M01/M04
- A3 → M04/R07
- A4 → C08/C00
- A5 → M05/C09
- A6 → M00/M06
- A7 → M02/M03/M07/M08
- A8 → F03/F04/C00
- A9 (A0/S1) → M01
- A10 (S1) → new children
- U1 → human download
- U5 → R/S/C series
- U6 → G04/I04

**Source/model discrepancy or counterexample:**
- Explicit counterexample: Zook Lemma 6.4's conclusion fails in characteristic 2 (E1 ranks; E3 GF(4) distributions differ).
- Feb-25 text issues §2.5(a) ℓzk ≥ 2 versus degree-2 rounds, (b) `0 ∈ L` in Lemma 9.5's encoding, (c) the `2·ξ̄` coefficient in Thm 11.3.
- Libra's ZK sumcheck has the same characteristic-2 failure (prime-field statement).

**Suggested imports for coordinator and newly enabled cards:**
- G03 can proceed with B0 (or A0) as the candidate.
- M00 is independent and can start now.
- After G06: M01 (A1/A2 on top of the existing `Bizook.Proofs.Mask`/`Mask2`), C08 (on `NovelPadPrivacy`/`NovelPadQueries` or `PadPrivacy.highPadding_uniform`, depending on C00's basis).
- Register A1–A7 as named child obligations before releasing M04, M05 and M07.
