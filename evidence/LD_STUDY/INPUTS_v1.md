# LD_STUDY — inputs and assumptions (self-contained, for an independent re-computation)

Everything `ld_study.py` uses is stated here. A second worker should be able to re-derive every number from this file
and the cited sources alone, without reading the script. Section letters match the script. "q" is the size of the
challenge field; "N" the circuit size `p + q_w` with `p = 64` public inputs; all logs are base 2.

## A. Baseline U: SPEC v3.4 profile rule (evidence/G03/SPEC.md §2.2, §8.3, §13.1; generator g03_params.sm_profile 'dpmu')

Field GF(2^128). `ℓ = ⌈log2 N⌉`, `N1 = (N − 64) + 3ℓ + 1`, `m0 = 16` (`μ0 = 4`), `T_max = 512`.

- Level 0: `B0` = largest power of two `≤ ⌈N1/16⌉`; `C0 = ⌈max(0, N1 − 16·B0)/16⌉`; `n0 = 2^⌈log2(4·B0)⌉` (SM-R).
- κ fixed point at every code: start `κ = 1`; `K = msg + κ`; `n` from the rate rule; radius `e = ⌊(n − K)/2⌋`
  (relUDR, `δ = e/n`); `t` = least `t ≥ 1` with `(1 − e/n)^t ≤ 2^−λ` (exact: `(n−e)^t · 2^λ ≤ n^t`); stop if `t ≤ κ`,
  else `κ := t`. No shape if `n ≤ K` or `e = 0`. Level 0 also needs `κ0 ≤ B0`.
- Levels `s ≥ 1` while `K_{s−1} > 512`: the largest `μ_s ∈ {4,3,2,1}` with `2^{μ_s} | B_{s−1}`, `B_s = B_{s−1}/2^{μ_s}`,
  `C_s = ⌈(K_{s−1} − B_{s−1})/2^{μ_s}⌉`, `msg = B_s + C_s`, `n_s = 2^⌈log2(4·K_s)⌉`, and `κ_s ≤ B_s`.
- W2: `K2 = κ2 + 4 + 2Σμ_s`, `n2 = 2^⌈log2(4·K2)⌉`, relUDR radius, κ2 fixed point as above.
- Ledger (profile column, per round, over `q = 2^128`): τ `ℓ/q`; ε `1/q`; α_j `3/q` (ℓ rounds); λ `2/q`; η `2/q`;
  fold `(s,j)`, `j = 1..μ_s`: `(f·n_s + 2)/q` with `f = 1` (factor 1) or `f = m_s/2^j` (G-4 column union);
  switch `s < S−1`: `(1 − δ_s)^{t_s} + 1/q`; γ: `(n_{S−1} + n2 + 1)/q`; terminal `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})`.
- `λ_q` = least in `[101, 129]` with the column-union total `≤ 2^−100` (hence both ledgers). (The script searches
  `[100, 129]`; `λ_q = 100` never qualifies, so the result is identical.)

Must reproduce (SPEC v3.4 §13.1, exact): levels `(μ, m, B, κ, C, K, d, rad, t)` and W2 `(κ2, K2, d2, rad2, t2)`:

| N | λ_q | levels | W2 | reads | Σκ·2^100 f1 / cu (upper 10^-6 bracket) |
|---|---|---|---|---|---|
| 2^16 | 101 | (4,16,4096,152,0,4248,14,6068,152), (4,16,256,137,10,403,11,822,137) | (131,151,10,436,127) | 5,637 | 0.742442 / 0.743198 |
| 2^20 | 102 | (4,16,65536,151,0,65687,18,98228,151), (4,16,4096,124,10,4230,15,14269,124), (4,16,256,138,9,403,11,822,138) | (147,175,10,424,133) | 7,678 | 0.639556 / 0.651725 |
| 2^24 | 103 | (4,16,1048576,152,1,1048729,22,1572787,152), (4,16,65536,125,10,65671,19,229308,125), (4,16,4096,125,9,4230,15,14269,125), (4,16,256,140,9,405,11,821,140) | (132,168,10,428,132) | 9,757 | 0.502036 / 0.696823 |

## B. Bounds used, with exact statements and hypothesis checks

Notation: code `RS[F, L, K]` = evaluations on `L` (|L| = n) of polynomials of degree `< K`; `D = K − 1`;
radius `e` positions (`δ = e/n`); agreement `A = n − e`; `ρ₋ = D/n`; `η = 1 − √ρ₋ − δ`.

**B.1 Johnson-range MCA (USED; kernel-checked).** ArkLib `CodingTheory.rs_mcaError_le_johnsonExceptionCount`
(`ArkLib/Data/CodingTheory/ProximityGap/CapacityBounds.lean:192`, ArkLib `51a35e41`; axioms `propext,
Classical.choice, Quot.sound`; audit in `axiom_audit.out`):
for any `Fintype ι`, field `F` with `Fintype F`, `SampleableType F`, `domain : ι ↪ F`, `1 < k < |ι|`, real `η > 0`,
`mcaError(AffineLineGenerator F, ReedSolomon.code domain k, 1 − (√((k−1)/n) + η)) ≤
min 1 (E0(n, k−1, ⌈(√ρ₋+η)n⌉, η) / |F|)`, where (`FiniteBounds.lean:66–114`)

```
m  = max(⌈√ρ₋/(2η)⌉, 3),  t = m + 1/2
μ  = ⌈t/√ρ₋⌉ − 1,   h = ⌈t²/(3ρ₋)⌉ − 1,   θ = (n − D)/(A − D)        (natural subtraction)
E0 = (2μ − 1)·h + θ·(h + μ + 4·D·μ·h) + (n − D − 1)·μ
```

Hypothesis check: no characteristic, field-size or domain-shape hypothesis (the module docstring of
`MutualCorrelatedAgreement/Johnson/Probability.lean` states "No characteristic hypothesis is needed"); `domain` is any
embedding, so the affine domains `β_d + span(β_0..β_{d−1})` qualify; Bizook's novel-basis code equals
`ReedSolomon.code L K` (C01, discharged per SPEC v3.4 §19.1 O2); `k = K` padded dimension. For L2 the theorem is
applied with `F :=` the extension field (the level-0 words have base-field entries, the domain lies in the base field).

Exact evaluation used by the script (all integers; `A = n − e`, so `⌈(1−δ)n⌉ = A` exactly):
- `m`: least integer `c ≥ 0` with `4c²A² ≥ (2c+1)²·D·n` (this is `c ≥ √ρ₋/(2η)` squared), then `max(c, 3)`.
- `μ + 1`: least integer `c` with `(2m+1)²·n ≤ 4c²·D`.
- `h + 1 = ⌈(2m+1)²·n / (12·D)⌉`.
- `E0` is non-decreasing in `e` (m, θ non-decreasing; all terms non-negative), so the largest radius meeting an
  allocation is found by bisection.

**B.2 Interleaving (USED; kernel-checked).** ArkLib `ProximityGap.mcaError_interleaved_eq (C) (t) (δ) : 0 < t →
mcaError Line (C^⋈t) δ = mcaError Line C δ` — any radius. So a fold of an `m'`-column word costs the base-code MCA
error (policy `f1`). Policy `cu` multiplies the MCA part of fold row `j` by `m_s/2^j` (SPEC G-4 fallback).

**B.3 Unique-decoding MCA (USED for UD codes; kernel-checked).** ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR :
0 < δ → δ ≤ relUDR → mcaError ≤ n/|F|`.

**B.4 List size (USED; kernel-checked).** ArkLib `Code.finset_card_le_pairwiseJohnson`
(`JohnsonBound/Pairwise.lean:43`): for any code `C ⊆ alphabet^ι` (any alphabet) whose distinct codewords agree on
`≤ D` coordinates, if `|ι|·D < A²` then every family of codewords each agreeing with a received word on `≥ A`
coordinates has size `≤ ⌊n(A − D)/(A² − nD)⌋`. Distinct `m`-interleaved RS codewords agree on `≤ K − 1` rows, so with
`D = K − 1`, `A = n − e`: `L(n, K, e) = ⌊n(A − D)/(A² − nD)⌋` bounds every list used (any interleaving width).
The condition `nD < A²` is exactly `η > 0` (B.1).

**B.5 Out-of-domain samples (USED; paper).** Zook ePrint 2026/391, Feb 25 2026 text (local copy, sha256 `6a2092b7…`):
- Lemma 9.1: for a zero-evader with error `ε_zero`, `Pr[∃ u ≠ v ∈ Λ(C,f,δ): ze(ρ)·u = ze(ρ)·v] ≤ |Λ(C,δ)|²/2 · ε_zero`.
- Lemma 9.3: a zero-evader `ze: D → F^{t×ℓ}` with error ε gives `ze′ = [ze, M]` (`M ∈ F^{t×r}` uniform with spanning
  columns, `r ≥ t`) with error `max{ε, 1/(|F|^t − 1)}` that is `(r, 0)`-private.
- Lemma 9.9 (code-switch RBR errors): OOD `(|Λ(C′,δ′)|·|Λ(C_zk,δ_zk)|)²/2 · ε_ood`; in-domain queries `(1−δ)^t`;
  combination randomness `|Λ(C′,δ′)|·|Λ(C_zk^{≡n+1},δ_zk)|·ε_zero`.
- Theorem 9.10 (fold rounds): `ε_mca(C^{≡2^{k−j}}, δ) + ℓ_zk·|Λ(C^{≡2^{k−j+1}}, δ)|·|Λ(C_zk^{≡n+k}, δ_zk)|/|F|`.
- Characteristic: Lemmas 9.1, 9.3 and 9.9 carry no characteristic hypothesis (proofs are union bounds and linear
  algebra over any field). Theorem 9.10's ZK clause states `char(F) ≠ 2`, inherited from Theorem 6.2's
  sum-of-univariates masks, which Bizook does not use. This confirms `evidence/G02/PLAN.md` §2.2.
- OOD design assumed: one OOD sample = one uniform point `x ∈ F`; the prover answers the evaluation of every column
  polynomial at `x` (`m` answers for an `m`-column oracle). Zero-evader error per sample `(K − 1)/q` (a nonzero
  polynomial of degree `≤ K − 1` has `≤ K − 1` roots); with `t_ood` independent samples `((K − 1)/q)^{t_ood}`. Private
  randomness: `r = m·t_ood` uniform cells per OOD-carrying oracle (Lemma 9.3 with `t = m·t_ood` rows), placed in `msg1`
  for `W1` and in `W2` for levels `s ≥ 1` and for `W2` itself.

**B.6 Query terms (USED).** `(1 − δ)^t` for `t` uniform queries with replacement (I01 `card_queries_le`; Zook Lemma 9.9
item 2), at the switches and the terminal. With an OOD round before the queries, the OOD-consistent list element is
unique (or the OOD collision event is charged), so no list factor (Zook Lemma 9.9 proof, item 2).

**B.7 Bounds checked but not used for the verdict** (comparison only, PART 2):
- BCIKS20 (ePrint 2020/654, version dated 2021-07-03) Thm 5.1, correlated agreement (CA) only: if
  `|S| > (1 + 1/(2m))^7 m^7 /(3ρ^{3/2}) · n² = (m+½)^7 n²/(3ρ^{3/2})` then CA, for `δ ≤ 1 − √ρ − √ρ/(2m)`, `m ≥ 3`,
  `ρ = (k+1)/n` (k = degree bound), any `D ⊆ F_q`, any characteristic (Hasse derivatives, App. B.1; inseparable factors,
  App. C). Remark 1.2: the challenge may come from an extension field (`q` → `q′`).
- BCHKS25 (ePrint 2025/2055, text dated Nov 6 2025; Toronto copy Nov 11 2025) Thm 1.5 (CA): threshold
  `[2(m+½)^5 + 3(m+½)γρ]/(3ρ^{3/2})·n + (m+½)/√ρ`, `ρ = k/n` (k = degree bound), `m = max(⌈√ρ/(2η)⌉, 3)`;
  Thm 4.6 (list = mutual CA): same expression times M with `m = max(⌈√ρ/η⌉, 3)`; its proof is a sketch "for simplicity
  … the separable case", attributed to an unpublished note [Hab25] ("personal communication"). ArkLib
  `CodingTheory.rs_mcaError_le_in_johnson_range` proves Thm 4.6's printed constant (M = 1) via B.1.
- BCGM25 (ePrint 2025/2051, May 19 2026 revision; §9 identical in the Feb 6 2026 revision) Thm 9.2 / Lemma 9.3: MCA for
  every polynomial generator, `ε = Σ_i (m+½)^7 d_i n²/(3ρ^{3/2}|F|)` for `γ ≤ 1 − (1 + 1/(2m))√ρ`, `ρ = K/n`, `m ≥ 3`; proof
  follows BCIKS20 incl. the `p = char F` decomposition. Lemma 10.1: interleaving costs a factor `k` (weaker than B.2).

## C. Prover cost proxy (stated model; a proxy, not a measurement)

`proxy = Σ_oracles (committed symbols) × (½⌈log2 K⌉) × butterfly(e)`, oracles `O_0..O_{S−1}` (`m_s·n_s` symbols, `K_s`),
`W2` and `G2` (`n2`, `K2`), `G_a` (`n_{S−1}`, `N_S = K_{S−1}`); `e` = bits of the symbol field (level 0 in L2: base
field; everything else: challenge field). `½⌈log2 K⌉` butterflies per symbol is the LCH14 additive FFT
(B01 P-enc, `Enc(n,K) ≤ (n/2)⌈log2 K⌉ M`). `butterfly(e) = M(e) + 2e` bit operations,
`M(e) = e² + (e−1)² + 4(e−1) + 24` (schoolbook carry-less product + pentanomial reduction; `M(128) = 33,045` = B01 §2.4).
Sensitivities reported, not used for the verdict: no `log K` factor; Karatsuba `M(e) = M(128)(e/128)^{log2 3}`;
CLMUL count `⌈e/64⌉²`; "full-B01": B01 v1.2 §5.2's whole online prover count (nnz terms dropped), with W1's encoding
at the level-0 symbol field and every other term at the challenge field.

## D. The list-decoding model of Bizook (the configurations)

**D.1 Parameters.** Challenge field `2^eF`; level-0 symbol field `2^e0` (L2 only `e0 < eF`); regimes: level 0, levels
`≥ 1` (`LD`, `UD`, or "LD iff `B_s + C_s ≤ 2^T`"), aux word `W2`/`G2` (UD/LD); rate `1/r` with `r ∈ {2,4,8}` separately
for level 0 (SM-R: `n0 = 2^⌈log2(r0·B0)⌉`), levels `≥ 1` (`n = 2^⌈log2(r1·K)⌉`) and aux (`n2 = 2^⌈log2(ra·K2)⌉`);
OOD samples `t_ood`. Everything else as in A (dpmu, SM-R, κ = t, `T_max = 512`).

**D.2 Radius.** UD codes: `e = ⌊(n−K)/2⌋`. LD codes: `β = 'min'` → `e = ⌊(n−K)/2⌋ + 1`; `β = 'max'` → the largest
`e` with `(n − e)² > n(K − 1)`; integer `β` → the largest `e` in that range with `E0(n,K,e) ≤ 2^{eF − β}`
(none → no shape). Grid `β ∈ {min, 101..112, 114, 116, 118, 120, 124, 128, 136, 144, 160, 176, max}`.
Extra private OOD cells: `N1 += 16·t_ood` if level 0 is LD; `K2 += Σ_{s≥1, LD} m_s·t_ood + [W2 LD]·t_ood`.

**D.3 Ledger (per round; `L_s = L(n_s, K_s, e_s)` for LD codes, 1 for UD; `L2` for W2; `ε_s` = B.1 for LD, B.3 for UD):**

| round | term |
|---|---|
| τ, ε, α_j, λ | `ℓ/q`, `1/q`, `3/q` each, `2/q` (unchanged; OOD-pinned unique elements) |
| η | `(2 + [W1 LD or W2 LD])·L_0·L2/q` (OOD constraints batched at η) |
| OOD W1 (if LD) | `L_0²/2 · ((K_0−1)/q)^{t_ood}` |
| OOD W2 (if LD) | `L2²/2 · ((K2−1)/q)^{t_ood}` |
| fold `(s,j)` | `f·ε_s + (2 + [level s LD])·L_s·L2/q` (`f` per policy, B.2) |
| OOD O_{s+1} (if LD) | `(L_{s+1}·L2)²/2 · ((K_{s+1}−1)/q)^{t_ood}` |
| switch `s < S−1` | `(1 − δ_s)^{t_s} + L_{s+1}·L2/q` |
| γ | `ε_{S−1} + ε_2 + L_{S−1}·L2/q` |
| terminal | `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})` |

With every code UD and `t_ood = 0` this is exactly A's ledger. `λ_q` = least in `[100, 150]` with total `≤ 2^−100`
under the policy (`f1` or `cu`).

**D.4 Status of this ledger.** Each term is an instance of a named theorem (B.1–B.6). Their *composition* into a
round-by-round knowledge-soundness proof for list-decoding Bizook (state function with OOD-pinned list elements, OOD
batching into the running claim, extractor) is not proved anywhere; it follows the shape of Zook Lemma 9.9 /
Theorem 9.10 and is listed as new mathematics in RESULT.md.

## E. Proof size and reads (estimate, stated as such)

`bytes = Σ_s t_s·(m_s·sb_s + 32·d_s) + t_{S−1}·(sb + 32·d_{S−1}) [G_a] + 2·t2·(sb + 32·d2) [W2, G2] + explicit·sb`,
`sb_s` = symbol bytes of level `s` (level 0 in L2: base field), `sb` = challenge-field bytes, `d = log2 n`, one leaf per
queried row, one authentication path of `d` nodes per opened leaf, no cap, no deduplication; worst case all queried
positions distinct. `explicit = 3ℓ + 3 + 2Σμ + 1 + N_S + K2 + (OOD answers: m_s·t_ood per LD oracle + t_ood for W2)`.
`reads = Σ_s m_s t_s + t_{S−1} + 2·t2 + explicit` (= SPEC readBound for U). Salts (SPEC §17) are excluded from the rule;
a "+16 B salt per opened leaf" sensitivity is printed.

## F. Decision procedure (BRIEF §2 as amended)

A configuration = (family, fields, regimes, rates, `t_ood`); `β` and `λ_q` are re-chosen per size. Ratios are against
U at the same `N`. YES iff some L1/L2/L3 configuration has, at `N = 2^20`, a feasible point (total `≤ 2^−100`) with
proof `≤ 1.00`, proxy `≤ 1.00` and `min(proof, proxy) ≤ 0.75`, and has feasible points with proof `≤ 1.00` and proxy
`≤ 1.00` at `2^16` and at `2^24`. Evaluated under both ledger policies. Controls Urate (UD at other rates) and U2 (UD
with base-field level-0 symbols) are evaluated the same way to attribute any gain to list decoding or not.
