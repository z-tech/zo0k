# LD_STUDY — sources obtained, read and verified (2026-11-21)

Fetched copies were stored only in the session scratchpad (licences vary); this file pins them by hash. Every ePrint
copy came from the Internet Archive (`id_` raw capture) because `eprint.iacr.org` answers HTTP 403 (Cloudflare
challenge) to non-browser clients, as G02 recorded. The Archive's CDX digest (base-32 SHA-1 of the captured bytes) was
recomputed locally and matches in every case, so the bytes are the bytes the origin served at capture time.

| # | source | URL fetched | capture | sha256 | sha1 (b32) = CDX digest | text |
|---|---|---|---|---|---|---|
| S1 | BCIKS20, Ben-Sasson–Carmon–Ishai–Kopparty–Saraf, *Proximity Gaps for Reed–Solomon Codes*, ePrint 2020/654 (title-page date July 3, 2021; 61 pp.) | `http://web.archive.org/web/20260418093949id_/https://eprint.iacr.org/2020/654.pdf` | 2026-04-18 (all 2025–26 captures share this digest) | `a66a5d0d43e53b6a1cb83cbe87ee86e9c8f5c65562c85b22fef1396603ffe47f` | `SFHDQTIQLYCJ47BXOIYV5CUQO7AC2IPS` | `pdftotext -layout` |
| S2 | BCGM25, Bordage–Chiesa–Guan–Manzur, *All Polynomial Generators Preserve Distance with Mutual Correlated Agreement*, ePrint 2025/2051, revision dated May 19, 2026 (58 pp.) | `http://web.archive.org/web/20260915125246id_/https://eprint.iacr.org/2025/2051.pdf` | 2026-09-15 | `23519c2d5d6541ee53e635b10c22d5f5964301b79a853d9394da267062e520a6` | `OAXK75SUG2YHXETFNILRT3EF66FDSMZG` | same |
| S2′ | same, earlier revision dated Feb 6, 2026 (§9 statement identical to S2, checked by diff) | `…/web/20260430082522id_/https://eprint.iacr.org/2025/2051.pdf` | 2026-04-30 | `2bf96b4108d79e6125c26c4b7458b88a200e22f3554f5d9832c60d9fd5377f47` | `3ZLN73EYEZXMYSDI3PPGC7UV6GBVV2KO` | same |
| S3 | BCHKS25, Ben-Sasson–Carmon–Haböck–Kopparty–Saraf, *On Proximity Gaps for Reed–Solomon Codes* (PDF metadata title "Improved Proximity Gaps for Reed–Solomon Codes"), ePrint 2025/2055, text dated Nov 6, 2025 (49 pp.) | `http://web.archive.org/web/20260915125246id_/https://eprint.iacr.org/2025/2055.pdf` | 2026-09-15 (one digest across all captures) | `8f6b42e6f75101698f0d7ff6f26d0d8776e27880b386c7932d3f8890c39df572` | `TN5D6EQRZRXFTPPHBPXKBX2XM6OAEWZW` | same |
| S3′ | same paper, author copy dated Nov 11, 2025 (differs from S3 only in the date, one sentence of §1.4.3 and layout; 86 diff lines checked) | `…/web/20260517053057id_/https://www.math.toronto.edu/swastik/rs-proximity-gaps-2025.pdf` | 2026-05-17 | `4added3e55b83c15fcc8a698fb57e137f5bd83e79ea25ce79382817c1ad26a46` | `FW4AJHWFDNOA2KV5UGJ2M7TTF7F5JX7E` | same |
| S4 | Dao–Kominers–Thaler–Zheng, *Counterexamples to Beyond-Johnson Proximity Gaps over Binary Fields*, ECCC TR26-237 (dated Oct 6, 2026; 67 pp.) | `https://eccc.weizmann.ac.il/report/2026/237/download/` (live) and `…/web/20261009083507id_/…` | live 2026-11-21 = archive 2026-10-09 (byte-identical) | `bfaf99fcdb5e5cdb82d3d0273f84374770eefc6ae97bb56d746382e641921d82` | `OYI5R6YI7TL35AOM4DTAV4YXBA5K2JVP` | same |
| S5 | The Proximity Prize, `better.codes` (binary track data embedded in the page) | `https://better.codes/` (live) | 2026-11-21 | `e15e8baddf8b27f52ec95f9ad8180f85f0903ff77240bdda6a321cdd16fa3b0c` | — | HTML → text |
| S5′ | same, archived | `…/web/20261105160943id_/https://better.codes/` | 2026-11-05 | `e649a0a4…` (gzip) | `HRESKOQWSZMGU7WEOPLB6Q4YJG5AIHLR` | same |
| S6 | Zook, Chiesa–Fenzi–Weissenberg, ePrint 2026/391, Feb 25 2026 text (local repo copy) | `evidence/G02/fetch/wayback/zook-391-wayback-20260226163803.pdf` | 2026-02-26 | `6a2092b7bc50e5ea68ec8e679c4b830f2fe260c961dc08ee7582b7e652a46f7c` | `GDS52MMH54KL5X3XSZQA4NEUSTPSPUE4` | regenerated `pdftotext -layout` is byte-identical to `evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt` (sha256 `eec84767…`) |
| S7 | ArkLib at the pinned rev `51a35e417c2ebbace76e4fff746d3f521bf1f812` | `.lake/packages/Arklib` (`git rev-parse HEAD` checked) | — | — | — | Lean sources + built `.olean` |
| S8 | z-lean (package `sumcheck`) at `d6202f1fd5d51d001158313e20a66bc26a0be414` | `.lake/packages/sumcheck` (checked) | — | — | — | Lean sources + built `.olean` |

## What was read in each source and what it establishes

**S1 BCIKS20.** Read §1 (Def 1.1, Thm 1.2, Cor 1.3, Thm 1.4, Remark 1.2, Thms 1.5–1.6), §4 (Thm 4.1), §5 in full (Thm 5.1,
Thm 5.2, Lemma 5.3, Claims 5.4–5.11, Prop 5.5), App. B.1 (Hasse derivatives, footnote 8), App. C (inseparable factors),
App. D (Polishchuk–Spielman, Cramer/Nardi fix), §8 Conjecture 8.4.
- Thm 5.1 (Johnson range, CA): `|S| > (1+1/(2m))^7 m^7/(3ρ^{3/2}) n²` ⇒ correlated agreement, `δ ≤ 1 − √ρ − √ρ/(2m)`,
  `m ≥ 3`; Thm 5.2: `ε_J = ρ²n²/((2η)^7 q)` for `η ≤ √ρ/20`. Evaluation domain: any `D ⊆ F_q` (§4–§5 setup).
  Characteristic: none assumed. The main text treats separable factors "for simplicity"; App. C handles
  inseparable factors (`p = char F_q`, needed in characteristic 2 since `D_Y > 2`); App. B uses Hasse derivatives "to
  avoid complications due to the characteristic". The only "not of characteristic 2" in the paper is an illustrative
  example in the proof overview (§2).
- It is **correlated agreement, not mutual correlated agreement**; the list-decoding fold needs MCA (S2, S3 §4.3, S6 Thm
  9.10). The brief's remembered formula is exactly Thm 5.1's threshold (PART 2 of `ld_study.out` reproduces the brief's
  §6 table to the printed precision).

**S2 BCGM25.** Read §1 (Defs 1–2, Thms 1–2 informal, Tables 1–3), §3.1–3.3 definitions, §9 in full (Def 9.1, Thm 9.2,
Lemma 9.3 + proof), §10.1 (Lemma 10.1).
- Thm 9.2: every polynomial generator has MCA for `RS[F, D, k]` with error `Σ_i (m+½)^7 d_i n²/(3ρ^{3/2}|F|)` for
  `γ ≤ 1 − (1 + 1/(2m))√ρ`, `m ≥ 3`, `ρ = k/n`. The proof decomposes `Q` with `p := char(F)` and follows BCIKS20 incl. its
  inseparable-case treatment; no domain or characteristic restriction. MCA up to Johnson, with the BCIKS20 `n²` size.
- Lemma 10.1: interleaving costs factor `k` (ArkLib's `mcaError_interleaved_eq` gives factor 1 for the line).

**S3 BCHKS25.** Read the abstract, §1.1–1.5, §2 (Thm 1.3, Cor 1.4), §3 in full (Thm 1.5, Lemma 3.1, §3.2 incl. footnote 5),
§4 in full (Thms 4.1–4.3, Cor 4.4, Thm 4.5, Thm 4.6), §5 statement of Thm 1.6, references.
- Thm 1.5 (CA, linear in n) and Thm 4.6 (list/mutual CA, printed `m = max(⌈√ρ/(1−√ρ−γ)⌉, 3)`, twice Thm 1.5's `m`).
  Thm 4.6 is given with a proof sketch restricted to "the separable case" and credited to Haböck's unpublished note
  [Hab25] ("personal communication"). Thm 1.5's proof defers the inseparable case to BCIKS20 App. C. Domain: any `D`.
- Footnote 5 flags "a previously unnoticed minor omission in [BCI+20]" (roots due to the content `C(X,z)`), repaired
  without changing the bound.
- Thm 1.6 (negative): for all `F_q` of characteristic 2 there are RS codes and words where proximity gaps at radius
  `1 − 4λ_τ` need `n^{τ(1−ε)}` exceptions; Cor 1.7: at the Johnson radius (`δ = 15/16`) a near-quadratic count.

**S4 ECCC TR26-237.** Read the abstract, §1 in full (incl. Tables 1–3, §1.2 comparison, §1.3), reference list.
- On binary additive domains, beyond-Johnson proximity gaps fail: superpolynomial exception counts at rate 1/4
  approaching the 50 % Johnson agreement (dense domains, Cor 5.2); `(N−1)(N−2)/6` exceptions at the Johnson threshold at
  rate 1/16 on every additive domain (Thm 4.1); exactly `2N − 2` exceptions at agreement exactly 1/2 at rate 1/4 on every
  proper affine binary domain (Thm 4.7); superpolynomial lists below Johnson. All results are stated as Lean-verified.
- Where the proven range ends for binary fields: at the Johnson radius. The only positive result beyond it valid in
  every characteristic is Jo [33] (ePrint 2026/1432, as described by S4; not obtained): `O(N^6)` exceptions a fixed
  number of positions below Johnson. The beyond-Johnson results [18, 32, 39] need sufficiently large characteristic.
  So every sweep here stops strictly below the Johnson radius.

**S5 better.codes binary track.** The page's embedded data and submission notes (read as data): track
`binary-irs-reduction-threshold-lower`, instance "interleaved Reed–Solomon" over `BF64.Ext3` (`2^192`), base field
`BF64`, additive domain of the first `2^21` polynomial-basis words, interleaving 64, row dimension `2^20` (rate 1/2),
128 repetitions, ArkLib rev `34a834c6`, Lean 4.34.0. The kernel-checked `ProtocolClaim B P Q` requires, at radius
`P/Q`, `certifiedGammaError ≤ 2^−128` and `(1 − P/Q)^128 ≤ 2^{−B/100}`. Baseline 53.00 bits at radius 1/4 (unique
decoding); current best 64.00 bits at radius `78622925/268435456 ≈ 0.2928932` — just inside the rate-1/2 Johnson radius
`1 − 2^{−1/2} ≈ 0.2928932`. The upper (attack) track's current ceiling is 116.13 bits at an unsafe radius far beyond
Johnson. Sanity check on constants: a binary interleaved RS instance with a 2^192 challenge field and `n = 2^21` is
kernel-certified at error `≤ 2^−128` essentially up to the Johnson radius, consistent with B.1's linear-in-`n` exception
counts (PART 2) and inconsistent with any `n²`-type bound being necessary.

**S6 Zook (Feb 25 text).** Read §9 in full: Lemma 9.1 + proof, Def 9.2, Lemma 9.3 + proof, Def 9.4, Lemma 9.5 + proof,
Thm 9.6, Construction 9.7, Lemma 9.8 + proof, Lemma 9.9 + proof, Thm 9.10 statement; Def 3.3 (zero-evader).
- OOD error `|Λ|²/2·ε_zero` (Lemma 9.1); private zero-evader at error `max{ε, 1/(|F|^t − 1)}` with `r ≥ t` extra random
  cells (Lemma 9.3); code-switch RBR errors (Lemma 9.9); fold-round errors with list factors (Thm 9.10).
- No characteristic hypothesis in Lemma 9.1, Def 9.2, Lemma 9.3, Lemma 9.8, Lemma 9.9; Thm 9.10's ZK clause has
  `char(F) ≠ 2` from Thm 6.2's masks only. `evidence/G02/PLAN.md` §2.2's statement is confirmed.
- Lemma 9.5's encoding `(f̂ + X^ℓ r̂)(L)` needs `0 ∉ L` (G02 §2.5(b)); Bizook's affine high-pad encoding replaces it.

**S7/S8 ArkLib, z-lean.** `axiom_audit.lean` (`lake env lean`, exit 0) prints the statements and axioms of 13 theorems;
all depend only on `propext, Classical.choice, Quot.sound`:
`CodingTheory.rs_mcaError_le_johnsonExceptionCount`, `CodingTheory.rs_mcaError_le_in_johnson_range`,
`ReedSolomon.mcaError_affineLine_johnson_le`, `ProximityGap.mcaError_interleaved_eq`,
`ProximityGap.rs_mcaError_le_of_le_relUDR`, `ProximityGap.RS_correlatedAgreement_affineLines` (BCIKS20 Thm 1.4, full
Johnson range), `Code.finset_card_le_pairwiseJohnson`, `Code.isListDecodable_pairwiseJohnson`,
`ReedSolomon.code_isListDecodable_pairwiseJohnson`, `CodingTheory.linear_mcaError_le_one_point_five_johnson`,
`LinearCodes.rs_MCA_list_decoding_bound`, `LinearCodes.MCA_unique_decoding_bound`,
`LinearCodes.IsListDecodable_squared_johnson_MDS` (list `≤ n²`, single-column MDS codes only).
ArkLib's `scripts/axiom_baseline.json` at the pin lists no `sorry` and two "solicited" admitted statements
(`exists_rs_epsCa_large_near_capacity`, `rs_random_domain_lambda_le`) on which, by its policy, nothing else may depend;
the audit confirms none of the theorems used here depends on them.

*Independent check, added after reading `sourcecheck/`:* a fresh clone at the same revision, built from source (the
closure of `CapacityBounds`, 290 modules), matches `.lake/packages/Arklib` (`diff -rq`: no differences). Its build log
has exactly one `sorry`, at `CapacityBounds.lean:315`, which is `exists_rs_epsCa_large_near_capacity`, the first of the
two solicited statements above. Its own audit of 17 theorems prints only the standard axioms. Details are in
`sourcecheck/BUILD_PROVENANCE.txt` and `AxiomAudit.out`, and in RESULT.md §10.

## Not obtained

- Zook's Nov 16 2026 revision (`eprint.iacr.org` answers HTTP 403; no Archive PDF capture after 2026-04-20, all with
  the Feb 25 digest; re-checked 2026-11-21). The Feb 25 text is used, as the brief instructs.
- [Hab25] Haböck, "A note on mutual correlated agreement" — "personal communication" in S3; not public.
- [DKT26] (cited by ArkLib for the exception count) and Jo, ePrint 2026/1432 — not fetched; the study uses the
  kernel-checked ArkLib statements, not these papers. Jo is known here only through S4's description.
- The BCIKS20 journal version (J. ACM) — not fetched; the ePrint text was used.
