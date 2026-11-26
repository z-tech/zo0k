# G03 — Bizook construction specification, version 3.4 (small masks, LAY-DP, SM-R, per-level fold widths; PROPOSED)

Gate G03. Specification owner's deliverable, 2026-11-21. **Version 3.4 supersedes v3.3.1 and all earlier versions.**

**v3.4 change (user decisions, `evidence/HANDOFF_TECH_LEAD.md` §29, relayed by the coordinator).**
- **Q4 terminal accounting = reading (A)** (decision 2). The 512 bound counts only the blinded terminal vector
  `u_a` (`N_S = K_{S−1}`). It is the stop rule for folding.
- **2^24 profile = the `λ_q = 103` shape** (decision 5): 9,757 reads. Every published profile now meets `2^-100`
  under **both** G-4 ledgers (factor 1 and column union).
- **Size coverage = every power of two `N = 2^16…2^24`, `p = 64`** (decision 4). The v3.3.1 rule (`μ_s = 4`
  everywhere) has no shape at 2^17 / 2^18 / 2^21 / 2^22 (V04 `noShape`).
  - v3.4 therefore adopts amendment **option (a)** as the profile rule: per-level `μ_s ≤ log2(B_{s−1}/κ_s)` (§2.2).
  - It keeps LAY-DP, INV-1…INV-7, "last stage fully folded" and every security block unchanged.
  - It reproduces the v3.3.1 shapes at 2^16 / 2^19 / 2^20 / 2^23 and the `λ_q = 103` shape at 2^24 exactly.
  - Option (b1) (reduce `μ` at the final level only) gives identical shapes at all nine sizes.
- **D-4 adapter: later, non-blocking** (decision 3).
- **Exact profile tables** for all nine sizes (§0, §13.1), from two independent generators that agree exactly
  (§18). Other `N` keep the conditional statement (§13.4).
- **Corrections found by B02:**
  - §19.1: O2 is no longer a condition, since the RS correlated-agreement counts are discharged in Lean in both modes;
  - §17: salts at 2^20 are exactly 817, given per size;
  - B01's SPEC pin `2441586a…` now resolves to an archived file (§19.4).
- **Corrected here:** v3.3.1's "fresh pads change no domain size" was wrong at 2^19 and 2^23 (§0).

v3.3.1 (2026-11-21) corrected v3.3's admissible-`N` claim to the exact V04 set `{2^16, 2^19, 2^20, 2^23, 2^24}` for
the `μ_s = 4` rule, listed amendment options and fixed the generator's radius-0 loop.

v3.3 (2026-11-20) superseded v3.2.1, v3.2, v3.1, v3 and v2.

**v3.3 change (user decision, relayed via bizook-6b).** The level-0 evaluation domain is now sized by the
**unpadded body**: `n0 = 2^{⌈log2 4B_0⌉}` (rule SM-R). This replaces "rate ≤ 1/4 including pads" at level 0, and
SM-R is the proposed profile everywhere. Levels `s ≥ 1` and `W2` keep rate ≤ 1/4 including pads. The LAY-DP layout
and the invariants are unchanged. The old rule is kept as an archived variant (§13.2). All tables are recomputed in
exact rationals (§0, §12, §13), and the overhead claim is restated without a rounding caveat (§12.5). The frozen
interface `Bizook/Capstone/Interfaces.lean` hard-codes no rate rule, and the v3.3 shapes pass its predicates
(§19.4).

v3.2 applied the independent small-mask review (`evidence/G03_smallmask_review/REVIEW.md`, sha `8ffc15f5…`,
verdict **ACCEPT WITH CORRECTIONS**: privacy ACCEPT, soundness ACCEPT, layout and costs ACCEPT WITH CORRECTIONS).
It does three things:
- applies the review's corrections SMR-C1…SMR-C9 where they affect this SPEC (§9.R);
- adopts the review's exact-reshape + dense-pad layout `LAY-DP` as the **proposed** layout. FC-7 is an accepted E00
  criterion, so this is a technical default and not a user-level choice;
- recomputes every profile in exact rationals.

**Archives** (all verbatim):

| file | sha256 prefix | content |
|---|---|---|
| `SPEC_v3.3.1_archived.md` | `7537f378…` | v3.3.1: exact admissible set for the `μ_s = 4` rule; options listed |
| `SPEC_v3.3.1-pre_archived.md` | `2441586a…` | intermediate v3.3.1 working state (v3.3 plus the "EXHIBITED" note), **reconstructed** byte-exactly and hash-verified; pinned by B01 v1.1 |
| `SPEC_v3.3_archived.md` | `51775187…` | v3.3: SM-R adopted; contains the false "every `N ≤ 2^24`" claim |
| `SPEC_v3.2.1_archived.md` | `91d67dd1…` | v3.2.1: v3.2 plus the G04 §8.4 citation fix; level-0 rule "rate ≤ 1/4 including pads" |
| `SPEC_v3.2_archived.md` | `425ca711…` | v3.2: LAY-DP adopted, review applied |
| `SPEC_v3.1_archived.md` | `9e92a2cd…` | v3.1: soundness blocks folded in, privacy slot empty |
| `SPEC_v3_archived.md` | `d93f365f…` | v3: small masks with the **v3 layout**, kept as an archived layout variant (§13.3) |
| `SPEC_v2_archived.md` | `d3c0301d…` | the full-mask **reference** `B^fm[Σ]` |
| `SPEC_v1_archived.md` | `ebbca64c…` | history |

§21 lists what each version supersedes.

**Status: needs-resolution** (§20). One authoritative construction is specified here, the small-mask family
`B^sm[Σ]` with layout LAY-DP. Its pieces come from:
- **back-end mathematics:** `evidence/G03_smallmask/DESIGN.md` (sha `4554fca1…`), integrated as **[PROP]/[PAPER]**;
- **soundness:** `evidence/G03_recursive_soundness/SOUNDNESS_SMALLMASK.md` (sha `0e052af3…`), folded into §5.INV
  and §8;
- **layout:** `REVIEW.md` §4.4, integrated as §3.3 and §12.4.

Every security item is a separately labeled block (SM1–SM3, INV, LAY-DP, PAD(s), FOLD, SWITCH, GAMMA, TERM, PRIV,
L-TRI order), so a later correction replaces one block.

**Decisions applied.**

| item | value used here | source |
|---|---|---|
| D-2 ZK design | **small masks** | user (relayed) |
| D-3 thresholds | terminal ≤ 512, `Σκ ≤ 2^-100`, ≥ 32× fewer reads than B0 from `N = 2^20`, `N` up to `2^24` | user (relayed) |
| **Q4 terminal accounting** | **reading (A)**: the 512 bound counts `u_a` only (`N_S`); it is the folding stop rule | **user decision** (§29.2) |
| **Size coverage** | every `N = 2^k`, `16 ≤ k ≤ 24`, `p = 64`, unconditional; other sizes conditional | **user decision** (§29.4) |
| **`λ_q` selection** | least `λ_q ∈ [101, 129]` meeting `2^-100` under **both** G-4 ledgers; 2^24 uses 103 | **user decision** (§29.5) |
| D-4 | explicit unique decoder (FAIL branch, `deg < K0` check, common-agreement check; Lean: Berlekamp–Welch; B01: Gao). The computable adapter comes **later and is non-blocking**. | lead default + **user decision** (§29.3) |
| Q1 = G-2 | `ε, λ, η` (and every challenge) in full `F`, zero allowed | technical-lead default (`DECISIONS.md` `e6bb0c4f…`) |
| G-1 | `γ ∈ F` | lead default |
| Q2 = G-5 | relUDR radius, ArkLib route U; `δ_s = ⌊(n_s−K_s)/2⌋/n_s` frozen as rationals, one δ per code, padded `K` | lead default |
| Q3 | **Changed at level 0 by FC-7.** All oracles `O_s` (level 0 included) use LAY-DP with aligned **high** pads (`L = 1`, affine domain). `W2` stays pad-first (`L = 0`). | lead default; overridden at level 0 by the FC-7 technical default (coordinator directive, REVIEW §4.4/§6b) |
| Q4 profile rule (v3.4) | `μ_0 = 4`. At each switch the **largest `μ_s ≤ 4` with `κ_s ≤ B_s`** (option (a)). `κ_s = t_s`, stop at the first `K_s ≤ 512`, LAY-DP (§2.2). Domains: level 0 per SM-R; levels `s ≥ 1` and `W2` at rate ≤ 1/4 including pads. | lead default restated; option (a) adopted per coordinator directive implementing §29.4 |
| **Level-0 rate rule (SM-R)** | `n0 = 2^{⌈log2 4B_0⌉}`: sized by the unpadded body; the `κ0` pads and any overflow push the level-0 rate slightly above 1/4. Replaces "rate ≤ 1/4 including pads" at level 0. | **user decision** (v3.3) |
| D-5 | sparse index `idx` is model data | lead default |
| G-3 | two codes into one aggregate (N6′) | lead default |
| FC-7 | proof-dependent verifier work independent of `N`: met by LAY-DP (§12.4) | E00 criterion; review C3 |

**Still open (§19.2):**
- **Coverage of other circuit sizes:** `N` not a power of two, `p ≠ 64`, `N < 2^16` or `N > 2^24`.
- **Sum-zero masks versus per-stage `µ̃ + ε`** ([PROP] default: sum-zero).
- **`μ_{S−1} ≥ 1` versus 0** ([PROP]: whatever the rule selects; ≥ 1 in every profile).
- **Full-mask status** ([PROP]: reference only).

G-4 no longer constrains the profiles: the table meets both ledgers, and Lean discharges both CA counts.

No contract, target or security predicate changes.

**Evidence-class legend.**

| tag | meaning |
|---|---|
| **[EST]** | Audited Lean result (G01 ledger, or an integrated closure), cited by exact name, at its own hypotheses. **[EST-local]** marks local `Upstreaming`/`Bizook.Model` lemmas re-audited in `G03_privacy/Audit.out` but not in the G01 ledger (PRIVACY F6). |
| **[REV]** | Independently reviewed on paper: G02 review (B0); `G03_review_v2` (full-mask `B[Σ]`); **`G03_smallmask_review`** (`B^sm[Σ]`; review evidence, not proof). |
| **[PAPER]** | Derivation written here or in a cited evidence file. |
| **[LEAN-scratch]** | Lean-checked scratch file outside the repo modules (`lake env lean`, standard axioms). |
| **[COMP]** | Deterministic Python regression over toy fields. **Never a proof.** |
| **[PROP]** | Proposed choice or parameter, possibly following a lead default. |

**This directory's evidence files** (`evidence/G03/checks/`, all [COMP] unless marked):
- `g03_sm_check.py`: 12/12. SM0–SM7 test the v3 layout (archived variant); SM8–SM11 test LAY-DP.
- `g03_rcs_check.py`: the full-mask reference, 8/8.
- `g03_spec_check.py`: the B0 instance, 15/15.
- `g03_params.py`: exact-rational profiles. PART SM v3.4 is the nine-size table.
- `g03_admissible_sweep.py`: an independent integer-arithmetic generator. It reproduces V04's `(k, λ_q)` grid for
  the `μ_s = 4` rule and the v3.4 table, exactly against `g03_params`. Bounded, under 2 s.
- `g03_interfaces_gen.py` → `g03_interfaces_smr.lean`: **[LEAN-scratch]**, v3.3 shapes at 2^16 / 2^20 / 2^24, which
  include the 2^24 `λ_q = 103` shape. Not regenerated in v3.4, per the instruction not to touch Lean. The v3.4 shapes
  are checked by a Python mirror of the same predicates (§18).

---

## 0. Summary and classification

**Three objects, kept apart in names and tables:**

| object | schedule / design | role | evidence |
|---|---|---|---|
| **B0** | `S = 1`, `μ0 = 0` (single-column `W1`, pad-first) | **Base case and reference baseline.** Its terminal check is the last-stage check of every schedule. Not efficient: reads `Θ(N)`. It is the `S=1`, `μ0=0` instance of the archived v3 layout, bit for bit (SM0). Under LAY-DP the same instance differs only in where `W1`'s pads sit (aligned high block instead of prefix), which changes no bound. | [REV][PAPER][COMP] |
| **B^fm[Σ]** (full mask, v2) | full-length blinder `G1` beside `W1`; unpadded intermediate oracles | **Reviewed reference** (`G03_review_v2`: no flaw). | [REV]+[PAPER]+[COMP]; spec = `SPEC_v2_archived.md` |
| **B^sm[Σ]** (small masks, LAY-DP; this spec) | per-level pads in aligned high blocks; sum-zero masked fold sumchecks; blinded terminal of size `N_S` | **Intended final construction** (D-2). The small-mask review accepts privacy and soundness; its corrections are applied here. | [PROP][PAPER][REV-sm][COMP]; scratch Lean for SM1, the schedule and the stage-start identity |

**B^sm[Σ] in one paragraph.**

The **front end** (rounds `1..ℓ+4`) is B0's, except for two changes: `W1`'s columns use LAY-DP, and `W2` also
carries the fold-mask coins. In order:
- commit `W1 = O_0`, the `m0`-column interleaved RS word of `(witness ‖ sumcheck masks)` with `κ0` pads per column
  in an aligned high block;
- `τ`; `µ̃`; `ε`;
- masked cubic zero-check sumcheck (`α_1..α_ℓ`);
- `W2` (aux `ρ1, ρ2, π, σ` plus fold-mask coins, pad-first); `λ`; `(T,U)`; `η`.

This leaves the hidden claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`.

The **back end** runs stages `s = 0..S−1`. Each stage runs `μ_s` **masked** fold rounds. The mask is sum-zero and
of degree 2, and its coins live in `W2`. A non-final stage then:
- reshapes the folded vector **exactly**: the power-of-two body splits into `m_{s+1}` body chunks, and the rest (pad
  images and carried cells) goes into a dense **carried** region;
- commits `O_{s+1}` with `κ_{s+1}` fresh pads per column at the aligned high block;
- receives the verifier's `(Q_s, ζ_s)`.

After the last stage:
- the prover sends blinders `G_a = Enc(g_a)` (size `N_S`), `G2 = Enc(g2)` and `µ'`;
- the verifier sends `γ`;
- the prover sends `u_a = g_a + γv^{(S)}` and `u2 = g2 + γf2`;
- the verifier spot-checks at `(Q_{S−1}, S2)`.

**Rounds:** `ℓ + 5 + Σ_s μ_s + S` (= `ℓ + 4 + Σμ_s + (S−1) + 2`). This is the **same** as v2. It is Lean-checked
twice: `G03RS.SmallMaskSchedule.length_schedule` and the reviewer's `G03SMR.smallmask_rounds_eq`.

**What the sum-zero mask removes.** It removes only a per-stage `µ̃`/`ε` pair. The front-end `ε` (round 2) is kept,
because the front-end mask is not sum-zero.

**Headline numbers: Profile SM v3.4** ([COMP] exact rationals from two independent generators; GF(2^128),
`p = 64`, `N = 2^k`, relUDR, LAY-DP, SM-R at level 0, per-level `μ_s`, Q4 reading (A); `λ_q` = least meeting
`2^-100` under both ledgers):

| N | `μ_s` per level | S | rounds | reads | `u_a` = `N_S` ≤ 512 | `u2` = `K2` | oracle cells | Σκ·2^100 factor 1 | Σκ·2^100 column union | `λ_q` | reads vs B0 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2^16 | 4,4 | 2 | 31 | 5,637 | 403 ✓ | 151 | 299,008 | 0.742442 | 0.743198 | 101 | ×11.8 |
| 2^17 | 4,4,**1** | 3 | 34 | 5,911 | 472 ✓ | 158 | 598,016 | 0.617424 | 0.618935 | 102 | ×22.3 |
| 2^18 | 4,4,**3** | 3 | 37 | 6,375 | 273 ✓ | 169 | 1,200,128 | 0.508932 | 0.511983 | 102 | ×41.3 |
| 2^19 | 4,4,4 | 3 | 39 | 7,312 | 262 ✓ | 175 | 2,396,160 | 0.588207 | 0.594333 | 102 | ×71.8 |
| 2^20 | 4,4,4 | 3 | 40 | 7,678 | 403 ✓ | 175 | 4,755,456 | 0.639556 | 0.651725 | 102 | ×136.7 |
| 2^21 | 4,4,4,**1** | 4 | 43 | 7,932 | 472 ✓ | 181 | 9,510,912 | 0.775476 | 0.799814 | 102 | ×264.5 |
| 2^22 | 4,4,4,**3** | 4 | 46 | 8,353 | 272 ✓ | 164 | 19,025,920 | 0.736239 | 0.784945 | 102 | ×502.2 |
| 2^23 | 4,4,4,4 | 4 | 48 | 9,288 | 262 ✓ | 167 | 38,047,744 | 0.862100 | 0.959535 | 102 | ×903.3 |
| 2^24 | 4,4,4,4 | 4 | 49 | 9,757 | 405 ✓ | 168 | 76,058,624 | 0.502036 | 0.696823 | **103** | ×1719.6 |

- Σκ·2^100 entries are the upper ends of exact 10^-6 brackets (§13.1).
- **Every row meets `2^-100` under both ledgers.** The smallest margins are 2^23 under column union (0.060 bits)
  and 2^21 (0.322 bits).
- **No size in `2^16…2^24` lacks a shape.**
- **Same as v3.3.1** at 2^16, 2^19, 2^20 and 2^23. At 2^24 the row is V04's `smr24fb`.
- **New sizes:** 2^17, 2^18, 2^21 and 2^22 use a narrower final fold. They are pending V04's extension.

**Statement scope.**
- **These nine profiles** are the published GF(2^128) instances (§13.4). V04 already proves 2^16 / 2^19 / 2^20 /
  2^23 / 2^24 in both modes. The other four await the coordinator's V04 extension.
- **Other `N`** (not a power of two, `p ≠ 64`, or outside `2^16…2^24`) are covered only **conditionally**, through
  H04's generic `RSParams` form with a `budgetHyp` premise. Nothing numeric is claimed there.
- **Below 2^16:** the v3.4 rule yields no shape at `N = 2^k`, `5 ≤ k ≤ 15`, `p = 64`. The level-0 overflow
  `C_0 ≈ B_0` persists (§2.2).

**Proof-dependent verifier work** (FC-7; REVIEW §4.3 leading-term formula, recomputed):
- **v3.4 table:** 188,705 / 307,234 / 203,914 / 198,310 / 264,176 / 390,378 / 257,345 / 250,801 / 339,806 field
  multiplications at 2^16 … 2^24. This is bounded independently of `N`, growing only with `S`.
- **For comparison:** the DESIGN's pad-first "flat" layout needs about 0.62M / 8.76M / 140M at 2^16 / 2^20 / 2^24,
  which fails FC-7.

**Overhead, stated precisely** (SMR-C7; per size in `g03_params.out` PART SM v3.4):
- *Level-0 oracle:* exactly `m0·4B_0`, ×1.00 of a pad-free protocol with the same body at rate 1/4, at every size.
- *Fresh-pad domain growth at levels `s ≥ 1`* (corrected in v3.4):
  - **Zero** at 2^16, 2^17, 2^20, 2^21 and 2^24.
  - At 2^18, 2^19, 2^22 and 2^23 the last level's body plus carried cells (137–146) would fit a `2^10` domain, but
    with pads (`K = 262–273`) it needs `2^11`. That is 8,192 / 16,384 / 8,192 / 16,384 extra cells, i.e. 0.683% /
    0.684% / 0.043% / 0.043% of the oracle.
  - v3.3.1 wrongly stated "zero" for 2^19 and 2^23.
- *ZK-only oracles* (`W2`, `G2`, `G_a`): `2n2 + n_{S−1}` = 4,096 cells at every size. That is 1.37% of the oracle
  at 2^16, falling to 0.0054% at 2^24.
- *Total ZK oracle overhead:* 1.370 / 0.685 / 1.024 / 0.855 / 0.086 / 0.043 / 0.065 / 0.054 / 0.005 % at 2^16 …
  2^24. This is `1 + o(1)`, with a constant number of extra cells.
- *Committed coefficient cells:* pads `Σ_s m_sκ_s`, plus `K2` each for `W2` and `G2`, plus `N_S` for `G_a`.
- *Against the full-mask reference* (Profile E′, oracle cells 1,083,392 / 17,336,320 / 277,383,168 at 2^16 / 2^20 /
  2^24): 0.276× / 0.274× / 0.274×.

**Not claimed:**
- sublinear verifier *time*: the verifier reads the circuit, `Θ(nnz + N)`, and the design is not holographic;
- compiled security: Merkle, Fiat–Shamir, and leaf hiding (now required at **every** oracle; §17);
- any benchmark number.

### 0.1 Evidence status by item

| item | class | precisely |
|---|---|---|
| §2.3 layout of the relation, `Sat ⇔ res̃ = 0` | [EST] | F02/F03 (+F07 generic lifts) |
| §3.1 encoder, interleaved unique decoding, domain injectivity | [EST-local] | `NovelBasis*`, `InterleavedDistance.novelBasis_unique_decoding`, `FFT.affine_domain_injective`; O1 is open |
| §3.3 LAY-DP pads at every `O_s` (aligned high block, affine domain) | [EST-local] lemma + [PAPER] use + [REV-sm] + [COMP] SM9/SM10, reviewer L1a/L1b | `NovelPadPrivacy.affine_highPad_uniform`, `NovelPadQueries.affine_raw_queries_source_independent` (`L = 1`, `r = log2 B_s`); the affine offset and O1 are load-bearing |
| §3.3 `W2` pads (pad-first) | [EST-local] | `prefix_evaluation_surjective`; `raw_queries_source_independent` (`L = 0`); no domain premise |
| §4 front-end algebra | [REV] (B0) + [COMP] | unchanged from v2 except the `σ1` placement (LAY-DP) |
| §5 SM1 sum-zero and stage-start identity | [PAPER] + [LEAN-scratch] twice: `G03RS.SmallMask.{sum_mask_eq_zero, stage_sum}`; reviewer `G03SMR.{foldMask_cube_sum, stage_start_mask_plus_constant}`. Plus [COMP] SM1. | not repo modules |
| §5 SM2, SM3 | [PAPER] (DESIGN §2) + [REV-sm] + [COMP] SM1, reviewer A2–A5 | |
| §5.INV frozen invariants | [PAPER] (`SOUNDNESS_SMALLMASK.md` §7, REVIEW P-c/C5) + [LEAN-scratch] (INV-2 negative control, INV-3 schedule facts) + [COMP] | each consumed by a named step |
| §6–§7 schedule, prover, verifier, read list | [PROP] + [COMP] SM8, SM3; round count [LEAN-scratch] | |
| §7.3 extractor | [PAPER]; decoder facts [EST] (ArkLib `BerlekampWelch.decoder_eq_some`) | AGR per `SOUNDNESS.md` §2; `wpart` adapted to LAY-DP |
| §8 claim chain, FOLD / SWITCH / GAMMA (N6′) / TERM | [PAPER] (`SOUNDNESS_SMALLMASK.md` §2–§4) + [REV-sm] (REVIEW §3; every bound attained in exhaustive checks) + [COMP] SM6, `rs_smallmask` SM-C…G, reviewer S1–S6 | Interleaved CA is needed only for the fold rows (O2). GAMMA needs width 1. |
| §9 joint HVZK | [PAPER] + **[REV-sm] ACCEPT** (REVIEW §2: re-derived; 310 exact-law cases incl. the dense-pad layout; 13 negative controls) + [COMP] SM9, SM10 | L-TRI per PRIVACY F2 |
| §11 completeness | [PAPER] + [COMP] SM8 | |
| §12.4 verifier kernel (FC-7) | [PAPER] + [COMP] SM11, reviewer L2 (40/40) | `basis_block_factor` |
| §13 profiles (v3.4, nine sizes) | [COMP] exact rationals from two independent generators (`g03_params`, `g03_admissible_sweep`; exact agreement). The five v3.3.1 sizes are also [EST] in V04 (`v04profile_columnUnion`, `cost_table`, `ledger_brackets`); four sizes await V04's extension. | V04 owns the proofs |
| interface compatibility | [LEAN-scratch] `g03_interfaces_smr.lean` (v3.3 shapes at 2^16/20/24, incl. 2^24 `λ_q = 103`) + [COMP] Python mirror of the same predicates for all nine v3.4 shapes | against the frozen `Bizook.Bsm` rev 1 |
| RS correlated-agreement counts (O2) | [EST] `S06.codeHyps_rs` via `RS.discharge` (C01/C02/C03/C08, F04), both G-4 modes (per B02 §2; statement read here) | factor 1 and column union |

---

## 1. Sources (sha256 at reading)

| object | path | sha256 prefix |
|---|---|---|
| contract and targets | `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Bizook/Capstone/GenericTargets.lean`, `Targets.lean` | unchanged |
| small-mask design | `evidence/G03_smallmask/DESIGN.md` | `4554fca1` |
| **small-mask review** | `evidence/G03_smallmask_review/REVIEW.md` (+ `lean/SmallMaskSM1.lean`, `lean/ChainLawSM.lean`, `scripts/sm_{privacy,soundness,layout}_check.py`, `scripts/sm_costs.py`). The coordinator re-ran its Lean (2 files, standard axioms) and scripts. | `8ffc15f5` |
| small-mask soundness | `evidence/G03_recursive_soundness/SOUNDNESS_SMALLMASK.md` (+ `SmallMask.lean`, `SmallMaskSchedule.lean`, `scripts/rs_smallmask.py`) | `0e052af3` (`SmallMaskSchedule.lean` `8f486ce7`, `rs_smallmask.py` `b733cc4a`) |
| lead defaults | `evidence/G03_decisions/DECISIONS.md` | `e6bb0c4f` |
| frozen G05 interface (read-only) | `Bizook/Capstone/Interfaces.lean` (namespace `Bizook.Bsm`, rev 1) | `0be60aff` |
| G04 final (v3.2.1 §8.4 citation) | `evidence/G04_final/G04_FINAL.md` | `d5feaacd` |
| user decisions | `evidence/HANDOFF_TECH_LEAD.md` §29 | `74e5f07f` |
| V04 closure (`μ_s = 4` rule; five sizes) | `evidence/V04/CLOSURE.txt`, `Bizook/Capstone/Work/V04.lean` | `c976314f`, `a16cabda` |
| B01 v1.1 (efficiency) | `evidence/B01/B01.md` | `335d4a93` |
| B02 (delta list; stale-item report) | `evidence/B02/B02.md` | `d1ae8718` |
| CA discharge (Lean; read only) | `Bizook/Capstone/Work/S06.lean` `codeHyps_rs`; `Bizook/Capstone/TargetsRev2.lean` `RS.discharge` | – |
| E00 v2, E00 review | `evidence/E00/E00.md`, `evidence/E00_review/REVIEW.md` | `cdfb6cba`, `9465ea6e` |
| privacy (full mask) | `evidence/G03_privacy/PRIVACY.md` | `3d668d38` |
| recursive soundness (full mask) | `evidence/G03_recursive_soundness/SOUNDNESS.md` (+ `ChainLaw.lean`) | `db5d4a77` |
| proximity | `evidence/G03_proximity/PROXIMITY.md` | `63bb1519` |
| v2 peer review | `evidence/G03_review_v2/REVIEW.md` | `84a39a22` |
| baseline and review | `evidence/G02/PLAN.md`, `evidence/G02_review/REVIEW.md` | – |
| pins | ArkLib `51a35e41`, z-lean `d6202f1f`, Lean 4.35.0 | – |

---

## 2. Parameters, admissibility, layout

### 2.1 Parameters (`Params`)

**Field.**
- `F` with `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`, `|F| = 2^e`.
- `β : ℕ → F` with `β_0..β_{e−1}` 𝔽₂-independent; normalizers `W_j(β_j) ≠ 0` (O1).

**Circuit.**
- `cs : Generic.ConstraintSystem F p q`, given by the sparse index `idx` with `idx.denote = cs` (D-5).
- `ℓ := clog2(p+q)` and `N1 := q + 3ℓ + 1` (message cells of `W1`).

**Levels** `s = 0..S−1` (oracle `O_s`; `O_0 = W1`):
- `μ_s` and `m_s = 2^{μ_s}` (columns);
- body `B_s` (a power of two), pads `κ_s`, carried `C_s`, so `K_s := B_s + κ_s + C_s`;
- code: `d_s`, `n_s = 2^{d_s}`, affine domain `L_s = β_{d_s} + span(β_0..β_{d_s−1})`, `δ_s`, `t_s`.

**How `B_s` and `C_s` are derived:**
- `C_0 := ⌈max(0, N1 − m0B_0)/m0⌉` (level-0 message overflow).
- For `s ≥ 1`: `B_s := B_{s−1}/m_s` (exact body reshape) and `C_s := ⌈(K_{s−1} − B_{s−1})/m_s⌉` (pad images and
  carried cells of the level below).

**Aux word** (`W2`): `κ2`, `K2 := κ2 + 4 + Σ_s 2μ_s`; `d2`, `n2`, `δ2`, `t2`.

**Terminal size:** `N_S := K_{S−1}`.

**Budgets** (data): `budget.knowledge`; `budget.privacy := 0`.

### 2.2 Admissibility `Adm` (shape only; never a security conclusion)
- **A-shape** `p + q ≥ 2`.
- **A-domain** `1 ≤ d ≤ e−1` and `K ≤ n` for every code (level codes and `W2`). Every level code uses the affine
  domain with offset `β_{d_s}`. The terminal blinder `G_a` uses level `S−1`'s code.
- **A-radius** (Q2; **INV-4 PAD-K**): `0 < δ` and `2δn ≤ n − K` for every code, with `K` the **padded** dimension
  (`K_s = B_s + κ_s + C_s`, and the enlarged `K2`).
- **A-query** `1 ≤ t_s ≤ κ_s` for every level `s`, and `1 ≤ t2 ≤ κ2`.
- **A-layout** (LAY-DP), for every `s` including 0:
  - `B_s` is a power of two and `1 ≤ κ_s ≤ B_s`;
  - for `s ≥ 1`: `m_sB_s = B_{s−1}` and `m_sC_s ≥ K_{s−1} − B_{s−1}`;
  - at level 0: `m0(B_0 + C_0) ≥ N1`.
- **A-fold** (**INV-5 LAST-1**): stage `s` binds all `μ_s` column bits, so the last stage is fully folded and
  `F_{S−1}`, `G_a` are single-column.
- **A-budget** is not in `Adm`: `Σ_r κ_r ≤ budget < 1` is proved per profile (V03/V04).

**Q4 profile rule, v3.4** ([PROP] lead default restated; level-0 domain by user decision (v3.3); per-level `μ_s`
(option (a)) adopted to implement user decision §29.4; `λ_q` selection by user decision §29.5):
1. **Level 0:**
   - `μ_0 = 4` (`m_0 = 16`);
   - `B_0 :=` the largest power of two `≤ ⌈N1/16⌉`, and `C_0 := ⌈(N1 − 16B_0)⁺/16⌉`;
   - **SM-R:** `n_0 := 2^{⌈log2 4B_0⌉}`. The level-0 rate `K0/n0` may slightly exceed 1/4; it is 0.2500–0.2593 in
     the table.
2. **Each switch** `s ≥ 1`, while `K_{s−1} > 512`: take the **largest `μ_s ∈ {4, 3, 2, 1}`** with
   - `2^{μ_s} | B_{s−1}`;
   - `B_s := B_{s−1}/2^{μ_s}` and `C_s := ⌈(K_{s−1} − B_{s−1})/2^{μ_s}⌉`;
   - a `κ_s` fixed point (below) with `κ_s ≤ B_s`.

   If no `μ_s` qualifies, there is **no shape**. (Option (a): `μ_s ≤ log2(B_{s−1}/κ_s)`.)
3. **Domains:** levels `s ≥ 1` and `W2` use `n := 2^{⌈log2 4K⌉}`, i.e. rate ≤ 1/4 including pads.
4. **Queries:** `κ_s := t_s`, the least fixed point of `κ ↦ t(K = B + C + κ)` starting at 1. There is no shape if
   `n ≤ K` or the radius `⌊(n−K)/2⌋ = 0`. The same holds for `W2` with `K2 = κ2 + 4 + 2Σμ_s`.
5. **Stop:** at the first `s` with `K_s ≤ 512`. This is **Q4 reading (A)**: the terminal `u_a` has `N_S = K_{S−1}`
   cells, and the bound counts only those.
6. **`λ_q`:** the least `λ_q ∈ [101, 129]` such that a shape exists and the profile ledger (§8.3) meets `2^-100`
   under **both** G-4 ledgers. Column union dominates factor 1.

**Invariants and blocks.** Every stage binds all its `μ_s` column bits (INV-5 LAST-1, A-fold), `m_sB_s = B_{s−1}`
exactly (A-layout), and `κ_s ≤ B_s` (PAD(s)). So LAY-DP, INV-1…INV-7, the kernel factorization (§12.4) and every
security block hold unchanged.
- The soundness, privacy and kernel arguments were always schedule-generic in `μ_s`. The reviewer tested
  `μ_s ∈ {0, 1, 2, 3}` stages, and the frozen interface's `Shape` carries `μ` per level.
- The only quantitative effect is the column-union fold factor `m_s/2^j`, which is smaller where `μ_s < 4`.

`Adm` contains **no rate condition**, only A-domain (`K ≤ n`) and A-radius (`2δn ≤ n − K`). The frozen interface's
`CodeAdm` (`2·rad + K ≤ 2^d`) is the same (§19.4). SM-R lowers the level-0 relUDR radius to `δ0 ≈ 0.370–0.375`, so
`t0 = 151–152`.

**Admissible `N` (exact; v3.4).**
- **v3.4 rule, `p = 64`, `N = 2^k`:** a shape meeting both ledgers exists at **every `k ∈ {16, …, 24}`** (§13.1),
  and at **no** `k ∈ {5, …, 15}`.
  - Computed by `g03_params` (PART SM v3.4) and independently by `g03_admissible_sweep` (section 6; exact Fraction
    agreement; bounded).
  - V04's Lean confirmation for 2^17 / 2^18 / 2^21 / 2^22 is pending its extension. The other five sizes are
    already V04's `table .columnUnion` shapes.
- **v3.3.1 rule (`μ_s = 4` everywhere), kept for the record:** kernel-checked by V04 (`grid`, `noShape`,
  `admissibleN_factor1`, `admissibleN_columnUnion`, `not_v04general`).
  - Shapes exist only at `k ∈ {16, 19, 20, 23, 24}` for `6 ≤ k ≤ 24`.
  - At fixed `λ_q`: `{16, 19, 20, 23, 24}` for `λ_q ≤ 104`, and `{16, 20, 24}` for `λ_q ≥ 105`.
  - The G06 reviewer's sweep and `g03_admissible_sweep` reproduce this.
  - The v3.4 rule changes nothing at those five sizes: the same shapes, with 2^24 at `λ_q = 103`.
- **Outside the nine sizes nothing is claimed:** `N` not a power of two, `p ≠ 64`, `N < 2^16` or `N > 2^24`.
  - The shape depends on `(p, q)` only through `L = ⌈N1/16⌉`, with `N1 = q + 3ℓ + 1`. Admissibility for other `L`
    has not been computed.
  - **Below 2^16** with `p = 64`, `N1` falls just below `2^k`, so `B_0 = 2^{k−5}` with an overflow `C_0 ≈ B_0`.
    That overflow persists in the carried regions and exceeds the room at the last level, even with per-level
    `μ_s`.
  - Small-`N1` circuits are inadmissible (e.g. `p = 2^24 − 2`, `q = 2`: `B_0 = 4 < κ_0`).
  - Beyond 2^24, the last body may fall below `κ` (REVIEW §4.3).

**Nonvacuous:** the nine profiles of §13.1 satisfy `Adm`, `TerminalOK` (reading (A), 512) and the budget under both
ledgers.
- `g03_params` and `g03_admissible_sweep` each check this with a Python mirror of the frozen interface predicates.
- V04 proves it in the kernel at 2^16 / 2^19 / 2^20 / 2^23 / 2^24 (`v04profile_columnUnion`, `adm_table`). The
  remaining four sizes are pending.
- `decide` against the interface (scratch Lean, v3.3) covers 2^16 / 2^20 / 2^24.

### 2.3 Layout of the relation (F03)
`ℓ = clog2(p+q)`; `pow2Size`, `pow2Matrices`, `pow2Statement` and `pow2Witness`. Only `w` is committed; padded
witness entries are 0 by definition. The cube is LSB-first. `Sat x w ⇔ res̃_{x,w} = 0`
(`sat_iff_residualMLE_eq_zero`; generic in `F` via F07).

---

## 3. Codes and per-level layouts

### 3.1 Codes (as v2 §3)
- `Enc_{d,K}(c)[x] = Σ_{i<K} c_i·basis(β,d,i)(L_d(x))`, with `L_d(x) = β_d + Σ_j bit_j(x)β_j`.
- `Bas_{d,K}(x) := (basis(β,d,i)(L_d(x)))_{i<K}`.
- Interleaved words are row-major (cell `x·m + c`).
- `Close^m_δ(c, y) :⇔ ∃T, |T| ≥ n(1−δ), rows agree on T`.
- `dec^m_s(y) := the unique v with Close(Enc^m v, y)`, or `none`. Uniqueness holds by A-radius.

### 3.2 Message blocks
- `msg1 = (w, m_{1,1..3}, …, m_{ℓ,1..3}, tail)`, of length `N1`.
- `f2 msg = (ρ1, ρ2, π, σ, M_0, M_1, …, M_{S−1})`, where `M_s` is the `2μ_s` fold-mask coins of stage `s` (§5), in
  stage order. A stage with `μ_s = 0` has **no** coins: no mask and no tail coin (SMR-C5).

### 3.3 Layout LAY-DP (block LAY-DP; REVIEW §4.4, adopted per SMR-C3)

**Column `c` of `O_s`**, at every level `s` including `W1 = O_0`, has the coefficient vector

    ( body_c ∈ F^{B_s}  at indices [0, B_s)
    ‖ p_{s,c} ∈ F^{κ_s}  fresh pads at the aligned high block [B_s, B_s + κ_s)
    ‖ carried_c ∈ F^{C_s} at [B_s + κ_s, K_s) )

**Level 0:**
- `body_c := msg1[c·B_0, (c+1)·B_0)`, zero beyond `N1`;
- `carried_c := msg1[m0B_0 + c·C_0, m0B_0 + (c+1)·C_0)` (overflow), zero-filled.

**Level `s ≥ 1`**, with input the folded vector `v = v^{(s)} ∈ F^{K_{s−1}}`, which carries level `s−1`'s layout:
- `body_c := v[c·B_s, (c+1)·B_s)`. This is the exact reshape of the body, since `m_sB_s = B_{s−1}`.
- `carried_c := rest[c·C_s, (c+1)·C_s)`, where `rest := v[B_{s−1}, K_{s−1})` (level `s−1`'s pad images and carried
  cells), zero-filled to `m_sC_s`.

**`W2`** stays pad-first: `(κ2 pads ‖ message)`.

**Kernel:**
- zero on every fresh pad;
- on the body, the exact image of the previous kernel's body (power-of-two reshape);
- dense on the carried region (§12.4).

**PAD(s)** (block PAD; SMR-C8, with the exact hypotheses).

For every level `s`, every column, and every set of ≤ `κ_s` distinct query points of `L_s`, the map from pads to
codeword values is surjective. The lemma is `Bizook.Model.NovelPadPrivacy.affine_highPad_uniform beta N d k r L p q`
([EST-local]), instantiated as follows:
- `N := d := d_s`, i.e. the domain `β_{d_s} + span(β_{<d_s})`;
- `r := log2 B_s`, `L := 1`, so the pads sit at basis indices `B_s + j`;
- `p := κ_s ≤ 2^r = B_s` (A-layout), and `q := |set Q_s| ≤ κ_s` (budget);
- `k` with `K_s ≤ 2^k`, `k ≤ d_s + 1`; take `k = d_s`;
- normalizers `∀ j ≤ d_s, W_j(β_j) ≠ 0` (O1);
- distinct query rows (injective).

Two companion lemmas cover the remaining cases:
- **Repeated raw rows:** `Bizook.Model.NovelPadQueries.affine_raw_queries_source_independent`.
- **Nonvanishing factor:** `basis(B_s)(x) ≠ 0` on `L_s` is supplied by
  `LinearCodes.NovelBasis.Pad.basis_eval_affine_ne_zero`.

**The affine offset is privacy-load-bearing.** On a linear domain, `basis(B_s)` vanishes at the point 0 and the pad
map is not surjective there. This is shown by REVIEW control L1b (40/40) and by this directory's SM10, at level 0 and
at level 1.

`W2` uses `prefix_evaluation_surjective` / `raw_queries_source_independent` (`L = 0`), with no domain premise.

**Why not pad-first at level 0.** With pads at the prefix, the body is shifted by `κ0`, so `basis_block_factor` no
longer applies at the 0→1 reshape. The kernel must then be handled densely, and `V_pf` grows like `N` (FC-7 fails;
REVIEW §4.3). The archived v3 layout avoided that with power-of-two message regions containing the pad images.
With the same level-0 rule (rate ≤ 1/4 including pads), LAY-DP has one fewer level and 8% / 11% / 18% fewer reads
than that layout. With SM-R (v3.3) it still has one fewer level, and reads are equal at 2^16 (5,637 vs 5,638) and
5% / 15% fewer at 2^20 / 2^24 (§13).

---

## 4. Front-end algebra (B0; R03/R05/R07)

Characteristic 2. Sumcheck round `j` binds row coordinate `X_{j−1}`.

**Zero-check polynomial.** `P_τ := eq(τ,·)(ÃzB̃z + C̃z)` (ArkLib `firstVirtual`):
- `deg_{X_i} ≤ 3`;
- `Σ_b P_τ(b) = res̃(τ)`.

**Row combinations.** The vectors `r_M^{pub/w}(α)` are public:
- `a = Ãz(α) = ⟨r_A^pub,x⟩ + ⟨r_A^w,w⟩`; `b` and `c` likewise;
- `E := eq(τ,α)`.

**Front mask** (`3ℓ+1` coins): `M(X) = tail + Σ_j s_j(X_{j−1})∏_{i≥j}X_i`, `s_j(Y) = Σ_{e=1}^3 m_{j,e}Y^e`.
- `Σ M = s_1(1)`; this mask is **not** sum-zero, hence `µ̃` and `ε` are kept.
- Compressed rounds are `observe(masks)`, which is challenge-free (A1).

**Masked sumcheck.**
- `Q = εP_τ + M`.
- The prover sends `(c_{j,0}, c_{j,2}, c_{j,3})`.
- The verifier sets `c_{j,1} := run_{j−1} + c_{j,2} + c_{j,3}` with `run_0 := µ̃`, and ends with `R := run_ℓ`.

**Product gadget.** `T = ρ1 + λa`, `U = ρ2 + λb`, `π = ρ1ρ2`, `σ = ρ1b + ρ2a`.

**Batched claim.** Claims L1, L2 and L3 are batched by `(1, η, η²)` into `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`:
- **`σ1`** on the `msg1` cells, placed by LAY-DP exactly where `W1` places `msg1` (body or overflow). It is 0 on
  pads and zero fill. The values:
  - `w_i ↦ λr_A^w + ηλr_B^w + η²λ²εE r_C^w`;
  - `m_{j,e} ↦ η²λ²α_j^e∏_{i>j}α_i`;
  - `tail ↦ η²λ²`.
- **`σ2`** on the aux cells: `(1, η, η²εE, η²εEλ)`. It is **0 on every fold-mask cell and on every pad `p2`**
  (**INV-1 Z-σ2**; SMR-C5).
- **`µ`** `:= T + λa_pub + η(U+λb_pub) + η²(λ²R + εETU + λ²εEc_pub)`.

Identities I4/I5 hold for arbitrary decoded data (v2 §4).

---

## 5. Back-end algebra: masked fold sumcheck (block SM; [PAPER] per DESIGN §2; [REV-sm])

**Fold conventions.**
- Columns are folded top bit first.
- `X_j` of stage `s` is the column bit bound in fold round `j` (`X_1` is the top bit).
- `fold_θ(cols)[i] = cols[i] + θ(cols[i] + cols[i+m/2])`.

**Stage-`s` mask.** For `μ_s ≥ 1` there are `2μ_s` coins `M_s = (m_1, m_{2,1}, m_{2,2}, …, m_{μ,1}, m_{μ,2}, tail)`.
For `μ_s = 0` there are no coins and no mask.
- `s_1(Y) := m_1(Y² + Y)` and `s_j(Y) := m_{j,1}Y + m_{j,2}Y²` for `j ≥ 2`;
- `M_s(X) := tail + Σ_{j=1}^{μ} s_j(X_j)·∏_{l>j} X_l`.

**Stage polynomial.** `G_s(X) := ⟨F_X, k_X⟩ + M_s(X) + c_s·X_1⋯X_μ`.
- `F_X` and `k_X` are the multilinear extensions, over the column index, of the stage oracle's coefficient columns
  and of the kernel columns.
- `c_s := ⟨f2, σ2^{(s)}⟩` is the **hidden constant**.
- `deg ≤ 2` in each variable.

**Messages.**
- Round `j` sends `(c0, c2)` of `h_j(Y) = Σ_{b∈{0,1}^{μ−j}} G_s(θ_{<j}, Y, b)`.
- The verifier sets `c1 := run + c2` (char 2: `h(0)+h(1) = c1+c2`) and `run := h(θ_j)`.

**SM1 (sum zero; used only at the stage start, SMR-C4).**
- In characteristic 2, `Σ_{b∈{0,1}^μ} M_s(b) = 0` for **every** coin value. Hence
  `Σ_b [M'_s(b) + c'·∏b] = c'` for every decoded (possibly malicious) mask.
- So the stage-start claim `D_{s,0}` equals the **unmasked** claim `⟨v,k⟩ + ⟨D2,σ2⟩ = run`.
- Within a stage, `h*(0)+h*(1)` is the generic sumcheck partial-sum identity; SM1 is not needed there.
- Evidence:
  - [LEAN-scratch] `G03RS.SmallMask.{sum_mask_eq_zero, stage_sum}`;
  - [LEAN-scratch] the reviewer's `G03SMR.{foldMask_cube_sum, stage_start_mask_plus_constant}`, for every `μ ≥ 1`
    over any char-2 commutative ring;
  - the constraint `s_1(1) = 0` is load-bearing: `sum_mask_general_ne` and the reviewer's `unconstrained_cube_sum`;
    with a general `s_1`, a false claim passes for every `θ` (reviewer S2, 16/16);
  - [COMP] SM1.

**SM2 (partial sums).** `Σ_{b∈{0,1}^{μ−j}} M_s(θ_{<j}, Y, b) = s_j(Y) + Y·R_{j−1} + [j<μ]s_{j+1}(1) + [j=μ]tail`, with
`R_{j−1} = Σ_{i<j} s_i(θ_i)∏_{i<l<j}θ_l`. Evidence: [PAPER], [COMP] SM1, reviewer A2.

**SM3 (observation bijection).**
- The transmitted mask coefficients are:
  - `c0` of round `j`: `s_{j+1}(1)` (for `j < μ`) or `tail` (for `j = μ`);
  - `c2` of round `j`: `m_1` (for `j = 1`) or `m_{j,2}` (for `j ≥ 2`).
- This is a linear bijection `F^{2μ} → F^{2μ}`, independent of the challenges.
- The hidden constant and `R_{j−1}` touch **only the unsent `c1`** (SMR-C6).
- Evidence: [PAPER], [COMP] SM1, reviewer A3–A5.

**After the stage's folds.** The claim is `⟨v,k'⟩ + M_s(θ) + c_s∏θ = run`. The verifier absorbs the hidden part by
setting `σ2^{(s+1)} := (∏_jθ_{s,j})·σ2^{(s)} + coeff(M_s(θ))` on the `M_s` cells, with coefficients:
- `m_1 ↦ (θ_1²+θ_1)∏_{l>1}θ_l`;
- `m_{j,1} ↦ θ_j∏_{l>j}θ_l`;
- `m_{j,2} ↦ θ_j²∏_{l>j}θ_l`;
- `tail ↦ 1`.

The claim becomes `⟨v,k'⟩ + ⟨f2,σ2^{(s+1)}⟩ = run`. A stage with `μ_s = 0` leaves `σ2` and `run` unchanged.

**Switch** (`s < S−1`):
- `O_{s+1} := Enc^{m_{s+1}}_{s+1}` of the LAY-DP columns `(body_c ‖ fresh p_{s+1,c} ‖ carried_c)` of `v`.
- Challenge `(Q_s ∈ (Fin n_s)^{t_s}, ζ_s ∈ F^{t_s})`.
- `z_q := Σ_c eqw(θ_s)_c·O_s[Q_q][c]` (the read row, folded).
- The new kernel is the LAY-DP image of `k' + Σ_qζ_qBas_s(Q_q)`, with zero on the fresh pads.
- `run += Σ_qζ_qz_q`.

**Blinded terminal** (after the last stage's folds):
- the prover sends `G_a := Enc_{S−1}(g_a)` (`g_a ∈ F^{N_S}`), `G2 := Enc_2(g2)` and `µ' := ⟨g_a,k'⟩ + ⟨g2,σ2⟩`;
- challenge `γ`;
- the prover sends `u_a := g_a + γv^{(S)}` and `u2 := g2 + γf2`;
- challenge `(Q_{S−1}, S2)`.

### 5.INV Frozen design invariants (block INV; `SOUNDNESS_SMALLMASK.md` §7; REVIEW P-c, C5)

These are part of the construction, not obstructions. Each one is consumed by a named step, and changing it reopens
that step. The labels INV-n avoid a clash with the front-end identities I4/I5.

| id | invariant | fixed in | consumed by |
|---|---|---|---|
| **INV-1 Z-σ2** | The initial `σ2` is zero on every fold-mask cell and on every pad `p2` of `W2`. | §4 | `C_η ≡ D_{0,0}` (§8.2). Otherwise the `η` row (front-end identity I4) must be re-derived. |
| **INV-2 mask shape** | `s_1(Y) = m_1(Y²+Y)` exactly, and `s_j(Y) = m_{j,1}Y + m_{j,2}Y²` for `j ≥ 2`. A `μ_s = 0` stage has no mask and no tail coin. The verifier's `σ2` update evaluates `M_s(θ)` in this parameterization. | §5 | SM1, hence a mask-free stage start for malicious coins. |
| **INV-3 ordering** | `W2` (all mask cells) before every fold challenge; `O_{s+1}` before `(Q_s,ζ_s)`; `G_a, G2, µ'` after every fold challenge and before `γ`; `u_a, u2` before the queries. | §6 | Theorems F^sm, SW and N6′, and TERM. [LEAN-scratch] `SmallMaskSchedule.{lam_index, fold_index_ge, fold_index_lt_blind}`. Necessity: `rs_smallmask` SM-C′ and reviewer S3 (late masks pass for every `θ`). |
| **INV-4 PAD-K** | A-radius with the padded `K_s = B_s+κ_s+C_s` and the enlarged `K2`. The kernel is zero on fresh pads. | §2.2, §3.3 | uniqueness of `dec(O_{s+1})` and `dec(W2)`; the agreement counts `A_s` in SWITCH and TERM |
| **INV-5 LAST-1** | Every stage binds all its column bits, so the last stage is fully folded. | §2.2 A-fold | N6′ at width 1 |
| **INV-6 with replacement** | `Q_s` and `S2` are sampled with replacement; repeats and zero challenges are counted. | §6 | I01 `card_queries_le`; SWITCH, TERM |
| **INV-7 affine offset** (privacy) | Every level code uses the affine domain `β_{d_s} + span(β_{<d_s})` with `d_s ≤ e−1`, and O1 holds. | §2.2 A-domain, §3.3 | PAD(s) for high pads (SMR-C3/C8; SM10 and reviewer L1b negative controls) |

---

## 6. Coins, challenges, rounds, proof strings ([PROP])

**Prover coins** (uniform, independent):
- front masks `F^{3ℓ+1}`;
- `(ρ1, ρ2) ∈ F²`;
- pads `p_s ∈ F^{m_s×κ_s}` for every `s = 0..S−1`;
- fold-mask coins `M_s ∈ F^{2μ_s}`;
- `p2 ∈ F^{κ2}`, `g_a ∈ F^{N_S}` and `g2 ∈ F^{K2}`.

**Rounds** (one string, then one challenge; `rounds = ℓ + 5 + Σ_sμ_s + S`):

| round | prover string (cells) | challenge (uniform; zero allowed) |
|---|---|---|
| 1 | `W1` (`m0n0`) | `τ ∈ F^ℓ` |
| 2 | `µ̃` (1) | `ε ∈ F` |
| 2+j, j ≤ ℓ | `(c_{j,0},c_{j,2},c_{j,3})` (3) | `α_j ∈ F` |
| ℓ+3 | `W2` (`n2`) | `λ ∈ F` |
| ℓ+4 | `(T,U)` (2) | `η ∈ F` |
| fold `(s,j)`, all stages in order | `(c0,c2)` (2) | `θ_{s,j} ∈ F` |
| switch `s < S−1` (after stage `s`'s folds) | `O_{s+1}` (`m_{s+1}n_{s+1}`) | `(Q_s ∈ (Fin n_s)^{t_s}, ζ_s ∈ F^{t_s})` |
| blinders | `G_a ‖ G2 ‖ µ'` (`n_{S−1}+n2+1`) | `γ ∈ F` |
| terminal | `u_a ‖ u2` (`N_S + K2`) | `(Q_{S−1} ∈ (Fin n_{S−1})^{t_{S−1}}, S2 ∈ (Fin n2)^{t2})` |

- Outside `1..rounds`: `Rand := PUnit` and `len := 0`.
- Queries are drawn with replacement (INV-6).
- The order is load-bearing (INV-3).

---

## 7. Algorithms (B01 pseudocode level)

### 7.1 Honest prover `P^sm`
```
R1..Rℓ+4  as B0 (v2 §6), with W1 := Enc^{m0}_0(LAY-DP columns of (msg1, p_0)) and
          W2 := Enc_2(p2 ‖ ρ1, ρ2, ρ1ρ2, ρ1 b + ρ2 a ‖ M_0 ‖ … ‖ M_{S−1})
post-η    σ1 (m0 × K0, LAY-DP placement), σ2, µ;  F := f1 columns;  k := σ1;  c := ⟨f2, σ2⟩
for s = 0..S−1:
   for j = 1..μ_s:   h_j(Y) := Σ_{i<m/2} ⟨F_i+Y(F_i+F_{i+m/2}), k_i+Y(k_i+k_{i+m/2})⟩ + SM2-mask terms + c·∏θ_{<j}·Y
                     send (c0, c2);  receive θ;  F := fold_θ(F);  k := fold_θ(k)
   σ2 := (∏θ)σ2 + coeff(M_s(θ));  c := ⟨f2, σ2⟩;  v := F_0;  k' := k_0
   if s < S−1:  cols := LAY-DP(v, p_{s+1});  send O_{s+1} := Enc^{m_{s+1}}(cols)
                receive (Q_s, ζ_s);  F := cols;  k := LAY-DP(k' + Σ_q ζ_q Bas_s(Q_q), zero pads)
send G_a := Enc_{S−1}(g_a), G2 := Enc_2(g2), µ' := ⟨g_a,k'⟩ + ⟨g2,σ2⟩;  receive γ
send u_a := g_a + γ v,  u2 := g2 + γ f2
```

### 7.2 Verifier `V^sm`: non-adaptive read list and decision

**Read list** (a function of `ρ` only):
1. `µ̃`, the `3ℓ` front round cells and `(T, U)`.
2. Every fold `(c0, c2)`.
3. For each `s` and `q ∈ Q_s`, row `q` of `O_s` (`m_s` cells; `Π_1` for `s = 0`).
4. `µ'`, and all of `u_a` and `u2`.
5. `G_a[q]` for `q ∈ Q_{S−1}`.
6. `W2[x]` and `G2[x]` for `x ∈ S2`.

Nothing else is read.

```
R := run_ℓ (front);  σ1, σ2, µ from (x, cs, ρ, T, U, R);  run := µ;  k := σ1
for s = 0..S−1:
   for j: c1 := run + c2;  run := c0 + c1 θ + c2 θ²;  k := fold_θ(k)
   σ2 := (∏θ)σ2 + coeff(M_s(θ));  k' := k_0;  z_q := Σ_c eqw(θ_s)_c · O_s[Q_q][c]
   if s < S−1:  run += Σ_q ζ_q z_q;  k := LAY-DP(k' + Σ_q ζ_q Bas_s(Q_q), zero pads)   // factored form: §12.4
accept iff  ⟨u_a, k'⟩ + ⟨u2, σ2⟩ = µ' + γ·run
       and  ∀ q ∈ Q_{S−1}:  ⟨u_a, Bas_{S−1}(q)⟩ = G_a[q] + γ·z_q
       and  ∀ x ∈ S2:       ⟨u2, Bas_2(x)⟩ = G2[x] + γ·W2[x]
```

**Query complexity** (distinct cells per string):
- `W1`: `m0|set Q0|`. `µ̃`: 1. Front rounds: 3. `W2`: `|set S2|`. `(T,U)`: 2. Fold strings: 2.
- `O_s` (`s ≥ 1`): `m_s|set Q_s|`.
- Blinder string: `|set Q_{S−1}| + |set S2| + 1`.
- Terminal: `N_S + K2`.

### 7.3 Extractor `E_B` (decodes `W1` only; D-4 applied; `wpart` for LAY-DP)
```
E_B(x, Π, ()):   reads ONLY Π_1 (W1); no challenges, no coins, no relation
  for each column c: y_c := (Π_1[x·m0+c])_x;
     f_c := UniqueRSDecode(L_0, y_c, K0, e) with e = ⌊δ0 n0⌋     // FAIL branch; explicit check deg f_c < K0
  if FAIL, or |{x : ∀c f_c(L_0(x)) = y_c[x]}| < n0(1−δ0): return 0
  V_c := NovelCoefficients(f_c)
  msg1 := concat_c V_c[0, B_0)  ‖  concat_c V_c[B_0+κ0, K0)       // bodies, then overflow (LAY-DP)
  return msg1[0..q)
```

- **Agreement (AGR):** `dec(Π_1) = some V ⇒ E_B = wpart(V)`. It follows from decoder completeness at any
  `e ∈ [⌊δ0n0⌋, (n0−K0)/2]` (`SOUNDNESS.md` §2). Decoder facts are [EST]: ArkLib `BerlekampWelch.decoder_eq_some`.
- **Changed only in `wpart`.** The extractor is otherwise the same as in v2/v3 (`SOUNDNESS_SMALLMASK.md` §3; REVIEW
  §3.4). `wpart` now selects the body and overflow positions of LAY-DP instead of the pad-first suffix.
- **Lean instance:** Berlekamp–Welch. **B01:** Gao, `O(n0²)` per column.
- **Cost:** `O(m0·n0²) + O(m0K0 log K0)`, deterministic, no search.
- **Round 1** still pays for extraction (`≤ ℓ/|F|`).
- **Open policy item:** the D-4 adapter (§19.2).

### 7.4 Simulator `S^sm` (explicit; witness-free; no rejection)
```
S^sm(x; ρ, Y):  Y = (T_sc ∈ F^{3ℓ+1}, (T,U) ∈ F², for each s one row in F^{m_s} per distinct q ∈ Q_s,
                     all fold (c0,c2), W2 cells at set S2, u_a ∈ F^{N_S}, u2 ∈ F^{K2})       // uniform
  run the verifier's own computation on these cells → run, k', σ2, z_q
  G_a[q] := ⟨u_a, Bas_{S−1}(q)⟩ + γ z_q   (q ∈ Q_{S−1});   G2[x] := ⟨u2, Bas_2(x)⟩ + γ W2[x]   (x ∈ S2)
  µ' := ⟨u_a, k'⟩ + ⟨u2, σ2⟩ + γ·run
  return (x, ρ, answers of V's read program on this virtual proof)
```

The reviewer's independent `sim_run` matches `S^sm` exactly (REVIEW §6b).

**Cost:** the verifier's work plus `O(Σ_s m_st_s + t_{S−1}N_S + t2K2)` samples and arithmetic.

---

## 8. Soundness (route R2; named extractor; unique decoding)

### 8.1 Extractor: §7.3. `Valid :⇔ cs.Sat x (E_B x Π ())`.

### 8.2 Claim at every arrow ([PAPER]; [REV-sm] REVIEW §3.1)

`D1 := dec^{m0}_0(W1)` and `D2 := dec_2(W2)`. `D2` carries the decoded aux and the decoded mask coins `M'_s`.

**Front end, v2 claims** (unchanged):
- `C_1`: `D1 ≠ none ∧ res̃_{x,w'}(τ) = 0`;
- `C_2`: `D1 ≠ none ∧ Σ_b Q'(b) = µ̃`;
- `C_{2+j}`: the partial sums;
- `C_λ`: `Φ'(λ) = 0`;
- `C_η`: `D1, D2 ≠ none ∧ ⟨D1,σ1⟩+⟨D2,σ2⟩ = µ`.

**Back end** (blocks FOLD, SWITCH). For `0 ≤ j ≤ μ_s`, let `O_s^{(j)}` be the `j`-fold of `O_s`,
`c'_s := ⟨D2, σ2^{(s)}⟩`, and

    PS_{s,j}(v) := Σ_{b∈{0,1}^{μ_s−j}} [⟨v_b, k^{(s,j)}_b⟩ + M'_s(θ_{≤j}, b) + c'_s·θ_1⋯θ_j·b_1⋯b_{μ_s−j}]
    D_{s,j} :≡ D2 ≠ none ∧ ∃v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ PS_{s,j}(v) = run_{s,j}

The chain then runs as follows.
- **Stage start** (SM1, INV-1): `D_{s,0} ≡ D2 ≠ none ∧ ∃v Close(Enc v, O_s) ∧ ⟨v,k^{(s,0)}⟩ + c'_s = run`, the
  unmasked claim. In particular `D_{0,0} ≡ C_η`, so there is no transition between `η` and stage 0.
- **`μ_s = 0`:** `D_{s,0}` is `⟨v,k⟩ + ⟨D2,σ2⟩ = run` and is also the stage's last claim.
- **Padded switch claim** (after `(Q_s, ζ_s)`; SMR-C5):

      D_{s+1,0} :≡ D2 ≠ none ∧ ∃V, Close^{m_{s+1}}_{δ_{s+1}}(Enc V, O_{s+1})
                   ∧ ⟨V, LAY-DP(k' + Σ_q ζ_q Bas_s(Q_q), zero pads)⟩ + c'_{s+1} = run + Σ_q ζ_q z_q,

  The pad cells of `V` are unconstrained, because the kernel is zero there (INV-4).
- **After the last stage** (INV-5):

      C_γ :≡ ∃ v_a v2, Close_{δ_{S−1}}(Enc_{S−1} v_a, G_a + γF_{S−1}) ∧ Close_{δ2}(Enc_2 v2, G2 + γW2)
             ∧ ⟨v_a,k'⟩ + ⟨v2,σ2⟩ = µ' + γ·run,

  where `F_{S−1} := Σ_c eqw(θ_{S−1})_c·col_c(O_{S−1})` is the fully folded single-column virtual word.
- **Then `decision`.**

**Bad events and state.**
- `bad_0 := C_1` and `bad_j := ¬C_j ∧ C_{j+1}` along the chain.
- State: `nativeState(chainBad C)` with `Valid :⇔ Sat(x, E_B Π)`.
- The laws `empty`, the first-round law, `proverMoves` and `full` hold as in `SOUNDNESS.md` §3.2.

**Terminal law.** Accept implies some `bad_j` ([LEAN-scratch] `terminalLaw_of_chain`). Composition uses
`knowledgeSound_of_claimChain`. Both are schedule-independent; the reviewer re-ran them verbatim as
`ChainLawSM.lean`.

**Far or malformed objects:**
- `W1` far: `D_{0,0}` is false, first charged at the first stage-0 fold (interleaved CA).
- `W2` far: every `D_{s,j}` is false, first charged at `γ`.
- Far `O_s^{(j)}`: fold CA.
- Far `O_{s+1}`: the switch's bad event is empty.
- Arbitrary pads, carried tails and decoded mask cells are absorbed by INV-2, INV-4 and SM1.

### 8.3 Per-round bounds (blocks FOLD, SWITCH, GAMMA, TERM)

Fixed prefix; `¬Valid` is used only in round 1; lifted by I01. Notation:
- `A := ⌈(1−δ)n⌉ − 1`, computed with the padded `K` (INV-4);
- `e_s(w)` is the CA count of HYP-CA for level `s`'s code at width `w`. It satisfies `e_s(w) ≤ n_s` under ArkLib
  route U at factor 1, and `e_s(w) ≤ w·n_s` under the G-4 column-union fallback.

| round | proved per-round `κ` (case split) | profile ledger, used in §13 (≥ left) | block, statement | status |
|---|---|---|---|---|
| τ | `ℓ/|F|` | same | Schwartz–Zippel; also pays for extraction | [REV] B0 |
| ε | `1/|F|` | same | degree 1 | [REV] |
| α_j | `3/|F|` | same | compressed cubic | [REV] |
| λ, η | `2/|F|` each | same | front-end identities I5, I4 | [REV] |
| fold `(s,j)` | `max(e_s(m_s/2^j), 2)/|F|` | `(n_s + 2)/|F|` | **FOLD**, Theorem F^sm | [PAPER] + [REV-sm] (reviewer S1: CA term reaches 4 > 2, root term 2 attained) + [COMP] SM6, `rs_smallmask` SM-C |
| switch `s < S−1` | `(A_s/n_s)^{t_s}(1 − 1/|F|) + 1/|F|` | `(1−δ_s)^{t_s} + 1/|F|` | **SWITCH**, Theorem SW with pads | [PAPER] + [REV-sm] (S5: bound attained; pad cells never change the claim) + [COMP] `rs_smallmask` SM-D |
| blinders → `γ` | `max(e_{S−1}(1), e_2(1), 1)/|F|` | `(n_{S−1} + n2 + 1)/|F|` | **GAMMA**, Lemma N6′ | [PAPER] + [REV-sm] (S4) + [COMP] `rs_smallmask` SM-E |
| terminal | `max((A_{S−1}/n_{S−1})^{t_{S−1}}, (A_2/n_2)^{t_2})` | `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})` | **TERM** | [PAPER] + [REV-sm] (S6: bound attained) + [COMP] `rs_smallmask` SM-F |

**Theorem F^sm (masked fold round `(s,j)`; wording per SMR-C4).**
- *Prefix-fixed objects:*
  - `O := O_s^{(j−1)}`;
  - the kernel;
  - `M'_s` and `c'_s` (from `W2` and earlier challenges, INV-3);
  - `run`;
  - the current `(c0, c2)`.
- *Claim:* if `¬D_{s,j−1}`, then `#{θ : D_{s,j}} ≤ max(e_s(m_s/2^j), 2)`.
- *Proof, `D2 = none`:* the claim is false.
- *Proof, `O` far:* a close `fold_θ O` is CA-bad for the line `(lo, lo+hi)`.
- *Proof, `O` close to `v`:* then `dec(fold_θ O) = fold_θ v`. The true round polynomial `h*`, with the decoded coins
  in SM2, has degree ≤ 2 and prefix-fixed coefficients. By the **generic partial-sum identity**,
  `h*(0) + h*(1) = PS_{s,j−1}(v) ≠ run = h(0) + h(1)`, so `h* ≠ h`, which has ≤ 2 roots (I01
  `card_fiber_le_natDegree`).
- SM1 enters only through the stage-start identification of `D_{s,0}` (§8.2).

**Theorem SW with pads (switch `s → s+1`).**
- If `dec(O_{s+1}) = V` (unique at the padded `K_{s+1}`), let `v'` be the level-`s` vector that LAY-DP places in
  `V`'s body and carried cells.
- `D_{s+1,0} ⇔ a + Σ_q ζ_q r_q = 0`, where:
  - `a := ⟨v',k'⟩ + c'_{s+1} + run`;
  - `r_q := Enc_s(v')[Q_q] + F_s[Q_q]`.
- `SOUNDNESS.md` Theorem SW applies verbatim and gives the exact value `[a=0]·p + (1−p)/|F|`.

**Lemma N6′ (exact hypotheses; SMR-C5; REVIEW §3.3 agrees).**
- *Codes:* `C_a = Enc_{S−1}(F^{K_{S−1}})` and `C_b = Enc_2(F^{K2})` are injective linear codes.
- *Radii:* unique decoding `2⌊δn⌋ < n − K + 1` at the padded `K_{S−1}` and the enlarged `K2`.
- *CA:* HYP-CA **at width 1** with counts `e_a, e_b`, via ArkLib `rs_mcaError_le_of_le_relUDR` through bridges T2(i),
  (iii), (iv) at width 1, plus C01. **No interleaving theorem is needed.**
- *Prefix-fixed:* `G_a, G2, µ', W2, O_{S−1}, θ_{S−1}` (hence `F_{S−1}`), `k', σ2, run`.
- *Challenge:* `γ` uniform on `F`, zero included.
- *Hypothesis `¬D`:* there are no `v, v2` with `Close(Enc v, F_{S−1})`, `Close(Enc v2, W2)` and
  `⟨v,k'⟩ + ⟨v2,σ2⟩ = run`. This is exactly `¬D_{S−1,μ_{S−1}}`.
- *Claim:*
  `#{γ : C_γ} ≤ max(e_a·[(G_a,F) not jointly close], e_b·[(G2,W2) not jointly close], [both jointly close])`.
  That is `≤ max(e_a, e_b, 1)`, and `≤ min(e_a, e_b)` if neither pair is jointly close.
- *Note on z-lean:* `MCA_unique_decoding_bound` (width 1) would apply only at the stricter `3δn < d`, which the
  relUDR radii violate.

**TERM.**
- If the linear check passes, `¬C_γ` implies that `Enc u_a` vs `G_a+γF_{S−1}`, or `Enc_2 u2` vs `G2+γW2`, agrees on
  at most `A` rows.
- Which one fails is prefix-determined.
- I01 `card_queries_le` on that coordinate gives the row bound. No uniqueness is needed.

**Proposed contract-facing ledger** ([PROP]): the **profile-ledger column**. Its front end totals `(4ℓ+5)/|F|`. It
dominates the proved column term by term, so the Lean proofs may establish the case-split column and weaken, and
every §13 verdict holds a fortiori.

**Fallback ledger (G-4, user-level):** the fold rows use `e_s(m_s/2^j) ≤ (m_s/2^j)·n_s`. GAMMA uses width 1, so its
factor is 1 either way.

### 8.4 Named target (v3.2.1: citation per `evidence/G04_final/G04_FINAL.md` §7)
G06's `KnowledgeSoundWith π R κ Unit E_B (nativeState(chainBad C))` (`evidence/G04_final/NamedExtractor.lean`;
`Iff.rfl` with `IOP.KnowledgeSound`; on the capstone type `knowledgeWithFor`, `TargetForm.lean`). S06 proves it via
`G04Final.knowledgeSoundWith_EB_of_claimChain`, the named form of `G03RS.knowledgeSound_of_claimChain` routed through
I01 `rbr_round_condProb_le_of_fiber`, together with `round1_of_anaDec` and `extractCore_eq_anaDec`. `wpart` is
`G04FinalDP.wpartDP`. `Targets.knowledgeFor` follows by `knowledgeFor_of_knowledgeWithFor` ([LEAN-scratch]).

`wpart` (§7.3) and the `σ1` placement (§4) must use **one** frozen LAY-DP index map (producer G05/O11;
`G04_FINAL.md` §3.3).

### 8.5 Retained-oracle invariants (restating INV-3 and INV-4)
- `W1` (round 1) and `W2` (round ℓ+3, with all fold-mask coins) are fixed before every fold challenge.
- `O_{s+1}` is fixed before `(Q_s, ζ_s)`.
- `G_a`, `G2` and `µ'` are fixed before `γ`.
- All claims use the same decodings `D1` and `D2`. Far cases are charged to CA events.
- The verifier reads each oracle only at its own level's query set.

---

## 9. HVZK (block PRIV; [PAPER]; **[REV-sm] ACCEPT**, REVIEW §2)

**Core vector:**

    Y := (T_sc, (T,U), for s = 0..S−1: [rows of O_s at set Q_s, (c0,c2)_{s,1..μ_s}], W2 cells at set S2, u_a, u2)

**Triangular order of the coins:** `front masks, (ρ1,ρ2), p_0, M_0, p_1, M_1, …, p_{S−1}, M_{S−1}, p2, g_a, g2`.

| block of `Y` | coins | map (onto its range, for every challenge value) | shift depends on (SMR-C6) |
|---|---|---|---|
| `T_sc` | front masks | `observe`, a bijection (A1, [EST-local] `Mask.Proofs.observation_bijective`) | `w`, `ρ` |
| `(T,U)` | `(ρ1,ρ2)` | translation | `w`, `ρ` |
| `O_s` rows at `set Q_s` | `p_s` | surjective per column by PAD(s) (LAY-DP high pads, affine domain) | body and carried cells of `O_s`: `w`, front masks, `p_{<s}` |
| `(c0,c2)_{s,·}` | `M_s` | bijection by SM3 | the `⟨F_X,k_X⟩` partial sums of the body and carried cells (`w`, front masks, `p_{<s}`). The kernel is zero on `p_s`. The hidden constant `c_s` is **not** a shift: it touches only the unsent `c1`. |
| `W2` at `set S2` | `p2` | surjective (pad-first) | `(ρ1,ρ2)`; `w` through `π, σ`; all `M_s` |
| `u_a` | `g_a` | translation | `v^{(S)}` |
| `u2` | `g2` | translation | `f2` |

So `Y` is uniform on its range for every `w`. The **L-TRI** form follows PRIVACY F2: `prob_product` (public in
`Bizook/Capstone/Work/M00.lean`) plus `prob_masked_surjective`, or an ordered chain of `prob_adaptive_joint_mask`.

**Every other read cell is `Ψ(x, ρ, Y)`:**
- `run`, `σ2`, `k'` and `z_q` are verifier computations;
- `G_a[q] = Enc(u_a)[q] + γz_q` and `G2[x] = Enc_2(u2)[x] + γW2[x]`;
- `µ' = ⟨u_a,k'⟩ + ⟨u2,σ2⟩ + γ·run`, by the final-claim identity for satisfying `w` (L-COMP, PRIVACY F4).

The simulator (§7.4) samples `Y`, and averaging over `ρ` gives `ζ = 0`.

**Structural hypotheses** (REVIEW P-c):
- the kernel is zero on fresh pads at every level (INV-4);
- `σ2` is initially zero on `p2` and on all mask cells (INV-1);
- every level code uses the affine domain (INV-7).

**Per-level budgets** (frozen hypotheses; intermediate oracles are NOT freely readable). Each level's pads are
exposed directly only at that level; their images are absorbed by `p_{s+1}`, `M_{s+1}` and `g_a`, so nothing
accumulates (REVIEW §2.1).
- `|set Q_s| ≤ κ_s` for every `s`. `G_a` is read at `Q_{S−1}`.
- `|set S2| ≤ κ2`, with `W2` and `G2` read at the same positions.

**Read criterion** (PRIVACY F1): an additional read is safe iff, for every `ρ`, it is a function of `(x, ρ, Y)`.

Known violations, each a leak in the review's controls:
- any `O_s` row outside `Q_s`;
- any `W2` or `G2` cell outside `S2`;
- a `G_a` cell outside `Q_{S−1}` when `γ ≠ 0`;
- `M(α)`, `M_s(θ)`, `c_s`, aux entries, `⟨f2,σ2⟩`;
- folded pad values;
- out-of-domain values.

Revealing `c1` is harmless (reviewer P1).

**Marginal versus joint.** With one extra `O_1` row, every per-string marginal is witness-independent but the joint
law is not (reviewer F1: the smallest leaking set has 4 strings). Only the joint triangular argument certifies the
design.

**[COMP] evidence:**
- SM4: v3 layout.
- SM9: LAY-DP, including high pads at level 0, level-0 overflow and a `μ_s = 0` stage; `real(w1) = real(w2) = sim`
  exactly.
- SM10: controls. Extra rows, `κ1` below the reads, no masks, no blinder, and a **linear** domain at level 0 or 1
  each change the law. The same rows on the affine domain do not.
- Reviewer: 310 exact-law cases in two layouts and 13 negative controls.

### 9.R Privacy-review findings (filled in v3.2)

**Review:** `evidence/G03_smallmask_review/REVIEW.md` (`8ffc15f5…`).
- **Verdict:** ACCEPT WITH CORRECTIONS. Privacy ACCEPT, soundness ACCEPT, layout and costs ACCEPT WITH
  CORRECTIONS.
- **Agreement:** it agrees with `SOUNDNESS_SMALLMASK.md` on every comparable point (REVIEW §6a).
- **Re-run:** the coordinator re-ran the review's Lean (`SmallMaskSM1.lean`, `ChainLawSM.lean`; standard axioms)
  and scripts.
- **Class:** cited here as **review evidence**, not as proof.

| finding | reviewer's class | block | applied in v3.2 |
|---|---|---|---|
| SMR-C1 round count | correction (DESIGN) | §0, §6 | Already correct in this SPEC; confirmed by the reviewer's Lean `smallmask_rounds_eq`. |
| SMR-C2 stage tables | correction (DESIGN §5) | §13 | Padded `K` values throughout. At 2^20: `(65659, 2^19, 123), (4228, 2^15, 124), (403, 2^11, 138)`. |
| SMR-C3 layout fails FC-7 | correction (substantive) | LAY-DP §3.3, §12.4, §13 | The exact-reshape + dense-pad layout is adopted as proposed, with high pads at every level including level 0. |
| SMR-C4 FOLD wording | correction | §5 SM1, §8.3 F^sm | SM1 is used only at the stage start; each round uses the generic partial-sum identity. |
| SMR-C5 statements | correction | §3.2, §4, §8.2, §8.3 | `C_γ` and N6′ hypotheses; the padded switch claim; `μ_s = 0` (no mask, no tail coin); `σ2` zero on `p2` and on mask cells. |
| SMR-C6 shifts | correction | §9 table | `c` is not a shift of `(c0,c2)`. The `W2` shift depends on `w`. |
| SMR-C7 overhead | correction | §0, §12.5 | v3.2: 0.52× is relative to the full mask, and power-of-two rounding gives ×2.00 at level 0 at 2^16 and 2^20. **v3.3:** SM-R adopted by user decision; level 0 is ×1.00 and there is no caveat. |
| SMR-C8 PAD hypotheses | correction | §3.3 PAD, INV-7 | `affine_highPad_uniform` with its hypotheses. The affine offset is load-bearing. |
| SMR-C9 leaf hiding | correction (compiled layer) | §17 | Every oracle needs hiding leaves. |
| P-a | harmless over-statement | §9 | same as SMR-C6 |
| P-b | hypothesis gap in the citation | §3.3 | same as SMR-C8 |
| P-c | statement to add | §9, INV-1/4/7 | added |
| S-a | wording | §8.3 | same as SMR-C4 |
| S-b | statements to add | §8.2 | same as SMR-C5 |
| §7 items 1–10 | choices for the owner or user | §19.2, §19.3 | Item 1 is decided as a technical default (LAY-DP, FC-7). Item 9 is recorded (§17). The rest are kept open or recorded without decision. |

---

## 10. (reserved; numbering kept aligned with v2)

---

## 11. Completeness ([PAPER] + [COMP] SM8, SM2)

For `Sat(x,w)`:
- **Front end:** as B0, giving `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`. LAY-DP places `σ1` where it places `msg1`.
- **Fold rounds:** each honest stage message is the true `h_j`. By SM1, `run` tracks `Σ⟨F,k⟩ + c_s`.
- **Switches:** honest `O_{s+1}` is the LAY-DP image of `v` plus pads, and `z_q = Enc_s(v)[Q_q]`, so the batched
  claim holds for every `ζ`. The kernel is zero on pads.
- **Terminal:** `⟨u_a,k'⟩ + ⟨u2,σ2⟩ = µ' + γ·run`, and the spot checks hold by linearity.

`prob = 1`. [COMP] SM8: 32/32 (4 LAY-DP schedules, including level-0 overflow, a `μ_s = 0` stage and `S = 1`;
4 query patterns; 2 witnesses).

---

## 12. Efficiency (paper formulas for B01; query and error bounds remain main-track)

### 12.1 Cost model
- `M`/`A` field operations.
- Sparse `idx` with `nnz` entries (D-5).
- `Enc(n,K) ≤ (n/2)⌈log₂K⌉·M + n⌈log₂K⌉·A` (LCH14; `FFT.transform_eq_encode`).
- `PtEval(K) ≈ K·M + O(log²K)`.

### 12.2 Formulas (exact; [COMP] SM3, SM8)
- **Oracle cells:** `m0n0 + n2 + Σ_{s=1}^{S−1} m_sn_s + n_{S−1} + n2`.
- **Message cells (explicit):** `3ℓ + 3 + 2Σ_sμ_s + 1 + N_S + K2`.
- **Distinct reads:** `Q ≤ 3ℓ + 3 + 2Σ_sμ_s + Σ_s m_st_s + 1 + N_S + K2 + t_{S−1} + 2t2`.
- **Rounds:** `ℓ + 5 + Σ_sμ_s + S`.
- **Prover coins:** `3ℓ + 3 + Σ_s(m_sκ_s + 2μ_s) + κ2 + N_S + K2`. For Profile SM v3.4: 5,376 / 5,642 / 6,144 / 7,084 / 7,420 / 7,668 / 8,113 / 9,048 / 9,484 at 2^16 … 2^24.
- **Verifier randomness:** `2ℓ + 3 + Σμ + 1 + Σ_{s<S−1} t_s` field elements, plus `Σ_s t_s + t2` indices.

### 12.3 Prover work (worst case)
- **Setup:** none required. CSR/CSC of `idx` costs `O(nnz)`.
- **Online:**
  - `3nnz` for `Âz`, `B̂z`, `Ĉz`;
  - `m0·Enc(n0,K0)` for `W1`;
  - `≈16·2^ℓ` for the front sumcheck, and `3nnz + 2^ℓ` for `σ1`;
  - `Enc(n2,K2)` for `W2`;
  - `Σ_s(4m_sK_s + O(μ_s²))` for the masked folds;
  - `Σ_{s<S−1} t_s·PtEval(K_s)` for the kernel updates;
  - `Σ_{s≥1} m_s·Enc(n_s,K_s)`;
  - `Enc(n_{S−1},N_S) + Enc(n2,K2)` for the blinders.
- **Leading term:** `m0n0⌈log₂K0⌉/2·M`.
- **Exact counts** (B01 v1.1, `evidence/B01/B01.md` `335d4a93…`, §5.2, after its correction O1, 8 instead of 10
  multiplications per front-sumcheck pair): online prover multiplications `P(N)` (+ `2·nnz`) = **3,369,923 /
  63,712,330 / 1,180,585,025** at 2^16 / 2^20 / 2^24.
  - B01's 2^24 column is `smr24` (`λ_q = 102`), not the v3.4 2^24 profile (`smr24fb`, `λ_q = 103`).
  - B01 checks the summary bound `P(N) ≤ 2.5·N·log₂N + 30·N` at its six shapes, `smr24fb` included. Its reads,
    rounds and `(N_S, K2)` equal V04's table.
  - Prover counts for `smr24fb` and for 2^17 / 2^18 / 2^21 / 2^22 are a B01 follow-up (§19.4).

### 12.4 Verifier work and kernel representation (FC-7; block LAY-DP; [PAPER] + [COMP] SM11, reviewer L2)

**`V_in`** (input and index; challenge-dependent, so online):
- `3nnz + O(2^ℓ)` for `r_M(α)`;
- `O(m0K0)` to assemble `σ1` and fold its dense part through every stage (geometric);
- `O(K2)` for `σ2`.

**`V_pf`** (proof-dependent). The kernel is a dense part plus, for each query point `x` of an earlier switch, one
scalar `c_x` meaning `c_x·(basis_j(x))_{j<B_s}` on the current body.
- **At switch `s`, for each `q`:**
  - add the term `(L_s(Q_q), ζ_q)` on the body `[0, B_s)`;
  - add `ζ_q·basis_j(L_s(Q_q))` for `j ∈ [B_s, K_s)` to the dense part. That is `κ_s + C_s` values: `O(κ_s + C_s +
    d_s)` per point.
- **At the next reshape and fold:**
  - Body terms use `basis(c·B_{s+1} + j) = basis(c·B_{s+1})·basis(j)` for `j < B_{s+1}`
    (`LinearCodes.NovelBasis.Pad.basis_block_factor`, `Upstreaming/NovelBasisPad.lean`, [EST-local]). Because the
    reshape is exact (`m_{s+1}B_{s+1} = B_s`), every column is full, so the folded body term is
    `c_x·∏_{h<μ_{s+1}}((1+θ_{(h)}) + θ_{(h)}Ŵ_{log B_{s+1}+h}(x))`, at `O(μ_{s+1})` per point.
  - The dense part (carried cells) is reshaped and folded densely, at `O(κ + C)` per level.
- **At the terminal:** each body term is expanded in `O(B_{S−1})`, and the dense part costs `O(N_S)`.

**Total:**

    V_pf = O(Σ_s t_s(m_s + d_s) + Σ_s t_s·Σ_{s'>s}(μ_{s'} + κ_{s'} + C_{s'}) + (Σ_s t_s)·B_{S−1} + N_S + t2K2 + ℓ + Σμ)

This is independent of `N`, `q` and `nnz` up to `S = O(log N)`.
- Leading-term count (REVIEW §4.3 formula, recomputed in `g03_params`) for Profile SM v3.4: 188,705 / 307,234 /
  203,914 / 198,310 / 264,176 / 390,378 / 257,345 / 250,801 / 339,806 multiplications at 2^16 … 2^24. Bounded
  independently of `N` (at most 390,378).
- The archived v3.2 level-0 rule gives 167,384 / 244,031 / 320,106 at 2^16 / 2^20 / 2^24.
- The DESIGN's pad-first flat layout needs the dense kernel, about `Σ_s t_sK_s` ≈ 0.62M / 8.76M / 140M (FC-7
  fails).
- [COMP] SM11 (this directory): factored = dense at every switch and at the terminal, 12/12, with level-0 overflow
  and a `μ_s = 0` stage. Reviewer L2: 40/40.

### 12.5 Extractor, simulator, ZK overhead (SMR-C7)
- Extractor and simulator: §7.3 and §7.4.
- **ZK overhead (v3.4, SM-R; restated per size).**
  - *Committed coefficient cells* over a pad-free recursion: the pads `Σ_s m_sκ_s`, plus `W2` and `G2` (`K2`
    coefficients each, with `K2 = κ2 + 4 + 2Σμ_s`), plus `G_a` (`N_S`). This is independent of `N` up to `S`.
  - *Oracle cells:*
    - the level-0 oracle is exactly `m0·4B_0`, ×1.00 of a pad-free protocol with the same body at rate 1/4, at every
      size;
    - levels `s ≥ 1` have the same domains as without their fresh pads at 2^16 / 2^17 / 2^20 / 2^21 / 2^24. At
      2^18 / 2^19 / 2^22 / 2^23 the last level doubles from `2^10` to `2^11`, adding 8,192 / 16,384 / 8,192 / 16,384
      cells. v3.3.1 wrongly said "in all profiles";
    - the ZK-only oracles `W2`, `G2` and `G_a` add `2n2 + n_{S−1}` = 4,096 cells.
  - Hence the ZK oracle overhead is 0.005%–1.37% of the oracle (§0), at most a constant `16·2^10 + 4,096` cells.
    That is `1 + o(1)` with no level-0 rounding caveat. The cost of SM-R is a larger `t0` (a lower level-0 radius).

  | level-0 oracle | vs pad-free, same body, rate 1/4 | vs pad-free sized by `⌈N1/m0⌉` (2^16 / 2^20 / 2^24) |
  |---|---|---|
  | **B^sm, SM-R (proposed since v3.3; v3.4 table)** | ×1.00 at every `N` | ×1.00 / ×1.00 / ×0.50 |
  | B^sm, rate ≤ 1/4 including pads (archived v3.2 rule) | ×2.00 / ×2.00 / ×2.00 | ×2.00 / ×2.00 / ×1.00 |
  | full mask E′ (reference) | – | ×4.00 / ×4.00 / ×2.00 |

- The 0.274–0.276× oracle-cell ratio of §0 is against the **full-mask reference**. It is **not** the ZK overhead.

### 12.6 E00 reconciliation
- E00 v2 (`cdfb6cba`), full-mask E′-type headline: reads 8,107 / 10,641 / 13,077 against B0's 66,314 / 1,049,378 /
  16,778,042.
- `e00_costs.out` v1 Part C at `2^20`: 8,610 and B0 1,049,378. v2 of this SPEC misquoted these as 8,611 /
  1,049,388.
- This SPEC's E′ numbers differ from E00's by ≤ 15 reads (the `κ2` convention).
- **E00 FC criteria for `B^sm`** (Profile SM v3.4, 2^16 … 2^24):
  - FC-2 reads: 5,637 / 5,911 / 6,375 / 7,312 / 7,678 / 7,932 / 8,353 / 9,288 / 9,757;
  - FC-3: `E_tot` 622 / 703 / 522 / 522 / 666 / 746 / 536 / 534 / 681 ≤ 1024, and `N_S` 403 / 472 / 273 / 262 / 403 /
    472 / 272 / 262 / 405 ≤ 512;
  - FC-7: met (§12.4);
  - FC-11 / D-3: met under reading (A), the decided Q4 accounting (§13.1).

---

## 13. Profiles (GF(2^128) corollary layer; `g03_params.out` PART SM v3.4; [COMP] exact rationals)

All v3.4 rows: `p = 64`, `N = 2^k`, relUDR, the §2.2 v3.4 rule (`μ_0 = 4`, per-level `μ_s`, `κ_s = t_s`, stop at
`K_s ≤ 512`), and `λ_q` = least in `[101, 129]` meeting `2^-100` under both ledgers.
- They are computed by `g03_params.sm_budgeted_both` and independently by `g03_admissible_sweep` (rule `v34`). The
  two agree exactly: equal Fractions, shapes, `λ_q` and reads.
- At 2^16 / 2^19 / 2^20 / 2^23 / 2^24 they equal V04's `table .columnUnion` (`Profiles.smrProfileFb`). There they
  are also reproduced by the reviewer's `sm_costs.py` (SM-R rows) and kernel-checked by V04 (`cost_table`,
  `ledger_brackets`).

### 13.1 Profile SM v3.4 (PROPOSED; one shape per `N = 2^16 … 2^24`)

Per level `(μ, m, B, κ, C, K, d, rad, t)`, with `n = 2^d` and `rad = ⌊(n − K)/2⌋`. `W2` is `(κ2, K2, d2, rad2, t2)`.
The level-0 domain is `n0 = 4B_0` (SM-R). At 2^18 / 2^19 / 2^22 / 2^23 the last level's fixed point stops at
`κ > t`, e.g. `(κ, t) = (127, 125)` or `(125, 124)`.

| N | `λ_q` | levels | `W2` |
|---|---|---|---|
| 2^16 | 101 | (4,16,4096,152,0,4248,14,6068,152), (4,16,256,137,10,403,11,822,137) | (131,151,10,436,127) |
| 2^17 | 102 | (4,16,8192,152,0,8344,15,12212,152), (4,16,512,130,10,652,12,1722,130), (**1,2**,256,146,70,472,11,788,146) | (136,158,10,433,129) |
| 2^18 | 102 | (4,16,16384,152,0,16536,16,24500,152), (4,16,1024,127,10,1161,13,3515,127), (**3,8**,128,127,18,273,11,887,125) | (143,169,10,427,132) |
| 2^19 | 102 | (4,16,32768,151,0,32919,17,49076,151), (4,16,2048,125,10,2183,14,7100,125), (4,16,128,125,9,262,11,893,124) | (147,175,10,424,133) |
| 2^20 | 102 | (4,16,65536,151,0,65687,18,98228,151), (4,16,4096,124,10,4230,15,14269,124), (4,16,256,138,9,403,11,822,138) | (147,175,10,424,133) |
| 2^21 | 102 | (4,16,131072,151,0,131223,19,196532,151), (4,16,8192,124,10,8326,16,28605,124), (4,16,512,130,9,651,12,1722,130), (**1,2**,256,146,70,472,11,788,146) | (151,181,10,421,134) |
| 2^22 | 102 | (4,16,262144,151,1,262296,20,393140,151), (4,16,16384,124,10,16518,17,57277,124), (4,16,1024,127,9,1160,13,3516,127), (**3,8**,128,127,17,272,11,888,125) | (130,164,10,430,130) |
| 2^23 | 102 | (4,16,524288,151,1,524440,21,786356,151), (4,16,32768,123,10,32901,18,114621,123), (4,16,2048,125,9,2182,14,7101,125), (4,16,128,125,9,262,11,893,124) | (131,167,10,428,131) |
| 2^24 | 103 | (4,16,1048576,152,1,1048729,22,1572787,152), (4,16,65536,125,10,65671,19,229308,125), (4,16,4096,125,9,4230,15,14269,125), (4,16,256,140,9,405,11,821,140) | (132,168,10,428,132) |

**Exact ledgers** (Σκ·2^100 as exact 10^-6 brackets; margin = −log₂(Σκ) − 100):

| N | factor 1 | margin | column union | margin | reads | rounds | `u_a` = `N_S` | oracle | proof cells | explicit | salts (§17) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2^16 | [0.742441, 0.742442] | 0.430 | [0.743197, 0.743198] | 0.428 | 5,637 | 31 | 403 | 299,008 | 299,630 | 622 | 680 |
| 2^17 | [0.617423, 0.617424] | 0.696 | [0.618934, 0.618935] | 0.692 | 5,911 | 34 | 472 | 598,016 | 598,719 | 703 | 832 |
| 2^18 | [0.508931, 0.508932] | 0.974 | [0.511982, 0.511983] | 0.966 | 6,375 | 37 | 273 | 1,200,128 | 1,200,650 | 522 | 793 |
| 2^19 | [0.588206, 0.588207] | 0.766 | [0.594332, 0.594333] | 0.751 | 7,312 | 39 | 262 | 2,396,160 | 2,396,682 | 522 | 790 |
| 2^20 | [0.639555, 0.639556] | 0.645 | [0.651724, 0.651725] | 0.618 | 7,678 | 40 | 403 | 4,755,456 | 4,756,122 | 666 | 817 |
| 2^21 | [0.775475, 0.775476] | 0.367 | [0.799813, 0.799814] | 0.322 | 7,932 | 43 | 472 | 9,510,912 | 9,511,658 | 746 | 965 |
| 2^22 | [0.736238, 0.736239] | 0.442 | [0.784944, 0.784945] | 0.349 | 8,353 | 46 | 272 | 19,025,920 | 19,026,456 | 536 | 912 |
| 2^23 | [0.862099, 0.862100] | 0.214 | [0.959534, 0.959535] | **0.060** | 9,288 | 48 | 262 | 38,047,744 | 38,048,278 | 534 | 909 |
| 2^24 | [0.502035, 0.502036] | 0.994 | [0.696822, 0.696823] | 0.521 | 9,757 | 49 | 405 | 76,058,624 | 76,059,305 | 681 | 946 |

**No size in `2^16 … 2^24` lacks a shape meeting `2^-100` under both ledgers.** The thinnest margin is 2^23 under
column union (0.060 bits).

**Q4 (decided: reading (A)) and D-3.**
- `u_a` = 403 / 472 / 273 / 262 / 403 / 472 / 272 / 262 / 405 ≤ 512 at every size (the stop rule).
- `Σκ ≤ 2^-100` under both ledgers.
- Reads vs B0: ×136.7 at 2^20 and ×1719.6 at 2^24 (§0), so ≥ 32× from 2^20.
- All D-3 thresholds are met.
- For the record: reading (B) (body) would be 256 / 256 / 128 / 128 / 256 / 256 / 128 / 128 / 256, and reading (C)
  (`u_a + u2`) would be 554 / 630 / 442 / 437 / 578 / 653 / 436 / 429 / 573.
- The paper reports total non-oracle communication (explicit cells) and total reads, as Zook does (decision §29.2).

### 13.1b Archived: the v3.3.1 rule (`μ_s = 4` everywhere; least `λ_q` under the row's ledger)

The rule's output equals v3.4 at 2^16 / 2^19 / 2^20 / 2^23. At 2^24 it selects, under factor 1, `smr24`
(`λ_q = 102`): 9,654 reads, `N_S = 403`, `K2 = 167`. Σκ·2^100 is 0.933 under factor 1 and 1.128 under column union,
so it **fails** the latter. This shape is **not** published in v3.4. There is no shape at 2^17 / 2^18 / 2^21 / 2^22
(V04 `noShape`). See `SPEC_v3.3.1_archived.md` §13.1.

### 13.2 Archived variant: v3.2 level-0 rule (rate ≤ 1/4 including pads at level 0; `SPEC_v3.2.1_archived.md`)

| N | stages `(m, B, κ, C, K, n, t)` | `W2` | reads | oracle | Σκ factor 1 (`λ_q`) | Σκ fallback (`λ_q`) | level-0 oracle vs same-body pad-free |
|---|---|---|---|---|---|---|---|
| 2^16 | (16,4096,123,0,4219,2^15,123), (16,256,137,8,401,2^11,137) | (151, 1024, 127) | 5,171 | 561,152 | 2^-100.538 (101) | 2^-100.535 (101) | ×2.00 |
| 2^20 | (16,65536,123,0,65659,2^19,123), (16,4096,124,8,4228,2^15,124), (16,256,138,9,403,2^11,138) | (175, 1024, 133) | 7,230 | 8,949,760 | 2^-100.563 (102) | 2^-100.515 (102) | ×2.00 |
| 2^24 | (16,1048576,125,1,1048702,2^23,125), (16,65536,125,8,65669,2^19,125), (16,4096,125,9,4230,2^15,125), (16,256,140,9,405,2^11,140) | (168, 1024, 132) | 9,325 | 143,167,488 | 2^-100.947 (103) | 2^-100.176 (103) | ×2.00 |

Under this rule one shape met both ledgers at every size. Its cost was a level-0 oracle twice the body-sized
domain, which is why the v3.2 overhead claim needed a rounding caveat.

### 13.3 Other archived and comparison rows (not proposed)

| layout | 2^16 reads / S | 2^20 reads / S | 2^24 reads / S | oracle 2^20 | fallback 2^24 | FC-7 |
|---|---|---|---|---|---|---|
| **v3 layout** (archived variant; `SPEC_v3_archived.md`): pad-first level 0, power-of-two message regions, two-piece kernel | 5,638 / 3 | 8,112 / 4 | 11,340 / 5 | 9,588,736 | 2^-100.066 | met (SM7) |
| DESIGN default pad-first "flat" | 5,171 / 2 | 7,230 / 3 | 9,325 / 4 | 8,949,760 | 2^-100.176 | **fails** |
| full-mask reference E′ | 8,119 / 2 | 10,656 / 3 | 13,092 / 4 | 17,336,320 | 2^-99.18 (fails) | met (R7) |
| B0 (same convention) | 66,353 | 1,049,417 | 16,778,054 | – | – | – |

The archived v3.2-rule LAY-DP counts equal the flat counts exactly (`g03_params` consistency check). LAY-DP keeps
those cell counts and makes the kernel FC-7-exact.

### 13.4 GF(2^128) corollary (proposed statement)

> For `F = GaloisField 2 128`, `β` per O1, and the **nine** profiles of §13.1 (`p = 64`, `N = 2^k`,
> `16 ≤ k ≤ 24`; the v3.4 rule's output), `B^sm[Σ]` satisfies `Generic.Targets.capstoneFor` with knowledge budget
> `2^-100` and privacy budget 0, under either G-4 ledger.

- **Scope (user decision §29.4).** Unconditional for these nine `(p, q) = (64, 2^k − 64)`. Every other circuit size
  is **conditional**: it is covered through H04's generic `RSParams` form with a `budgetHyp` premise, and no numeric
  claim is made.
- **Proof status.**
  - The security layer is shape-generic: H00 / H04 / S06 / M08 are generic in the shape, and `S06.codeHyps_rs`
    discharges the RS code hypotheses in both modes.
  - The numeric layer is proved by V04 at 2^16 / 2^19 / 2^20 / 2^23 / 2^24: `v04profile_columnUnion` on
    `Profiles.smrProfileFb`, the same shapes as §13.1.
  - The four sizes 2^17 / 2^18 / 2^21 / 2^22 await the coordinator's V04 extension (a finite `decide` computation
    per size, as for the other five). Until then they are [COMP] here, from two independent generators.
- **One table for both ledgers.** Every profile meets `2^-100` under factor 1 **and** column union. The proved
  `caCount` for RS holds in both modes (`S06.codeHyps_rs`), so no profile verdict depends on an open CA bridge
  (§19.1 O2). The v3.3.1 split (factor-1 table with 2^24 at `λ_q = 102`, fallback table with 2^24 at 103) is
  replaced by the single `λ_q = 103` row at 2^24 (decision §29.5).
- **History.** v3.3 stated "every circuit with `N ≤ 2^24`", which is false for any of these rules (§2.2). v3.3.1
  restricted the statement to five sizes.

**Profile T** (tiny regression) and **Profile M** (B0) are as in v2.

---

## 14. Corrections C1–C10 (G02 review)

| corr. | requirement | how v3.2 applies it |
|---|---|---|
| C1 | read-union budget | per level (`|set Q_s| ≤ κ_s`; `G_a` and `G2` share positions) |
| C2 | aligned pad blocks | aligned high block `[B_s, B_s+κ_s)` at every level (LAY-DP); pad-first at `W2` |
| C3–C8 | as v2 | unchanged |
| C9 | non-adaptive read list | §7.2 |
| C10 | no Zook Lemma 7.3 import | direct triangular proof (§9) |

These are the G02 review's C1–C10. The small-mask review's corrections are named SMR-C1…SMR-C9 (§9.R).

---

## 15. G05 data interfaces (suggested)

v2 §15 plus the following:
- `Bsm.Sched` (per level `μ, B, κ, C, d, t, δ`);
- `Bsm.layoutDP` (place/reshape for LAY-DP), `Bsm.wpart`;
- `Bsm.maskCoins`, `Bsm.Mstage`, `Bsm.maskCoeff`, `Bsm.sigma2Update`;
- `Bsm.foldMsg`, `Bsm.Ga`, `Bsm.blinderMsg`, `Bsm.terminal`;
- `Bsm.readList`, `Bsm.decision`;
- `Bsm.D` (the family `D_{s,j}`), `Bsm.bad`, `Bsm.kappa`;
- `Bsm.SimCoins` (`Y`), `Bsm.Psi`, `Bsm.sim`;
- for B01, the kernel representation `KTerm = (point, scalar)` plus a dense part (verifier cost only; security does
  not use it).

---

## 16. Item → task map

| item | tasks |
|---|---|
| SM1–SM3 | M01 |
| PAD(s) for LAY-DP (high pads, affine domain, every level) and pad-first for `W2` | C08 |
| L-TRI with `2S+5` blocks; `Ψ` identity; L-COMP | M04, M05, M07, with R03/R07 |
| FOLD (masked, degree 2, hidden constant) | R05, C05 |
| SWITCH (padded), GAMMA (N6′, width 1), TERM | C05, C06 |
| HYP-CA bridges (interleaved for the fold rows; width 1 for GAMMA) | C01, C03 (O2) |
| `E_B` / AGR, `wpart` for LAY-DP | I04, C07, B01 (D-4 adapter, §19.2) |
| claim chain, `nativeState`, invariants INV-1…INV-7 | I05, I06, S05, G05, I02 |
| costs and kernel representation | B01 (E01–E04 optional) |
| profiles | V03, V04 |
| delta list, leaf hiding | B00, B02 |

---

## 17. Theorem-to-implementation delta list (for B00; compiled-layer notes)

B00 starts from **E00 §8's D-numbering** (D1–D24). Changes for `B^sm` with LAY-DP relative to E00 §8:
- **E00 D5 (masks).** bizook3 uses full mask columns `r` in the first tree. `B^sm` uses per-level pads, sum-zero
  fold masks inside `W2`, and a terminal blinder of size `N_S`.
- **E00 D6 (pads).** bizook3 has high pads at `L0` (a multiple of 256) on its first tree only. `B^sm` has aligned
  high pads at **every** level, including level 0 (at `B_0`, a power of two), on affine domains.
- **E00 D11 (schedule).** bizook3's fixed 2-stage schedule has a clear terminal of about `N/128`. `B^sm` grows `S`
  with `N` and has a **blinded** terminal of ≤ 512 cells.
- **E00 D12/D13.** The fold convention and `ζ` batching are unchanged. bizook3's fold sumchecks are unmasked.
  `B^sm`'s reshape is exact on the body, with a dense carried region.
- **E00 D16 extended (leaf hiding; SMR-C9).** In v2 the oracles `O_s` (`s ≥ 1`) were functions of the uniform `u1`
  and could be revealed. Under small masks **every** oracle (`W1`, `W2`, every `O_s`, `G_a`, `G2`) carries
  witness-dependent content beyond its pad budget.
  - With `κ_s = t_s`, the read rows exhaust the pad entropy. An unsalted Merkle sibling hash `H(row(q'))` then allows
    a dictionary test of the witness.
  - **Every leaf of every oracle must be a hiding (salted) commitment.**
  - Cost: one salt per opened leaf, `Σ_s t_s + t_{S−1} + 2t2` opened salts per proof, plus per-leaf hashing. Exact
    values for Profile SM v3.4: 680 / 832 / 793 / 790 / **817** / 965 / 912 / 909 / 946 at 2^16 … 2^24. B02 found
    that v3.3.1's "about 0.6k at 2^20" did not match the formula; the formula gives 817.
  - This is a compiled-layer requirement, outside the IOP contract.

**No bizook3 measurement applies** to B0, `B^fm` or `B^sm`.

---

## 18. Validation

**This directory ([COMP] only):**
```
python3 -I evidence/G03/checks/g03_sm_check.py     # ALL CHECKS PASSED (12)     ~13 s
python3 -I evidence/G03/checks/g03_rcs_check.py    # B^fm reference: ALL CHECKS PASSED (8)
python3 -I evidence/G03/checks/g03_spec_check.py   # B0: ALL CHECKS PASSED (15)
python3 -I evidence/G03/checks/g03_params.py       # profiles incl. PART SM v3.4 (nine sizes): ALL PROFILE CHECKS PASSED
python3 -I evidence/G03/checks/g03_admissible_sweep.py  # V04 grid, V04 table, options, v3.4 table: ALL SWEEP CHECKS PASSED (<2 s)
python3 -I evidence/G03/checks/g03_interfaces_gen.py && lake env lean evidence/G03/checks/g03_interfaces_smr.lean
                                                   # [LEAN-scratch] v3.3 shapes vs frozen interface: exit 0
```

`g03_sm_check` (GF(2^8)/GF(16)):
- **SM0–SM7** test the archived v3 layout:
  - SM0: B0 bit for bit;
  - SM1: mask lemmas;
  - SM2: completeness;
  - SM3: formulas;
  - SM4: exact laws;
  - SM5: controls;
  - SM6: masked fold inclusion;
  - SM7: two-piece kernel.
- **SM8–SM11** test LAY-DP (class `SMdp`, own implementation):
  - SM8: completeness and formulas, 32/32;
  - SM9: exact laws `real(w1) = real(w2) = sim`, 3 schedules × 3 patterns;
  - SM10: seven controls differ, including a linear domain at level 0 and level 1; the positive affine control is
    equal;
  - SM11: factored kernel = dense kernel, 12/12.

These are not proofs. Soundness is checked per round, on toy words. `g03_sm_check` tests toy shapes, so it is
unaffected by the level-0 domain rule.

`g03_interfaces_smr.lean` ([LEAN-scratch]; `lake env lean` exit 0; axioms within
`[propext, Classical.choice, Quot.sound]`; generated in v3.3 and not regenerated) covers nine shapes: Profile SM v3.3
at factor 1 and at the fallback (the latter's 2^24 shape is the v3.4 2^24 profile), and
the archived v3.2 rule, each at 2^16 / 2^20 / 2^24. For each shape it proves `Adm 64 (2^e−64) 128`, `TerminalOK {}`,
and `roundsOf`, `oracleCells`, `messageCells`, `readBound`, `proverCoinCells` equal to the §0/§13 numbers. Where
`u_a + u2 > 512` it also proves that reading (C) fails; this illustrates the Q4 parameter and is not a decision. A
deliberately wrong read count is rejected by `decide` (manual negative test).

**v3.4 table checks.**
- `g03_params.py` PART SM v3.4 computes the nine profiles. It checks, for each size:
  - a shape exists, with `λ_q` the least meeting `2^-100` under both ledgers;
  - `N_S ≤ 512`;
  - a Python mirror of the frozen interface predicates (`CodeAdm`, `LevelAdm`, `Level0Adm`, `StepAdm`, aux
    `CodeAdm`, `TerminalOK` reading (A)/512).
- It also checks that the v3.4 rule reproduces the v3.3.1 exhibited shapes at 2^16 / 2^19 / 2^20 / 2^23 and the
  2^24 `λ_q = 103` shape.
- `g03_admissible_sweep.py` section 6 recomputes the table with the independent integer generator (rule `v34`). It
  compares to `g03_params` as exact Fractions (both ledgers), shapes, `λ_q` and reads: 9/9 equal. It mirrors the
  interface predicates independently, finds that option (b1) gives the same shape at all nine sizes, and finds no
  shape at `k = 5…15`.
- All loops are bounded: the `λ_q` grid, `μ_s ∈ {4..1}`, and fixed points that stop at `n ≤ K` or radius 0.
- The scratch Lean file `g03_interfaces_smr.lean` was **not** regenerated (instruction: do not touch Lean).
  Kernel confirmation of the four new sizes is V04's extension.

`g03_admissible_sweep.py` (v3.3.1; bounded) is an independent integer-arithmetic generator. It shares no
code with `g03_params`. It checks:
- agreement with `g03_params.sm_profile` on 19 circuits × `λ_q ∈ {101, 102}` (shapes and budget verdicts) and with
  `sm_budgeted` at the exhibited sizes;
- the G06 reviewer's sweep at `λ_q = 101`;
- V04's whole `(k, λ_q)` grid (`k = 5…24`, `λ_q = 101…129`; 0 mismatches);
- V04's cost table;
- the §19.2 options at `N = 2^k`.

V04 ran the full grid through `g03_params` (`evidence/V04/crosscheck_diff.out` empty); it is not rerun here.

**Generator fix (v3.3.1).** `g03_params.min_t` looped forever at `δ = 0` (radius 0, e.g. SM-R at `N = 2^12`,
`λ_q = 106`, where no shape exists). It now returns `None`, and `sm_profile` returns "no shape". All
`g03_params.out` output is byte-identical. The file's sha changed from `2ae0ccc0…` (recorded as an input in
`evidence/V04/CLOSURE.txt`) to the value in `SHA256SUMS`; behaviour is unchanged on every terminating input.

**Review and peer evidence (read-only; cited, not rerun by this owner):**
- `G03_smallmask_review`:
  - privacy 49/49 (310 exact-law cases, two layouts, 13 negative controls);
  - soundness 9/9 (every bound attained);
  - layout 4/4 (L1a/L1b/L1c/L2);
  - `sm_costs.py` reproduces SPEC v2 E′, B0 and every §13 number;
  - Lean `SmallMaskSM1.lean`, `ChainLawSM.lean`.

  The coordinator re-ran these.
- `G03_recursive_soundness`: `rs_smallmask.py` 8/8; `SmallMask.lean`, `SmallMaskSchedule.lean`, `ChainLaw.lean`.

---

## 19. Open items

### 19.1 Mathematical obligations (producers)
- **O1** (C00/F04) normalizers for `β`. Privacy-load-bearing at every level (INV-7).
- **O2** (C01/C03) HYP-CA bridges. **Discharged for RS in Lean, in both G-4 modes** (corrected in v3.4 per B02 §2).
  - `S06.codeHyps_rs` (`Bizook/Capstone/Work/S06.lean`) gives `CodeHyps (rsFam β) P.shape (caOf mode) n2` on every
    RS bundle, via `RS.discharge` (`TargetsRev2.lean`; producers C01/C02/C03/C08 and F04).
  - The counts are `caCount .factor1 n _ = n` and `caCount .columnUnion n w = w·n`.
  - So the profile verdicts are **not** conditional on an open CA bridge, under either ledger.
  - v3.3.1's "every profile verdict is conditional on O2 at factor 1" predated this integration.
  - Interleaving (T2(i)) is used only by the fold rows; GAMMA needs width 1.
- **O3** (C05/C06) Lean proofs of F^sm, SW with pads, N6′ and TERM.
- **O4** (M01) SM1–SM3 in the repo. SM1 already has two scratch proofs.
- **O5** (R05) compressed degree-2 rounds with a hidden constant.
- **O6** (R07/R08) the front-end identities.
- **O7** (C08/M04/M05/M07) PAD(s) for LAY-DP at every level (affine high-pad lemma instantiation), `Ψ`, L-TRI in
  the PRIVACY F2 form, L-COMP.
- **O8** (B01) cost derivations, decoder cost and agreement, and the LAY-DP kernel-representation proof
  (`basis_block_factor` plus the product form, and the dense carried part).
- **O9** the Zook Nov-16 revision is unread; no Zook theorem is imported.
- **O10** the `Prover` co-import plan.
- **O11** (G05/F07/I02) Lean encodings, including the stage-indexed families and `wpart`.
- **O12** (V04) profile numerics.
  - **Done** at 2^16 / 2^19 / 2^20 / 2^23 / 2^24 (`v04profile_columnUnion`, whose shapes are the v3.4 shapes).
  - **Pending** at 2^17 / 2^18 / 2^21 / 2^22: the coordinator's V04 extension to the v3.4 rule (per-level `μ_s`).
    The shape data is in §13.1.
  - For the old `μ_s = 4` rule, `RS.V04general` is false (`not_v04general`).
- **O14** (B00/B02) the delta list, including leaf hiding at every oracle.

### 19.2 User decisions applied in v3.4, and what stays open

**Decided** (user, `HANDOFF_TECH_LEAD.md` §29; recorded, not decided here):
- **Q4 terminal accounting = reading (A)** (§29.2). The 512 bound counts `u_a` only, and is the folding stop rule.
  Every v3.4 profile passes: `u_a` 262–472.
  - For the record, reading (B) would give 128 / 256 and reading (C) 429–653 (§13.1).
  - The paper reports total non-oracle communication, i.e. explicit cells 522–746, and total reads, as Zook does.
- **D-4 adapter: later, non-blocking** (§29.3). The mathematical decoder suffices for the security theorem.
- **Size coverage** (§29.4): every `N = 2^k`, `16 ≤ k ≤ 24`, `p = 64`, unconditional; other sizes conditional.
  Implemented by adopting option (a) (§2.2).
- **2^24 profile = `λ_q = 103`** (§29.5), generalized to "least `λ_q` meeting both ledgers". The table therefore
  meets `2^-100` under factor 1 and column union. Together with `S06.codeHyps_rs` (both modes), G-4 no longer
  constrains the profiles. The thinnest column-union margin is 2^23 at 0.060 bits.

**Amendment options considered for size coverage** (v3.3.1 list; the decision implements (a)):
- **(a) Per-level `μ_s ≤ log2(B_{s−1}/κ_s)`: ADOPTED** as the v3.4 profile rule (`μ_0 = 4`).
  - Shapes at all nine sizes.
  - Unchanged LAY-DP, invariants and security blocks.
  - The column-union fold factor `m_s/2^j` is smaller where `μ_s < 4`.
- **(b1) Reduce `μ` only at the final level:** gives the **same shapes** as (a) at all nine sizes (checked). Not
  needed separately.
- **(b2) Multi-column terminal:** violates INV-5 LAST-1. Not adopted.
- **(c) Zero-fill to the next profile:** remains available for sizes outside the nine (for example `N < 2^16`). The
  next profile's shape is `Adm` for any circuit with `N1 ≤ m0(B_0 + C_0)`, with the budget re-verified for the
  circuit's `ℓ`.
  - Indicative reads at `p = 64`, `N = 2^k`, `k ≤ 15`, using the 2^16 shape: 5,604–5,634.
  - Not part of the unconditional statement.

**Still open** (user or policy level; not decided here):
- **Other circuit sizes** (`N` not a power of two, `p ≠ 64`, `N < 2^16`, `N > 2^24`). Conditional statement only.
  Option (c), or a rule generalization for `N < 2^16` and `N > 2^24`, would need a decision and V04-style proofs.
- **Sum-zero masks versus per-stage `µ̃ + ε`.**
  - [PROP] default: sum-zero (sound: Lean SM1, reviewer S1/S2).
  - The alternative adds one round per stage.
- **`μ_{S−1} ≥ 1` versus 0.** Both are sound and private (reviewer-tested). The v3.4 rule picks `μ_{S−1} ∈ {1, 3, 4}`
  in the table; INV-5 holds either way.
- **Full-mask `B^fm[Σ]` status.** [PROP]: reference only, not a second admissible instance.

### 19.3 Technical choices made here as [PROP] (lead may revisit)
- **LAY-DP** at every level, including level 0, as the FC-7 technical default (SMR-C3). It overrides DECISIONS Q3's
  pad-first `W1`. `W2` stays pad-first.
- **Level-0 rate rule:** no longer a technical choice. SM-R is the **user's decision** (v3.3). The former default,
  rate ≤ 1/4 including pads, is the archived variant (§13.2).
- **`κ2` fixed point:** the monotone convention of `g03_params`. It may over-pad `W2` by up to 14 cells (REVIEW §7
  item 10).
- **v3.4 rule details** (within option (a)):
  - `μ_0 = 4` is fixed; reducing level-0 columns is not needed in `2^16…2^24`.
  - The greedy "largest `μ_s`" choice per switch.
  - `μ_s ≥ 1` at `s ≥ 1`, so no `μ_s = 0` stages are generated.

### 19.4 Discrepancies noted
- **Round count.** All sources now agree: `ℓ + 5 + Σμ + S`, equal to v2 (DESIGN §1's "one more" is corrected by
  SMR-C1).
- **"v3's default pad-first layout fails FC-7"** (coordinator's phrasing). Precisely:
  - the **DESIGN's** default pad-first flat layout fails FC-7 (REVIEW §4.3);
  - **SPEC v3's** own layout (pad-first level 0, power-of-two message regions, two-piece kernel) was FC-7-compatible
    (SM7; REVIEW §6b: "v3 is correct as written") but dominated: at the same level-0 rule, LAY-DP has 8% / 11% / 18% fewer reads, one fewer
    level, 7% fewer oracle cells, and a wider fallback margin;
  - v3.2 adopts LAY-DP per the directive and keeps the v3 layout as an archived variant.
- **DECISIONS Q3** (pad-first `W1`) is superseded at level 0 by the FC-7 default. As a consequence, the affine
  domain offset becomes privacy-load-bearing at level 0 (INV-7).
- **B0 base case.** The bit-for-bit identity with G02's B0 holds for the archived v3 layout (SM0). Under LAY-DP the
  `S=1`, `μ0=0` instance differs only in pad placement.
- **DESIGN §5 table** mislabels the stage `K` (SMR-C2). §13 uses the padded values.
- **Admissible-`N` claim of v3.3 was false** (G06 review §3 D4; V04 `not_v04general`). Corrected in §2.2 and §13.4.
  The reviewer's `evidence/G06_review/scripts/smr_rule_confirm.out`, cited in REVIEW §3 D4 for the per-level trace,
  is an **empty file** (0 bytes, sha `e3b0c442…`). Its `smr_rule_sweep.out` is intact and is reproduced here.
- **B01's SPEC pin** (B02 report). B01 v1.1 cites `SPEC.md` v3.3.1 as `2441586a…`, which was not archived.
  - I reconstructed that text byte-exactly: it is v3.3 (`51775187…`) plus the first v3.3.1 edit, the "EXHIBITED
    profiles" note, an intermediate working state. Its sha256 is verified as `2441586ab968…`.
  - It is archived as `SPEC_v3.3.1-pre_archived.md`, so the pin now resolves. B01's numbers are unaffected.
  - B01's 2^24 prover count is for `smr24`, not the v3.4 2^24 profile. B01 has no entries for 2^17 / 2^18 / 2^21 /
    2^22. Re-pinning B01 to v3.4 and adding those counts is for the B01 owner or coordinator; B01's file was not
    edited.
- **v3.3.1 overhead statement.** "Fresh pads change no domain size at levels ≥ 1" was computed at 2^16 / 2^20 /
  2^24 only. It is false at 2^19 and 2^23 (+16,384 cells each) and at the new 2^18 and 2^22 (+8,192). Corrected in
  §0 and §12.5.
- **Frozen interface vs SM-R** (`Bizook/Capstone/Interfaces.lean`, `0be60aff…`, rev 1; read-only; report only).
  - **No rate rule.** It fixes no rate rule and no relation between a level's domain size `2^d` and its message
    or body size, beyond what `Adm` already requires:
    - `CodeAdm e d K rad` is `1 ≤ d`, `d + 1 ≤ e`, `0 < rad` and `2·rad + K ≤ 2^d` (A-domain and A-radius);
    - `LevelAdm` adds `IsPow2Le d body` (the body is a power of two with exponent ≤ `d`) and `1 ≤ t ≤ κ ≤ body`;
    - `Level0Adm` is `N1 ≤ m(B + C)`;
    - `StepAdm` is the LAY-DP reshape;
    - `rad` is free data (its docstring notes that profiles use `⌊(n−K)/2⌋`).
  - **Shapes pass.** SM-R is therefore admissible as is. All nine v3.3 and archived shapes pass `Adm` and the
    default `TerminalOK` by `decide`, and the counters match (§18).
  - **Its own example.** The inhabited example `shapeB0` uses rate 6/8 > 1/4, so the interface itself assumes no
    rate bound.
  - **Informational only.** Its header and docstrings cite "SPEC v3.2 (425ca711…)" and "§2.2/§19.2" of v3.2. The
    G05 owner may want to update the citation; nothing in the definitions needs to change for SM-R.
  - **v3.4.** The per-level `μ_s` rule also needs no change: `LevelShape` carries `μ` per level and `StepAdm` is
    `m_s·B_s = B_{s−1}`. The nine v3.4 shapes pass a Python mirror of these predicates (§18).

### 19.5 Review status
- **Soundness:** `SOUNDNESS_SMALLMASK.md` plus REVIEW §3, both ACCEPT; folded in.
- **Privacy:** REVIEW §2 ACCEPT; findings in §9.R.
- **Layout and costs:** REVIEW §4 ACCEPT WITH CORRECTIONS; applied.
- **Not reviewed by anyone:**
  - the text of v3.2 through v3.4 as a whole (the reviewer read v3 blocks only);
  - the v3.4 per-level-`μ_s` rule. It is a profile-data change within the reviewed schedule family (the reviewer
    tested `μ_s ∈ {0…3}` stages), plus two independent generators;
  - this directory's SM8–SM11 implementation (independent of the reviewer's model);
  - the Lean statement of the LAY-DP kernel recursion.

---

## 20. Completion template

**Task ID and status:** G03, **needs-resolution**, narrowed.

v3.4 applies the user decisions of `HANDOFF_TECH_LEAD.md` §29: Q4 = (A), D-4 adapter later, coverage of every
`N = 2^16…2^24`, and 2^24 at `λ_q = 103`. It adopts the per-level-`μ_s` rule (option (a)) and gives exact profiles for
all nine sizes, each meeting `2^-100` under both ledgers.

The construction is unchanged: `B^sm[Σ]` with LAY-DP and SM-R, **PROPOSED/[PAPER]**, with privacy and soundness
accepted by the independent review as review evidence.

What remains:
- V04's Lean extension to 2^17 / 2^18 / 2^21 / 2^22 (coordinator);
- the open items of §19.2: other sizes, sum-zero vs `µ̃ + ε`, last-stage `μ`, full-mask status.

**Files (evidence only):**
- `evidence/G03/SPEC.md` (v3.4);
- archives: `SPEC_v3.3.1_archived.md` (`7537f378…`), `SPEC_v3.3.1-pre_archived.md` (`2441586a…`, reconstructed and
  hash-verified; B01's pin), `SPEC_v3.3_archived.md` (`51775187…`), `SPEC_v3.2.1_archived.md` (`91d67dd1…`), `SPEC_v3.2_archived.md` (`425ca711…`), `SPEC_v3.1_archived.md`
  (`9e92a2cd…`), `SPEC_v3_archived.md` (`d93f365f…`), `SPEC_v2_archived.md` (`d3c0301d…`), `SPEC_v1_archived.md`;
- `SHA256SUMS`;
- `checks/g03_sm_check.py` + `.out` (SM8–SM11 added; 12/12);
- `checks/g03_params.py` + `.out`:
  - PART SM v3.4 (new): the nine-size table, `sm_budgeted_both`, the `dpmu` rule, the interface mirror and
    per-size overhead;
  - PART SM: the v3.3.1 rule and archived variants;
- `checks/g03_interfaces_gen.py`, `checks/g03_interfaces_smr.lean` + `.out` ([LEAN-scratch], new in v3.3);
- `checks/g03_admissible_sweep.py` + `.out` (v3.3.1; v3.4 adds section 6, the independent v3.4 table cross-check;
  bounded, under 2 s);
- `checks/g03_params.py` (v3.3.1: `min_t` radius-0 fix; output unchanged);
- `checks/g03_rcs_check.*` and `checks/g03_spec_check.*` (unchanged, outputs byte-identical).

No `.lean`, `tasks.json`, interface, pin, `Review/`, `rust/` or other worker's file was edited.

**Theorems:** none; this is a design gate. Typed targets are proposed in §8, §9 and §15.

**Reused, [EST]:**
- ArkLib `Spartan.Algebra.*`, `BerlekampWelch.decoder_eq_some`,
  `ProximityGap.{rs_mcaError_le_of_le_relUDR, mcaError_interleaved_eq}`;
- Mathlib Schwartz–Zippel;
- integrated F02/F03/I00/I01/M00/M06.

**Reused, [EST-local]:**
- `NovelBasis*`;
- `NovelPadPrivacy.affine_highPad_uniform`;
- `NovelPadQueries.{raw_queries_source_independent, affine_raw_queries_source_independent}`;
- `Pad.{basis_block_factor, basis_eval_affine_ne_zero}`;
- `InterleavedDistance.*`;
- `Mask.Proofs.observation_bijective`;
- `PadPrivacy.{prob_masked_surjective, prob_adaptive_joint_mask}`;
- `M00.prob_product`.

**[LEAN-scratch]:**
- `G03RS.SmallMask`, `G03RS.SmallMaskSchedule`, `ChainLaw`;
- the reviewer's `G03SMR.{foldMask_cube_sum, stage_start_mask_plus_constant, unconstrained_cube_sum,
  smallmask_rounds_eq}` and `ChainLawSM`.

**Proof outline ([PAPER]):**
- **Completeness:** SM1 plus linearity.
- **Knowledge soundness:**
  - the claim chain with the stage-start identity;
  - F^sm (generic partial sums; degree ≤ 2);
  - SW with pads;
  - N6′ at width 1;
  - TERM;
  - `E_B` decodes `Π_1`.
- **HVZK:** a block-triangular change of variables over `Y`, with per-level budgets and affine high pads.

**Validation ([COMP]):** 12/12 (small mask, both layouts), 8/8 (full mask), 15/15 (B0), profiles pass (PART SM
v3.4: nine sizes, both ledgers, interface mirror). The independent sweep and v3.4 cross-check pass, with exact
agreement.
**[LEAN-scratch]:** `g03_interfaces_smr.lean`, exit 0. **Axioms:** standard only (`propext`, `Classical.choice`,
`Quot.sound`).

**Remaining assumptions:** O1, O3–O11 and O14. O2 is discharged for RS in both modes. O12 is pending only at
2^17 / 2^18 / 2^21 / 2^22. §19.2 lists the still-open items.

**Discrepancies:** §19.4.

**Delivered SPEC.md sha256:** in `evidence/G03/SHA256SUMS` and the session report.

---

## 21. Superseded

### 21.000 By v3.4 (relative to v3.3.1, `SPEC_v3.3.1_archived.md`)
- **Profile rule:** `μ_s = 4` everywhere is replaced by per-level `μ_s` (option (a)). `λ_q` is now the least value
  meeting both ledgers. Q4 is reading (A).
- **Profiles:** five exhibited sizes (with separate factor-1 and fallback tables) are replaced by one nine-size
  table, 2^16…2^24, with 2^24 at `λ_q = 103`.
- **§13.4:** the corollary scope is the nine sizes, unconditional once V04 is extended; other sizes are conditional.
- **§19.1 O2:** discharged for RS in Lean (B02 finding).
- **§17:** exact salt counts (817 at 2^20; B02 finding).
- **B01 pin:** resolved by archiving the reconstructed `2441586a…` text.
- **Overhead:** the "fresh pads change no domain" statement is corrected (2^18 / 2^19 / 2^22 / 2^23).
- **§19.2:** Q4, D-4, the 2^24 `λ_q` and size coverage are recorded as user decisions. The options list is resolved
  to (a).
- **Unchanged:** construction, layout, invariants, §8.4 and every security block.

### 21.00 By v3.3.1 (relative to v3.3, `SPEC_v3.3_archived.md`)
- **§2.2 and §13.4:** the false "every `N ≤ 2^24`" claims are replaced by the exact V04 set `{2^16, 2^19, 2^20,
  2^23, 2^24}` (`p = 64`, `N = 2^k`).
- **Profiles:** stated as exhibited sizes only. The 2^19 and 2^23 profiles and V04's cost and ledger values are
  added.
- **§12.3:** B01 v1.1 prover counts.
- **Q4 readings:** for all five sizes; (C) passes at 2^19 and 2^23.
- **§19.2:** admissible-`N` amendment options listed, not chosen.
- **Generator:** the `g03_params.min_t` radius-0 non-termination is fixed.
- **Unchanged:** construction, layout, invariants, §8.4 and every security block.

### 21.0 By v3.3 (relative to v3.2.1, `SPEC_v3.2.1_archived.md`)
- **Level-0 domain rule:** "rate ≤ 1/4 including pads" is replaced by SM-R, `n0 = 2^{⌈log2 4B_0⌉}` (user decision).
  The old rule is the archived variant (§13.2).
- **Profiles:** Profile SM v3.2 is replaced by Profile SM v3.3.
  - Reads 5,637 / 7,678 / 9,654 instead of 5,171 / 7,230 / 9,325.
  - Oracle cells 299,008 / 4,755,456 / 76,058,624 instead of 561,152 / 8,949,760 / 143,167,488.
  - `N_S` 403 / 403 / 403.
  - At 2^24 the fallback needs `λ_q = 103`.
- **§0 and §12.5:** the overhead claim is restated. The level-0 oracle is ×1.00 of the same-body pad-free length
  and the rounding caveat is gone. The full-mask ratio is 0.274–0.276.
- **§12.4:** `V_pf` figures recomputed.
- **§19.2–§19.4:** G-4 detail, Q4 data point, rate rule moved to user decision, Interfaces.lean finding.
- **Unchanged:** §8.4 (v3.2.1), the layout, the invariants and every security block.

### 21.1 By v3.2 (relative to v3.1, `SPEC_v3.1_archived.md`)
- **Layout:** v3's LAY0 pad-first plus LAY≥1 power-of-two message regions are replaced by **LAY-DP** at every level
  (SMR-C3). The v3 layout stays an archived variant (§13.3).
- **Profiles:** Profile SM (v3 layout) is replaced by Profile SM v3.2.
  - Reads 5,171 / 7,230 / 9,325 instead of 5,638 / 8,112 / 11,340.
  - One fewer level.
  - Fallback margin 0.176 bits instead of 0.066 at 2^24.
- **§0 and §12.5:** "0.55× … is the ZK overhead" is corrected (SMR-C7).
- **§8.3:** the FOLD wording is corrected (SMR-C4). The padded switch claim and `μ_s = 0` are stated (SMR-C5).
- **§9:** the shift table is corrected (SMR-C6). The PAD citation now carries its hypotheses (SMR-C8). INV-7 is
  added.
- **§9.R:** filled with the review's findings.
- **§17:** leaf hiding at every oracle (SMR-C9).
- **§7.3:** `wpart` is adapted to LAY-DP.

### 21.2 By v3.1 (relative to v3)
- Soundness blocks from `SOUNDNESS_SMALLMASK.md`: the two-column ledger; F^sm, SW and N6′ statements; invariants;
  width-1 GAMMA.

### 21.3 By v3 (relative to v2)
- The full mask becomes the reviewed reference (D-2).
- Per-level read budgets.
- Profile E′ is replaced.
- The `O(K_{s+1})` reshape claim is corrected.
- The E00 quotes are corrected.
- The PRIVACY F1 read criterion and the PRIVACY F2 L-TRI form are adopted.
