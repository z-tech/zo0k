# B01 independent review — paper-level complexity bounds for `B^sm[Σ]`

Independent reviewer (opus/max), 2026-11-20. Reviewed: `evidence/B01/B01.md` v1.0 (sha256 `280c7ba3…`),
`costs_check.py` (`0829e745…`), `costs_check.out` (`d8a5e884…`); all three match `evidence/B01/SHA256SUMS`.
I was not told the deliverable is right; every number below was recomputed by my own scripts, which do not import B01's
script or the SPEC/E00 generators.

**Write discipline.** I wrote only under `evidence/B01_review/`. No Lean file, SPEC, B01 file, `tasks.json` or script of
another task was edited. Re-running B01's and the G03/E00 scripts used `python3 -I` / `-B` (no bytecode written); the
Lean audit used `lake env lean` on a file in this directory (loads existing oleans; no `.lake` file changed — checked).

---

## Verdict: **ACCEPT WITH CORRECTIONS**

The pseudocode maps faithfully onto the integrated Lean definitions (P00, P01/R00, M02/M03, C07/I04). Every B01 table
number reproduces from my own schedule replica and counts. The paper lemmas F, S, K and E are sound, and my toy-field
regressions agree with them exactly (67/67 checks, 0 mismatches). B01 keeps every unproved item unclaimed: no
sublinear-verification claim, no bytes, wall-clock or Rust numbers, and FC-11 is not claimed met.

The corrections below are wording, labelling and status fixes plus one false side remark. **None changes a number in
B01's §0, §4–§8 tables.**

### Required corrections (exact)

| # | where in B01.md | correction |
|---|---|---|
| **R1** | §6.3 "Precondition" (l. 442–444) | The fallback sentence "If it failed, the tail would be built bit by bit at `≤ (K_s − B_s) + ⌈log2 K_s⌉` multiplications, so the bound would be unchanged" is **false**. When `K_s − B_s > B_s`, the tail needs every lower value `basis(j)(y)`, `j < B_s`. The full scaled tree costs `K_s − 1` per query: on toy shape 6 it measured 99 M against the claimed 72 (`review_algos.out` PART F). Replace it with "`≤ K_s − 1` per query; the §6.4 term then changes", or delete it. The precondition holds at every exhibited profile, so no number moves. |
| **R2** | §6.4 last display (l. 468); §9 verifier row (l. 611); §9 "Asymptotic reading" (l. 616) | `V_pf = O(λ_q·S·(m + log N + T_max))` holds only if `κ_s + C_s = O(T_max)` at every switch level. That is true at the exhibited profiles (`C_0 ≤ 1`, `C_s ≤ 10`) but **does not follow from admissibility**: the LAY-DP level-0 overflow `C_0 = ⌈(N1 − m0B_0)/m0⌉` can be `Θ(N)`. Illustration (`review_costs.out` PART 8, geometry only, budget not evaluated): at `N = 1.125·2^20` and `1.25·2^20`, `C_0 = 8192` and `16384`; the SM-R stop rule still terminates with `κ ≤ B`; B01's own §6.4 formula then gives `V_pf ≈ 1.37N` and `2.42N`. State the condition. Separately, §9's "reads and `V_pf` are `O(λ·m·log_m N)`" drops `V_pf`'s `log N` (P-W) and `T_max` terms; align it with §6.4. |
| **R3** | §12 FC-1, FC-2(a) labels (l. 696–697); §0 item 6 | Only the per-round data (`len`, `queriesOf`) and the per-string read bounds (`P01.perRound_holds`, `queriesFor_verifier`) are Lean. The **summed closed forms** (`L_tot` formula = `Σ_r len r`; `Σ_r queriesOf = readBound`) are paper + COMP. No Lean lemma states them, and `smr*_reads` only evaluates `readBound`. Relabel as "MET-L (per-round data and bounds) + MET-P/COMP (closed-form sums)". FC-1's `Σ_{s≥1}` bound is checked at the exhibited profiles only: mark it MET-P\*. |
| **R4** | §12 FC-2(b), FC-3, FC-7(b); §0 item 6 | E00 phrases these over a range `N ≤ N_max`. B01 delivers a finite exhibited set with gaps (`2^17`, `2^18`, `2^21`, `2^22` have no shape). B01 says so in text, but the label "MET-P\*" reads as "met". Label them: "met on the exhibited set {2^16, 2^19, 2^20, 2^23, 2^24} only; E00's interval form **not met** (admissible N open, SPEC §19.2)". |
| **R5** | §13 simulator row (l. 726); §12 note (l. 712–713); §1 `tasks.json` row (l. 74) | Stale status. `tasks.json` is now `4034f71c…` (B01 read `99abe65d…`), and **M07 is integrated** (per `tasks.json`; I did not rebuild it): exact equality of the joint View law, real vs simulator, with premises `Adm`, `PADHyps`, `Sat`. Only M08 (the `HonestVerifierZK` wrapper) and S06 are open. Update both rows and re-pin the hash. Two more pins moved during this review:<br>• `TargetsRev2.lean` rev 6 `2c5ab69d…` → rev 7 `f892871d…`. I diffed it against `evidence/G06/TargetsRev2.rev6.lean`: the only change is that the H04 slot families now take `idx`.<br>• `TargetsProfiles.lean` `a1fe95bb…` → `42cdc1a4…`: only the H04 `example` arity changed; my parse of the current shapes reproduces every B01 number.<br>No definition B01 uses changed; re-pin both. |
| **R6** | §7.3 "Discrepancy with SPEC §7.3 …" (l. 554–558) | "That figure holds only if `p_c` is already available as evaluations on the `2^k` sub-subspace" is too strong. A quasi-linear monomial-to-novel conversion exists: evaluate `p_c` on the `2^k`-point sub-subspace with an additive FFT in the monomial basis (e.g. Gao–Mateer; cited from memory, not checked here), then apply the inverse LCH14. B01 simply does not use one. Also say that SPEC/E00/G04 **omit** the re-encoding that the common-agreement check needs (`m0·n0` codeword values), so their non-decoder term undercounts, and B01's accounting is the complete one. |
| **R7** | §10 item 1 (l. 640–647); `tasks.json` card summary | The three reasons given are right but **incomplete**, because B01 also charges more than SPEC in several places. Give the net decomposition (§3.3 below): SPEC − B01 = 30,882 / 42,492 / 52,760 / 54,473, i.e. B01 is **15.8–16.4 %** below SPEC (not "16–17 %"). Also flag for the SPEC owner: SPEC's numeric leading-term formula charges `N_S` per factored term and a dense tail at the last level. That is a looser upper estimate than, and structurally different from, SPEC §12.4's own O-form (`(Σ t_s)·B_{S−1}`). B01's count follows the O-form. |

### Optional improvements (not required for integration)

| # | improvement |
|---|---|
| **O1** | Lemma F / §5.2: 8 multiplications per pair suffice, not 10: `c2 = E0·ΔAΔB + ΔE·(ΔA·B0 + A0·ΔB + ΔC)`, reusing `ΔAΔB` from `c3`. That makes the front end `12·2^ℓ`, and the prover total drops 2.8–3.7 %. B01's figure stays a valid upper bound. |
| **O2** | Lemma E (Gao): give Gao's soundness in one line, or add the explicit final distance check, which is already inside the counted `n·K` evaluation. The line: errors lie only at roots of `v`, and `deg v ≤ (n−K)/2`. Then the Gao branch of Lemma E no longer rests only on the citation. |
| **O3** | P-coef: cite Lean `FFT.transform_injective` and `transform_eq_eval` for butterfly invertibility and interpolation, instead of "paper". Both exist; their types and axioms are audited in `lean/Audit.out`. |
| **O4** | Terminology. `V_pf` (E00/SPEC "proof-dependent") includes kernel work that depends only on the challenges: P-W, P-vec, D folds, scalar updates. Define `V_pf` as "all online verifier work outside `V_in`". |

---

## 1. Method

| item | how |
|---|---|
| Inputs read | `Bizook/Scaffold/{README.txt, SCOPE_UPDATE.txt}`, the B01/E00/B00/B02 cards in `tasks.json`, `evidence/HANDOFF_TECH_LEAD.md`, `E00.md` (v2, FC-0…FC-12, §4.4–§4.6, §9, §11), SPEC v3.3.1 §0, §2, §3.3, §5–§8.3, §12, §13, `DECISIONS.md` (D-4), `G04_FINAL.md` §3.5, B01.md and `costs_check.{py,out}` in full. |
| Lean read | `P00`, `P01` (§1–§4), `R00` (§1–§4), `M02` (§4–§5, §8), `M03`, `C07`, `I04`, `P04` (header, `view_eq_simOf`), `TargetsProfiles`, `InterfacesRev2` (whole file), and `TargetsRev2` (extractor core, slots, front/back leaves, ledger, V01). `Upstreaming/NovelBasis{,FFT,Pad}.lean` (definitions). |
| Hashes | Every Lean/evidence hash in B01 §1 re-hashed: identical at the start of this review. During the review the coordinator moved three files: `tasks.json`; `TargetsRev2` to rev 7, where only the H04 slot families gained `idx`; and `TargetsProfiles`, where only the H04 `example` changed. None affects B01 (R5). |
| Lean audit | `lean/Audit.lean` → `lean/Audit.out`: `#check` of the 24 cited facts (types match B01's descriptions) and `#print axioms` for 17 of the theorems. All use standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx`. |
| Re-runs | B01 `costs_check.py`: byte-identical to its `.out`. `g03_params.py` and `e00_costs.py`: byte-identical to their committed outputs. |
| Own closed forms | `scripts/review_costs.py` → `.out`: own Lean-profile parser, own replica of the InterfacesRev2 schedule, own counts. 125 checks, 0 mismatches. Deterministic. |
| Own algorithm regressions | `scripts/review_algos.py` → `.out`: GF(2^16), `β_j = x^j`, the Lean novel basis and affine domains, counted multiplications. 67 checks, 0 mismatches. Deterministic. |

---

## 2. Item (1): pseudocode ↔ Lean definitions

**Prover (B01 §5.1 vs `P00.proverKind`).** Every row maps to the cited definition, and every cited line number is
correct.

| B01 row | Lean definition | finding |
|---|---|---|
| R1.b | `w1Cols = placeLevel0 (msg1Of w M) pads0` | matches |
| R1.c | `wordCell (encInter …)` | matches |
| R2 | `frontObsMu = m_{1,1}+m_{1,2}+m_{1,3}` | matches; independent of `τ` |
| R3…ℓ+2 | `frontMsgOf … (j−1)` | matches; `ε` is the round-2 challenge |
| Rℓ+3 | `f2H = f2Of p2 (ρ1, ρ2, ρ1ρ2, ρ1·bAt + ρ2·aAt) M` | matches; `aAt = mleEval(rowTable A)(α)` is the last A-table entry (Lemma F) |
| Rℓ+4 | `.gadget` | matches; `λ = fch(ℓ+3)` |
| fold | `foldMsgAt` | matches: `(c0, c2) = (Σ⟨v_lo,k_lo⟩, Σ⟨v_lo+v_hi, k_lo+k_hi⟩) + stageObsAt` |
| switch | `colsAt (s+1) = placeNext(fold v, p_{s+1})` | matches; kernel from `R00.stageIn` |
| blinders, terminal | `blindCell`, `termCell` | match |

Two details B01 gets right:
- The prover's kernel comes from `R00.stageIn` on the **challenge-only view** `chv ρ`. Only `.ker` and `.σ2` are
  used, and those depend on the challenges alone (`sigma1` reads `λ, η, ε, τ, α`, never `T, U, R`). So the prover's
  kernel equals the verifier's.
- B01 omits SPEC §7.1's hidden-constant term `c·∏θ·Y`. P00 omits it too: it touches only the unsent `c1`.

**Verifier (B01 §6.2 vs `P01.decisionCore` = `decide TermChecks` on `R00.stageIn`).** Steps 1–16 reproduce:
- `pub` (`R = frontRun`);
- `start0` (`σ1` placed, `σ2Init`, `muBatch`);
- `runAt`/`foldStep`, `FEnd`, `switchStep` (`run + Σ_u ζ_u FEnd(Q_u)`, `switchKernel`);
- `σ2End = sigma2Next`;
- `TermChecks`' three conjuncts.

The algebra `eqPoly τ α = Π(1+τ_i+α_i)` holds in characteristic 2 (checked). The only replacement is R00's dense
kernel → Lemma K, which is stated as paper.

**Extractor (B01 §7.2 vs `G06R2.EB` / `DB` / `extractCore`, `C07.decColRS` pinned by `decColRS_def`).** Steps 1–8
match:
- `firstWordOf`, then `decAll`/`col`;
- ArkLib BW inside `bwDecCol`;
- the `degree < K` test;
- `triCoeffs` (replaced by P-coef, a paper equality);
- `agreeSet` with `need = n0 − rad0`;
- `wpart`.

**Simulator (B01 §8.2 vs `M03.sim = simOf verifier (M02.psi b cs) M02.canon`, `rfl`).** Every step matches
`canon/firstOcc`, `readY`, `M02.stageIn`, `blindCell`/`muPrime`, `psiKind`. `−` versus SPEC's `+` agrees in
characteristic 2. `simOf` keeps only the answers (`.2`).

**No B01 step computes something different from its Lean counterpart** (modulo the stated paper equalities). Lean steps
not spelled out in B01's pseudocode, all harmless:
- ArkLib BW's early `‖f‖₀ ≤ e → some 0` branch and its `Q % E = 0` test are inside "Dec". They are covered by Lemma E's
  value equality, and the cost bound covers them.
- `readThenDecide` reads in a fixed order and overlays the answers. That is data movement; reads are charged as
  `Q_tot`.
- P00 is stateless: it recomputes each string from the coins and `ρ_{≤i}`. B01 discusses this explicitly (§5.1).

---

## 3. Item (2): independent re-derivation (`scripts/review_costs.out`)

### 3.1 Shapes and exact measures (own schedule replica = Lean defs = B01; all equal)

| | `smr16` | `smr20` | `smr24` | `smr24fb` |
|---|---|---|---|---|
| `B0` / `n0`; `⌈log2 K0⌉` | 2^12 / 2^14; 13 | 2^16 / 2^18; 17 | 2^20 / 2^22; 21 | same as `smr24` |
| rounds `ℓ+5+Σμ+S` | 31 | 40 | 49 | 49 |
| `L_tot` (oracle + explicit) | 299,630 (299,008 + 622) | 4,756,122 (4,755,456 + 666) | 76,059,302 (76,058,624 + 678) | 76,059,305 |
| reads `≤` (`=` `readBound` `=` `Σ queriesOf`) | 5,637 | 7,678 | 9,654 | 9,757 |
| expected distinct reads (with replacement) | 5,535.2 | 7,580.4 | 9,557.3 | – |
| prover coins / `simDim` | 5,376 / 5,372 | 7,420 / 7,406 | 9,384 / 9,384 | 9,484 / 9,484 |
| verifier challenges (field + index; bits) | 196 + 416 (29,993) | 331 + 546 (49,794) | 466 + 667 (69,995) | 470 + 674 (70,614) |

- `smr19` and `smr23` also agree.
- Admissibility (`ShapeAdm` + `RSLevel 128` + `RSAux 128`) was re-implemented independently: OK at all six shapes.
- **Ledger-free strengthening of FC-11's ratio clause.** B0's explicit terminal is read in full and has `K1 ≥ q`
  cells, so B0 reads `> q` under any B0 convention. Hence `Q_B0/Q_SM > q/Q_SM` = 136.6 (2^20) and 1737.8 (2^24), both
  `≥ 32`. No B0 ledger is needed.

### 3.2 Prover, including the level-0 encoding

My own count, in multiplications:

| | `smr16` | `smr20` | `smr24` |
|---|---|---|---|
| own | 3,369,956 | 63,712,375 | 1,180,585,082 |
| B01 | 3,500,995 | 65,809,482 | 1,214,139,457 |
| own below B01 by | 3.7 % | 3.2 % | 2.8 % |

Both are `+ 2·nnz`. The difference comes from:
- front pairs (8 + 4 vs 10 + 4);
- `2^ℓ − 1` vs `2^ℓ`;
- the `log` term in the kernel update.

The leading term `m0·(n0/2)·⌈log2 K0⌉` equals `2N(log2 N − 3)` exactly at every SM-R shape: 1,703,936 / 35,651,584 /
704,643,072. `P ≤ 2.5·N·log2 N + 30N` holds for both counts.

Two asymptotic checks:
- `N log2 N` coefficient: `2 + 1/8 + 4/15 + 1/60 = 289/120`.
- Level-1 oracle at `2^24`: `N/2`, because the level-1 rate is ≈ 1/8 after power-of-two rounding.

The P-tenc choice at level 0 (`(n0/2)⌈log2 K0⌉` against `t0·K0`) satisfies E00 FC-5's exclusion of point evaluations
at level 0.

### 3.3 Verifier: `V_set`, `V_in` (input/index/public kernel), `V_pf` (factored kernel)

| | `smr16` | `smr20` | `smr24` | `smr24fb` |
|---|---|---|---|---|
| `V_set` | 450 M + 15 I | 722 + 19 | 1,058 + 23 | 1,058 + 23 |
| `V_in` numeric, own (B01) | 332,315 (332,281) = 5.07N | 5,249,825 (5,249,783) = 5.01N | 83,895,255 (83,895,205) = 5.00N | 83,895,349 |
| `V_pf` own | 152,691 | 214,389 | 271,998 | 275,860 |
| `V_pf` B01 (its §6.4 formula re-typed = its stated number) | 157,823 | 221,684 | 281,374 | 285,333 |
| SPEC §12.4 leading term (re-typed = SPEC) | 188,705 | 264,176 | 334,134 | 339,806 |

`V_in` also includes `+ nnz + nnz_pub` multiplications, plus `p` `readInput` and `nnz` `readIndex`. Total online work
is therefore `Θ(N + nnz)`. My `V_pf` ≤ B01's (B01's is a slightly loose explicit upper bound, about 2–4 % above mine).

**Discrepancy 1 explained (SPEC §12.4 vs B01): net decomposition of SPEC − B01.**

| term | `smr16` | `smr20` | `smr24` | `smr24fb` |
|---|---|---|---|---|
| (a) factored query terms at the terminal: SPEC charges `N_S`, B01 `B_{S−1}+log` (Lemma K: the terms live on the body) | +21,128 | +38,225 | +55,322 | +56,682 |
| (b) dense tail `t(κ+C)` at the last level (no switch, so it does not exist; SPEC-only) | +20,139 | +20,286 | +20,286 | +20,860 |
| (c)–(f) B01-only or larger charges: P-W `2d` vs `d`, check-3 `2d2 + log` extras, front and fold recursions, D folds, scalar updates `2μ_{s'}` at every later stage (SPEC charges `μ_s` once) | −10,385 | −16,019 | −22,848 | −23,069 |
| **net** | **30,882 (16.4 %)** | **42,492 (16.1 %)** | **52,760 (15.8 %)** | **54,473 (16.0 %)** |

Both counts are `N`-independent at a fixed schedule. B01's count is the faithful explicit count of its algorithm. The
SPEC number is a leading-term estimate that over-charges (a) and (b) and under-charges the per-later-stage scalar
updates (R7).

### 3.4 Extractor (Berlekamp–Welch cubic / Gao quadratic)

| | `smr16` | `smr20` | `smr24` |
|---|---|---|---|
| BW, B01 bound `m0(n0³ + 5n0²)` | 2^46.0 | 2^58.0 | 2^70.0 |
| BW, my Gauss–Jordan count | 2^45.0 | 2^57.0 | 2^69.0 |
| Gao, B01 / mine | 2^34.21 / 2^33.94 | 2^42.21 / 2^41.94 | 2^50.21 / 2^49.94 |

All figures are field multiplications. Inversions: `≤ m0·n0` for BW; for Gao, B01 bounds them by `≤ m0(n0+3)` and my
count is lower. Exactly at SM-R,
`m0·n0³ = N³/4` and `5·m0·n0² = 5N²`. BW at 2^24 is about 2^84–2^85 GF(2^128) bit operations.

**Discrepancy 2 explained (coefficient conversion).** Per column at 2^24:

| step | cost |
|---|---|
| Horner `n0·K0` | 2^42.0 |
| inverse LCH14 `(2^k/2)k` | 2^24.4 |
| Gao `5n0²` | 2^46.3 |
| BW `n0³` | 2^66.0 |

So the conversion order never changes the total, which is B01's conclusion. For BW, the Horner evaluations are computed
anyway by ArkLib's distance test `Δ₀(f, p.eval ∘ ωs)`. B01's wording is overstated, and SPEC/E00/G04 undercount (R6).
The Lean conversion `triCoeffs` (top-down) is itself quadratic or worse; B01 replaces it by P-coef, and the two are
equal (PART C, below).

**Discrepancy 3 explained (`nnz` and constants).**
- SPEC/E00 write `3nnz` with `nnz` per matrix (E00 §3.4). B01 uses `nnz = nnz_A + nnz_B + nnz_C`. The two are the same
  count.
- B01 adds the explicit `3q` combine for `σ1` and `nnz_pub` (2 multiplications per public entry), which SPEC leaves
  implicit.
- Front constant: SPEC "≈16·2^ℓ", B01 `14·2^ℓ + 3ℓ` (+ `2^ℓ` for `eq`), mine `12(2^ℓ − 1) + 3ℓ`. All are consistent
  upper bounds.

### 3.5 Simulator

| | `smr16` | `smr20` | `smr24` |
|---|---|---|---|
| samples (field + index) | 5,568 + 416 | 7,737 + 546 | 9,850 + 667 |
| work `≤ V_in + V_pf`, B01 | 490,104 | 5,471,467 | 84,176,579 |
| work, mine | 485,006 | 5,464,214 | 84,167,253 |

Work also includes `+ nnz + nnz_pub`, so it is `Θ(N + nnz)`. All B01 figures match.

### 3.6 Toy-field regressions of the paper steps (`scripts/review_algos.out`; regression, not proof)

| part | result |
|---|---|
| **A** P-enc | LCH14 forward transform on a zero-extended `K`-vector equals `Enc(rsFam)` for `K ∈ {1, 2, 3, 37, 64, 65, 200, 256, 300, 512}`, `n = 512`. Counts are **exactly** `(n/2)⌈log2 K⌉`. |
| **B** P-tenc | Transposed transform on `Σ ζ_u e_{Q_u}` (with a repeated position and a zero `ζ`) equals `Σ_u ζ_u Bas(Q_u)`. Counts exactly `(n/2)⌈log2 K⌉`. |
| **C** P-coef | Inverse LCH14 on the first `2^k` evaluations equals C07 `triCoeffs`, with zeros above `K`. Counts exactly `(2^k/2)k`. |
| **D** P-W / P-ev / P-vec | `≤ 2d`, `= K−1` and `= K−B` multiplications, matching direct evaluation. |
| **E** Lemma F | Table folding equals `P00.frontMsgOf` evaluated literally (dense MLEs) in every round, three trials including degenerate challenges. Final A/B entries equal `aAt`/`bAt`. B01's grouping uses exactly 10 M per pair (mine 8), folds 4, `eq` `2^ℓ − 1`. |
| **F** Lemma K | Factored kernel `P + D + Σ a·basis(·)(y)` equals R00's dense `kEnd` (`stageIn`/`switchKernel`/`foldsN`/`placeNext`) on 7 shapes × 2. Coverage: column widths 1/2/4/8/16 (`μ = 0` included), mixed widths, zero `θ` and `ζ`, repeated query positions. `⟨u_a, k'⟩` agrees. Counted multiplications ≤ B01's §6.4 pieces (switch, D folds, scalar updates, terminal). The precondition-failing shape shows R1. |
| **G** Lemma E | BW with Gaussian elimination (ArkLib structure) and Gao, at `n = 64, 128`: complete within `e`, sound (outputs within `e`, `deg < K`), and agree on every word including beyond-radius ones. Measured counts are about `0.5n³` and `2.8n²`, within B01's `n³ + 5n²` and `5(n+2)²`. |
| **H** `E_eff` end to end | (i) `e` corrupted rows return the committed matrix (AGR). (ii) Every column decodes but the common agreement is `< n − rad`, so the result is the default (FAR). (iii) A column beyond the radius takes the FAIL branch to the default. |

---

## 4. Item (3): claim hygiene and the paper lemmas

**Claim hygiene.**
- **No unqualified sublinear-verification claim.** §0.3 says "No sublinear verification is claimed" and gives
  `V_in = Θ(N + nnz)`. §6.4 says "not holographic". §14 lists holography as not claimed.
- **No compiled-bytes, wall-clock or Rust number.** grep finds only negations; the GF(2^128) bit-operation counts are
  arithmetic, not measurements.
- **Unproved items stay unclaimed:** FC-11 (`Σκ`), a quasi-linear decoder, a Lean-computable extractor, costs at
  non-exhibited `N`, machine-checked counts, and Rust correspondence.

**The paper lemmas** (B01 claims them as paper proofs, correctly labelled).

| lemma | assessment |
|---|---|
| **Lemma F** | Sound. The affine-in-each-coordinate property holds for `mleEval` and `eqPoly`. The LSB-first fold induction matches `frontPt`/`frontCubeSum`, and the mask part is copied. Note (not a gap): B01 writes `Δ = E1 + E0` (characteristic 2), whereas `frontMsgOf` is stated over any field with `−`; fine under `CharP F 2`. Confirmed by PART E. |
| **Lemma S** | Sound. The F03 layout is `rowIndex = finSumFinEquiv`, `colIndex` public `j ↦ j`, private `k ↦ n_x + k`, zero padding elsewhere. `denoteMat` sums duplicate entries. One pass gives `r_A, r_B, r_C, zM(0)` in `nnz + nnz_pub`. |
| **Lemma K** | **Sound** at the stated precondition `K_s − B_s ≤ B_s` (holds at every exhibited profile; worst ratio 135/2048 at `smr19` level 1, recomputed). Details below. |
| **Lemma E** | Sound. Lean core audited: `C07.eq_decSpec_of_dc` plus `bwDecColWith_dc`/`_sound` (any `SolverSpec` solver). Paper parts: Gaussian elimination meets `SolverSpec` (standard); Gao is complete and sound (cited; soundness is a one-liner, O2). The inverse-LCH coefficients equal `triCoeffs` by uniqueness, with Lean ingredients available (O3). |
| **P-tenc** | Transposition principle (Tellegen/Bordewijk) applied to a linear straight-line program with input-independent twiddles. Sound; PART B shows the counts are attained exactly. |
| **P-coef** | Sound (PART C). |

Lemma K in detail. Each ingredient is either Lean or standard algebra:
- `basis_block_factor` (Lean, audited), with `r = log2 B_{s+1}`, `L = c`, `j < 2^r`.
- `basis β k i = Π_{set bits} Ŵ_j`, so `basis(c·2^r) = Π_{c_h=1} Ŵ_{r+h}` (needs `r + μ < d_{s'}`; true).
- `eqw(θ)_c = Π_h (c_h ? θ_(h) : 1+θ_(h))`, with the top bit bound first.
- Linearity of `foldsN`/`placeNext`.
- Tails `[B_s, K_s)` move into the next carried region, which also carries the level-`s` pad images. Fresh pads stay
  zero (`switchKernel` places with zero pads).
- `basis β k i` depends on `k` only through truncation, so terms from different levels use the same polynomials for
  `i < B`.

Two gaps, neither affecting any exhibited number:
- **R1:** the fallback cost claim.
- **R2:** the `O(·)` summary presumes small `C_s`.

PART F confirms the identity, including with a precondition-failing shape.

---

## 5. Item (4): FC-0 … FC-12 status (reviewer's assessment)

Dependency classes: **L** = Lean, **P** = paper (this review found it sound), **X** = exhibited set only,
**Λ** = values use the unproved ledger `t_s` (V02–V04, S06), **Q4**, **D-4**, **G-4**, **AN** = admissible-`N` item.

| FC | B01 label | reviewer | genuinely met by the derivations? | depends on |
|---|---|---|---|---|
| 0 | MET-P | **agree** | yes (maps verified; Lemmas F, S, K, E, P-tenc, P-coef sound; Gao branch by citation) | – |
| 1 | MET-L + MET-P | **met; relabel (R3)** | formula: data L + sum P/COMP. Level-0 bound general. `Σ_{s≥1}` bound X. | Λ (numbers) |
| 2(a) | MET-L | **met; relabel (R3)** | per-string L (`P01`); `Σ = readBound` P/COMP | – |
| 2(b) | MET-P\* + COND | **X only; interval form not met (R4)** | yes on {2^16, 2^19, 2^20, 2^23, 2^24} | Λ, AN |
| 2(c) | COND | **COND** (also needs `C_s` small, R2) | no | Λ, growing fields, AN |
| 3 | MET-P\* + COND | **X only; ∀N clause not met** | `E_tot` 622/666/678; `N_S = 403 ≤ 512` only under reading (A); (C) fails | Λ, **Q4**, AN |
| 4 | MET-L | **agree** | yes (`length_schedule`) | – |
| 5 | MET-P | **agree** | yes (own count ≤ B01) | – (forms) |
| 6 | MET-P | **agree** | yes | – |
| 7 | MET-P\* (a,b) + COND (c) | **(a) met (Lemma K); (b) X only; (c) COND** | yes at X | Λ, AN (R2) |
| 8 | MET-L + MET-P | **agree** | yes | – |
| 9 | (i) L, (ii) P, (iii) P except literal clause, (iv) L/P | **agree** | (i) L for the Lean `E_B`, P for `E_eff`; (ii) yes (BW cubic explicit; Gao by citation); (iii) no search, but `Classical.choose` sits in ArkLib `linsolve`; (iv) yes | **D-4** (iii) |
| 10 | MET-L + MET-P | **agree** | yes | – |
| 11 | NOT CLAIMED MET | **agree — correctly not claimed** | primitive costs P; O1 L; ratio clause robust (§3.1); `E_tot ≤ 1024`; `N_S ≤ 512` (A) | Λ (`Σκ` unproved), **G-4** (`smr24` vs `smr24fb`), **Q4**, AN |
| 12 | MET-L + MET-P | **agree** | yes | – |

**Summary.**
- **Met by the derivations, ledger-independent as forms:** FC-0, FC-1 (formula and level-0 bound), FC-2(a), FC-4,
  FC-5, FC-6, FC-7(a), FC-8, FC-9(i)(ii)(iv), FC-10, FC-12.
- **Met only at the exhibited sizes and through ledger-derived `t_s`:** FC-1's `Σ_{s≥1}` bound, FC-2(b), FC-3,
  FC-7(b).
- **Conditional:** FC-2(c), FC-7(c).
- **On Q4:** FC-3 and FC-11's terminal clause.
- **On D-4:** FC-9(iii).
- **Not met / not claimed:** FC-11.

---

## 6. Item (5): Berlekamp–Welch `2^58 … 2^70`, "concretely infeasible", and D-4

**The claim is fine under E00.**
- E00 FC-9(ii) asks for `T_dec` to be an *explicit polynomial*, with D-4's proposed must being `≤ c·n0³`.
  `DECISIONS.md` D-4 says: "explicit polynomial-time unique decoder with FAIL branch, explicit `deg f_c < K0` check and
  common-agreement check; Lean instance BW; B01 paper algorithm Gao".
- B01's BW count `n0³ + 5n0²` per column is explicit and cubic, with `c = 1 + 5/n0`, so it meets the must. The
  contract has no runtime clause, and E00 never required concrete feasibility.
- B01 states plainly that the cubic bound is infeasible at 2^24: `2^70` M, about `2^85` bit operations. My tighter
  Gauss–Jordan count, `2^69`, does not change that. B01 also says that the meaningful bound is Gao's `≈ 5N²`
  (`2^50.2`), which rests on a cited theorem.

**What D-4 still requires, and its status:**

| D-4 requirement | status |
|---|---|
| FAIL branch, explicit degree check, common-agreement check | present in `C07.bwDecCol` / `extractCore` and in `E_eff` |
| BW as the Lean instance | `decColRS_def`, `rfl` |
| Gao on paper | B01 gives it with an explicit count; correctness cited (O2) |
| Computable adapter: is `Classical.choose` in the Lean `E_B` acceptable? | **Open, user/policy.** The solver-parametrized half already exists in C07 §6 (`SolverSpec`, `bwDecColWith_dc/_sound`). What remains: (a) instantiating the slot with a choice-free solver proved to meet `SolverSpec`; (b) computable polynomial arithmetic, if "`#eval`-computable" is meant. B01 correctly marks FC-9(iii)'s literal clause NOT MET by the Lean instance. |

---

## 7. Item (6): agreement with the security witnesses

**Extractor.**
- `I04.agree_rs` (audited type): `EB P.toParams.code (decColRS P) prover verifier x pf c = (decSpec … (firstWord pf)).elim 0 (wpart l0 q)`
  for every transcript, with no premise beyond `RSParams`. This matches B01 §7.1 and §13.
- `E_eff = E_B` follows by Lemma E (paper over a Lean core); PARTs G and H confirm it.

**Simulator.**
- `M03.sim = simOf verifier (psi b cs) canon` (`rfl`), and `sim_eq_steps` (`rfl`).
- `P04.view_eq_simOf` (audited; premises `Adm`, `Sat`): honest view = `M03.simOf (P01.verifier b cs) (M02.psi b cs) M02.canon x (ρ, obsOf …)`.
- B01's `S_eff` follows `M02.psi` step by step, replacing dense kernels by Lemma K (paper).
- The description agrees, except for the stale "M07 (working)" status (R5).

**Verifier.** `P01.readSet_verifier`, `queriesFor_verifier` (= `V01.Target`) and `decisionCore_iff_termChecks` are
audited, and their types match B01 §6.1.

---

## 8. Non-blocking observations (for the SPEC owner, V04 and the admissible-`N` item)

1. **LAY-DP overflow and FC-7.** `V_pf`'s `N`-independence is a profile property, not a structural one (R2). Under
   SM-R, `B0` is the largest power of two `≤ ⌈N1/16⌉`. Unless `N1` lies just above `16·2^k`, the overflow
   `C_0 = ⌈(N1 − 16B0)/16⌉` is `Θ(N)` (up to about `N1/32`), and `t0·(κ0+C0)` dominates `V_pf`.
   - The G06_review sweep tried only `N = 2^k`.
   - At `N = 1.125·2^20` and `1.25·2^20` the geometry terminates (budget not evaluated) with `V_pf ≈ 1.4N` and `2.4N`.
   - Any "all `N ≤ 2^24`" coverage must therefore control `C_0`, for example by rounding `B0` up with zero fill, at up
     to 2× level-0 cost.
2. **`κ ≤ B` margin at `e ≡ 3 (mod 4)`.** The terminal body is 128 and `κ_{S−1} = 125` (`smr19`, `smr23`): a 3-cell
   margin. A `λ_q` a few bits higher would push `κ_{S−1}` above 128 and make these sizes inadmissible.
3. **Level-1 rate ≈ 1/8.** `K1 = B1 + ~134` just exceeds a power of two, so `n1 = 2^{⌈log2 4K1⌉}` doubles the level-1
   oracle, to about 11 % of all oracle cells. This is a SPEC design choice, not a B01 matter.

---

## 9. Verified vs unverified

**Verified by me:**
- Every hash in B01 §1. `tasks.json`, `TargetsRev2` (rev 7) and `TargetsProfiles` drifted during the review; the
  changes are limited to H04 slot types and do not affect B01.
- All cited Lean definitions read, with line numbers matching.
- 24 cited Lean facts audited for exact types, 17 of them also for axioms (standard only; `lean/Audit.out`).
- M07's integration is taken from `tasks.json`; I did not rebuild it.
- B01, G03 and E00 scripts re-run byte-identically.
- Independent recomputation of every B01 table number at `smr16/19/20/23/24/24fb`: exact equality for the measures;
  for the work counts, my counts sit 2–4 % below B01's upper bounds.
- The SPEC §12.4 numbers and their decomposition against B01.
- The ledger evaluations `2^-100.430 / -100.645 / -100.100 / -100.521`: evaluation only.
- GF(2^128) primitive arithmetic: 33,045 bit operations per multiplication; inversion 14.04 M.
- Toy regressions of P-enc, P-tenc, P-coef, P-W/P-ev/P-vec, and Lemmas F, K and E, plus `E_eff` end to end.

**Not verified:**
- No Lean module was rebuilt: the oleans were loaded as found, and integration statuses come from `tasks.json`.
- Gao's theorem was not re-derived beyond the one-line soundness argument and the toy tests.
- The transposition principle was checked on toy sizes only.
- The quasi-linear monomial-to-novel conversion mentioned in R6 is cited from memory.
- The illustrative non-exhibited shapes in PART 8 have no budget check.
- No Lean proof exists of Lemmas F, S, K or E, or of any operation count (E01–E04 absent, optional).

---

## 10. Files (this directory)

| file | content |
|---|---|
| `REVIEW.md` | this report |
| `scripts/review_costs.py` / `.out` | independent closed forms, own counts, discrepancy decomposition, overflow sensitivity. 125 checks, 0 mismatches. |
| `scripts/review_algos.py` / `.out` | GF(2^16) regressions of the paper steps with multiplication counters. 67 checks, 0 mismatches. |
| `lean/Audit.lean` / `.out` | exact types of the 24 cited Lean facts and `#print axioms` of 17 of them. Standard axioms only. |
| `SHA256SUMS` | hashes of the files above |

Run from the lake root:
- `python3 -I evidence/B01_review/scripts/review_costs.py`
- `python3 -I evidence/B01_review/scripts/review_algos.py`
- `lake env lean evidence/B01_review/lean/Audit.lean`
