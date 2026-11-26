# Independent review of gate E00 ("Freeze efficiency requirements and classify B0")

Reviewer: independent E00 reviewer (fresh session), 2026-11-19, 20:25–20:55 CET. Lake root
`/Users/zitek/Documents/GitHub/bizook`. Written only under `evidence/E00_review/`; read-only everywhere else (no edit
to `tasks.json`, `SPEC.md`, E00 files, Lean files, lakefile or manifest). I was not told E00's conclusions are right
and did not assume so. Evidence classes as in the handoff: ESTABLISHED / PROPOSED / COMPUTATIONAL. Everything numeric
here is **COMPUTATIONAL (paper calculation)**: not Lean, not a measurement, not a proof of any error ledger.

Companion files (stdlib Python, deterministic; rerun diffs empty; about 1 s):
- `evidence/E00_review/e00_review_calc.py` (sha256 `0c28383e…264bf`) — independent re-implementation; does not
  import or copy `e00_costs.py` or `g03_params.py`.
- `evidence/E00_review/e00_review_calc.out` (sha256 `e4c3c77d…cebebd`).
- Command: `python3 -I evidence/E00_review/e00_review_calc.py > evidence/E00_review/e00_review_calc.out`.

---

## 0. Verdict

**ACCEPT WITH CORRECTIONS.** E00 is not ready to integrate as written. It can integrate after the eight must-fix
corrections M1–M8 (§9) are applied and the coordinator/user ratify D-1…D-5 on the evidence listed in §5.

Why not REJECT:
- The cost model, the measures and their separation are sound (§2).
- The CS-route closed forms agree exactly with SPEC v2 §12.2 and with a message-by-message enumeration
  (4,000 random tuples, Part F).
- The B0 classification is correct (§5, D-1).
- Every Rust layout and byte number reproduces from source (Part R). All 23 delta items check out against source in
  substance; D1 and D22 each contain one unsupported attribution, and D9 carries stale G03 text.
- E00's own numbers, SPEC v2 §13 (E, E′zp, E′) and two G03_soundness B0 rows all reproduce exactly (14/14).

Why not plain ACCEPT. Five substantive defects:
1. **The headline profiles violate E00's own FC-7 layout rule.** Part C's level ≥ 1 column lengths (264; 4104, 257;
   65544, 4097, 257) are not powers of two. Its own §4.5 says the tensor shortcut then fails. So the profiles behind
   "10×/122×/1562× fewer reads", "T ≤ 264", "E_tot ≤ 494" and "25×–5182× less verifier work" do not meet FC-7.
   - Without the shortcut, the verifier-work ratio is 13–18× (Part V).
   - FC-7-compatible layouts give reads 8,107/10,641/13,077, ratios 8.2/98.6/1283, `T = 512`,
     `E_tot` 709–749 (Part S). These still meet the *proposed* FC-11.
2. **The 122× ratio is presented as more than an illustrative paper count.** §0 and §6 state it unqualified, the
   FC-11 row says "meets", and §12 lists the profiles under **Verified**. In fact they are exact evaluations of an
   **unproved** recursive ledger (U-E3/U-E4; SPEC v2 T1/T2). E00 never claims compiled bytes or wall-clock time, but
   the qualifiers are missing exactly where the number is used.
3. **U-E4 contains a false claim.** E00 says "a factor c_0 would tighten admissibility but not change costs". Under
   a column factor, the N = 2^24 profile changes as follows:
   - With SPEC's width convention, the MCA terms of all levels use `(1 − 2^-18)` of the 2^-100 budget; level 0
     alone uses 96.9%. The profile survives only at `λ_q = 120–121`, with `t` 145–179 and reads +16–18%.
   - With E00's own §4.3 width index, it is **infeasible** (MCA alone 2^-99.42).
   - `m0 ≥ 32` at rate ≤ 1/4 is infeasible either way. The repair, rate ≤ 1/2, costs `t = 249` and 20,919 reads.
   - The 2^-100 totals at 2^24 therefore depend on the factor-1 library result (ArkLib A27 plus four bridges), which
     E00 says it did not check.
4. **Much of E00 is stale relative to SPEC v2.** E00 read SPEC v1 (`ebbca64c…`, now archived). The finding that
   "G03 fails E00" (§0.5, §7.1), the references to G03's "frozen/default 3δn<d" (§2, §5.1, D9, §12) and the tasks.json
   `g03_impact` text all describe v1. SPEC v2 `d3c0301d…` proposes `B[Σ]` with B0 = Σ₀, relUDR by default, and E-pow2.
5. **FC-2/FC-7 lack an explicit quantifier over the admissible N range.** Over a fixed field the MCA cap forces `c_0`
   to grow with N, so "no term proportional to q" can hold only on a stated N range. E00's own §5.1 note concedes
   this, but the criterion text does not carry it. The FC-1 inequality is also violated by a pow2 layout that E00's
   §4.5 permits (Part FC1).

Thresholds `T ≤ 512`, `E_tot ≤ 1024`, ratio ≥ 32 from N = 2^20 and `Σκ ≤ 2^-100` are treated throughout this review
as **PROPOSALS**, never as facts.

---

## 1. Inputs read (sha256 at read time)

| input | sha256 (prefix) | note |
|---|---|---|
| `evidence/HANDOFF_TECH_LEAD.md` | `dc3fc9e9` | entry point |
| `Bizook/Scaffold/README.txt`, `SCOPE_UPDATE.txt`, `RESOLVE_CONSTRUCTION_PROMPT.txt` | `b43a56e3`, `f60ce46e`, – | SCOPE_UPDATE differs from the `a8c6fc26` E00 recorded (file mtime 20:18). The E00-relevant clauses are present in the current text; the recorded version is not available to diff. |
| `Bizook/Scaffold/tasks.json` (E00/B01/G03/G02/B00/E01 cards) | `6f463c29`, re-read as `f77eb7ff` (mtime 20:35) | differs from the `e6386b24` E00 recorded. The E00 card now carries E00's summary and a coordinator note that "thresholds D-3 and formulas are PROPOSALS". Its `g03_impact` still describes SPEC v1. |
| `evidence/E00/E00.md`, `e00_costs.py`, `e00_costs.out` | `cc0a7194`, `43bc2ecf`, `916668f3` | unchanged during the review; the script rerun diffs empty |
| `evidence/G03/SPEC.md` v2, read in full | **`0d9f15ab5ebec6a8…`** (20:27 snapshot) | as instructed: PROPOSED, under revision |
| `evidence/G03/SPEC.md` v2, latest | **`d3c0301d885cd974…`** (pinned in `evidence/G03/SHA256SUMS`, 20:34) | diffed against `0d9f15ab`. Changes: Profile E′ (exact E-pow2), §19.1 T1–T5, an E00 cross-map, labels. Sections 8.4/8.5/12.2 are unchanged. |
| `evidence/G03/checks/g03_params.{py,out}`, `g03_rcs_check.out` | `22d4fcc4`/`a37514c9`, `8bc0de32` | latest; the g03_params rerun diffs empty |
| `evidence/G03_soundness/ANALYSIS.md`, `params.py` | `be93f869`, `d69c21e1` | B0 only, as the handoff says |
| `rust/bizook/{DESIGN.md, src/protocol.rs, src/code.rs, src/merkle.rs, Cargo.toml, results/bench-20261118.txt}`, `rust/README.md` | `837a82e2`, `33f1a710`, `2066f6dc`, `5d59898a`, `d5fa9f9e`, `7e3725be` | identical to E00's hashes |
| ArkLib `51a35e41` `ProximityGap/Errors.lean:1063`, `BCIKS20/EpsCa.lean:179`; VCVio `fc54dd3d` `MeasuredProgram.lean` (`65447006`); ArkLib `Resources.lean` (`da9de35a`); `Upstreaming/NovelBasisPad.lean` (`basis_block_factor`); `Bizook/PROTOCOL_AUDIT.txt` (`37210ff7`); Zook extract (`eec84767`) | – | read to check E00's citations |
| `evidence/G03_review_v2/REVIEW.md` (peer), `evidence/G03_proximity/PROXIMITY.md` (supporting worker) | – | read only after my own computations, as cross-checks. They are not relied on. |

E00 §1 typo: the `evidence/G04_prep/DOSSIER.md` hash is `799ce8da…` (file mtime 19:51, before E00), not `799ce8db…`.

Housekeeping observation: `evidence/E00/__pycache__/e00_costs.cpython-313.pyc` appeared at 20:48:36. It was created
by `evidence/G03_proximity/scripts/prox_ledger.py`, which imports `e00_costs` (its line 135; that file's mtime is
20:48:35), not by this review. E00's directory now has a file its owner did not write. The coordinator should decide
whether to remove it.

---

## 2. Task item 1: the efficiency criteria FC-0…FC-12

### 2.1 Separation of measures

All the required measures are separated, and none is defined by Rust:
- **oracle/proof length:** M1 `L_tot`;
- **queried field cells:** M2 `Q_tot`, distinct per string, rows counted at their width, rejection paths included;
- **direct messages:** M3 `E_tot`, cells read in full;
- **verifier work:** M6 setup; M7 `V_in` (input and index) versus `V_pf` (proof-dependent);
- **prover work:** M5;
- **compiled bytes:** §3.1 and BD-2/BD-3, kept out of the IOP measures;
- **public-input/matrix access:** §3.4, FC-8, `V_in`;
- **preprocessing:** FC-6, D-5; no holography (U-E1).

One gap: `L_tot` counts every cell, oracle or not. The paper will need oracle length `L_tot − E_tot` reported
separately (minor m1).

### 2.2 Per-criterion assessment

| ID | Well-posed? | Non-vacuous / non-accidental | Finding |
|---|---|---|---|
| FC-0 | yes | yes | Good: costs must concern the model's own algorithms. |
| FC-1 | formula yes; inequality **no** | yes | The leading-term inequality `Σ_{i≥1} c_iM_i ≤ 2S_0/(c_0ρ_min)` fails by 6.1% / 6.6% at N = 2^20 / 2^24 for the zero-padded pow2 layout (E′zp) that §4.5 permits (Part FC1). The pow2 rounding at level 1 can nearly double `S_1`. Fix: constant 4, or state it with the actual `S_1`. Since B01 must give explicit constants, this matters. |
| FC-2 | **needs quantifiers** | yes | "Contains no term proportional to q, N or nnz … for every admissible parameter tuple" fails over a fixed field. Once `n0/\|F\|` caps the column length, `c_0`, and hence `t_0·w_0`, must grow with N (E00's own §5.1 note). The "Equivalently, Q_tot ≤ …" clause is an upper bound, not an equivalence. Fix (M7): (a) a shape clause (`Q_tot` is a function of schedule parameters only); (b) an explicit admissible N range for each fixed-field profile family; (c) the asymptotic reading only for field families with `\|F\| ≥ 2^λ·poly(N)`. |
| FC-3 | yes | yes | Fine. `E_tot` includes the `K2` mini-terminal, about 129–141 cells. |
| FC-4 | yes | yes | Fine. With pow2 rounding, `K ≤ log2 S_0 + r` rather than `log2 S_0`; still `O(log N)`. |
| FC-5 | yes | yes | "exact butterfly count": `E(M,ℓ) = (M/2)⌈log2 ℓ⌉` is an **upper bound** (H-enc says ≤; Rust's partial top butterfly is cheaper). Minor wording. |
| FC-6 | yes | yes | Fine. |
| FC-7 | yes, given the layout | yes | The split `V_in`/`V_pf` is the right non-holographic statement. The `V_pf` bound needs the factored kernel. §4.5's precondition ("power-of-two column lengths, else the factorization fails") is right for levels ≥ 1 but too strong at the 0→1 reshape (see 2.4). E00's own Part C profiles do **not** meet it (§3.4). Same N-range quantifier issue as FC-2. |
| FC-8 | yes | yes | Fine. |
| FC-9 | yes | yes | Fine. The §4.6 decoder omits the per-column FAIL branch explicitly (SPEC §8.1 has it) — minor m2. |
| FC-10 | yes | yes | Fine. |
| FC-11 | yes, **as a proposal** | non-vacuous, weakly discriminating | Thresholds are proposals (D-3). The CS-route column's "meets" depends on (i) the unproved recursive ledger, (ii) the factor-1 MCA result, and (iii) the unproven primitive-cost clause (O1 normalizers). Its numbers are for non-FC-7 layouts. The ratio-vs-B0 clause is relative to a non-succinct baseline: a fixed Rust-shaped `r = 1` schedule already gives 83× at 2^20 but fails `T ≤ 512` (E00 Part S). `E_tot ≤ 1024` is implied by `T ≤ 512` at these sizes (`E ≤ 512 + 141 + 76 + 32`). See D-3. |
| FC-12 | yes | yes | Matches SPEC §12.2 prover randomness exactly. |

### 2.3 Is the "122×" ratio presented as more than an illustrative paper count?

**Yes.** Where it appears:
- §0 item 2 ("At equal conventions it reads … 122× …"), unqualified;
- §6 "Justified final: No", used as evidence;
- FC-11 CS column, "meets (Part C: ratios 10.0, 121.9, 1561.6 …)";
- §12, listed under **"Verified"** ("Illustrative profiles … exist with Σκ ≤ 2^-100").

Only the script docstring and the Part C header say "illustrative".

What the number is:
- an exact rational evaluation of a ledger whose recursive rows are unproved (SPEC v2 T1, T2 are [PAPER]; G03_soundness
  analysed B0 only);
- computed on layouts that fail E00's FC-7;
- not a compiled-size or wall-clock ratio, and E00 never claims that it is.

The RESOLVE_CONSTRUCTION_PROMPT says the same: "The illustrative 122x read ratio is not a proved compiled proof-size or
wall-clock speedup." Correction M1.

### 2.4 Observation on §4.5 (advisory to the lead/G03; not an E00 defect by itself)

At levels ≥ 1, power-of-two column lengths are needed. At the 0→1 reshape, a truncated last column (`K_0` not a
multiple of the level-1 column length) still gives a **two-piece factored kernel**:
- the cost is O(1) extra scalars per query point per level, plus one partial sum at the terminal;
- it does not cost `O(K_1)` per query, as SPEC v2's E-pow2 note claims.

Evidence:
- the factorization is Lean-proved: `Upstreaming/NovelBasisPad.basis_block_factor`, `basis(2^r·L + j) = basis(2^r·L)·basis(j)`;
- dense equals two-piece factored in 240/240 GF(2^8) trials, with at most 2 pieces (Part K, regression only).

Consequence: SPEC's Profile E′ (exact reshape) is sufficient but not necessary for FC-7. E′ doubles `K_0` (65,659 to
131,072 at 2^20) and raises `t_0` from 123 to 151. The zero-padded E′zp would give 9,745–9,760 reads at 2^20 instead
of 10,641–10,656 (−8%). This is the lead's choice (G03 Q4).

---

## 3. Task item 2: recomputation and reconciliation

### 3.1 Reproduction (Part P; all exact)

| source | items reproduced | result |
|---|---|---|
| `e00_costs.out` Part C/U | CS `Q` 6,611 / 8,610 / 10,744; `E` 461/474/494; `T` 264/257/257; `R` 31/40/49; `L` 1,083,853 / 17,336,794 / 277,383,662; Σκ 2^-100.00 / -100.32 / -100.83; B0 `Q` 66,314 / 1,049,378 / 16,778,042 | REPRODUCED (3/3) |
| `g03_params.out` PART E (SPEC v2 §13) | Profile E 6,623 / 8,625 / 10,760; E′zp 7,287 / 9,760 / 12,196; E′ 8,119 / 10,656 / 13,092; B0 66,353 / 1,049,417 / 16,778,054 | REPRODUCED (9/9) |
| G03_soundness §7 | route U `t = 148`, reads 1,049,529; route Z `t = 241`, reads 1,050,087 (N = 2^20, rate 1/4) | REPRODUCED (2/2) |

### 3.2 Formula reconciliation (Part F)

Four computations of `(L_tot, Q_tot, E_tot, R_tot)` agree on 4,000 random parameter tuples (0 mismatches):
- E00 §4.4 closed forms (ω = 1);
- SPEC v2 §12.2 closed forms;
- a message-by-message enumeration of SPEC §5.2/§7.1;
- an enumeration of E00's §4.1 ω-layout.

The B0 degenerate point checks: `Q = q+κ1+κ2+2t1+2t2+6k+9`, `E = q+κ1+K2+6k+5`, `R = k+6`. Rounds:
`k+K+r+6 = ℓ+5+Σ(μ_s+1)`.

### 3.3 Reconciliation with SPEC §12 numbers

- **SPEC v2 §12.5 misquotes E00.** It says "8,611 (E00)" and "B0 1,049,388"; `e00_costs.out` has **8,610** and
  **1,049,378**. This is for the G03 owner to fix.
- **The E00 vs g03 gaps are explained entirely by the pad fixpoint rule.** E00 uses the least κ with `t(κ) ≤ κ`;
  g03 iterates `κ := t`, which is not minimal.
  - At N = 2^20, CS: `K2` 129 vs 140 and `t2` 124 vs 126 give a difference of exactly 15 reads.
  - B0: `κ1` 122 vs 149, `K2` 129 vs 139 and `t2` 123 vs 124 give exactly 39.
  - Neither rule affects any verdict.
- E00 and SPEC differ in **explicit cells** only through `K2` (474 vs 485 at 2^20).

### 3.4 E00's FC-7 claim versus its own layouts (Part P1 and Part V)

None of Part C's level ≥ 1 `K` values is a power of two ("powers of two at levels ≥ 1: False" at all three sizes).

Proof-dependent verifier multiplications, with the ratio B0/CS (rough leading terms, E00 §4.4):

| N | E00 figure (assumes shortcut) | Part C layout as laid out (no shortcut) | E′zp (two-piece) | E′ (exact) |
|---|---|---|---|---|
| 2^16 | 25.1× | 13.4× | 13.7× | 12.6× |
| 2^20 | 356.9× | **18.1×** | 178.8× | 168.2× |
| 2^24 | 5182.4× | **17.8×** | 2549.4× | 2433.2× |

As laid out, Part C's `V_pf` is about `(n0/2)·log K0`, linear in N, which is exactly what E00 criticises in Rust (D8,
D15). E00's qualitative conclusion stands under an FC-7 layout, but its quoted numbers need replacing (M2).

---

## 4. Task item 3 (KEY CHECK): decoding radius and error formulas

### 4.1 Radius

All profiles use **unique decoding with `2δn < d`**, but not the same δ:

| source | δ | 2δn < d | interleaved MCA source available |
|---|---|---|---|
| E00 Part C | `⌊(n−K)/2⌋/n` (integer relUDR) | yes (`2δn ≤ d−1`) | ArkLib route U (A27 + `rs_mcaError_le_of_le_relUDR`) |
| SPEC v2 §13 E/E′zp/E′ | same | yes | same |
| SPEC Profile M (B0) | `6/25` | yes (also `3δn < d`) | single column: z-lean or ArkLib |
| G03_soundness route U (B0) | `(n−K)/(2n)` exactly; may be half-integer positions | yes (`= d−1`) | single column |
| G03_soundness route Z (B0) | `(⌈d/3⌉−1)/n` | yes | single column only; **z-lean has no interleaved MCA** (SPEC O2/T2) |

In every case the decoder, state, MCA and spot checks use the same δ per code. E00's text still calls `3δn < d` G03's
"frozen family" or "default" (§2 δ row, §5.1 note, D9, §12 last bullets). That is v1; v2 proposes relUDR (Q2). Route Z
cannot serve the CS-route's interleaved levels without new z-lean theory, so E00's CS numbers exist on route U only.
Under a hypothetical interleaved route-Z lift (Part S), `t` is 244–246 and reads are 13,016 / 17,077 / 21,033. Ratios
are 5.1 / 61.5 / 797.7, still at least 32 from 2^20. This answers E00 §12's "not computed".

### 4.2 Per-round formulas

| round | E00 CS (script) | E00 B0 (script) | SPEC v2 §8.5 | G03_soundness (B0) |
|---|---|---|---|---|
| front | `ℓ,1,3ℓ,2,2` (/\|F\|) | same | same | same, but ε, λ, η ∈ `F^×` (`1/(\|F\|−1)`) |
| λ′ / γ line | `(n0+n2+2)/\|F\|` | `(1+n1+n2)/\|F\|` | `(1+n0+n2)/\|F\|` | `ε_mca1+ε_mca2+1/q` |
| fold `(s,j)` | `(n_s+2)/\|F\|`, no column factor | – | `(n_s+2)/\|F\|` (A27) | – (not analysed) |
| switch | `1/\|F\| + (1−δ)^t` | – | same | – |
| terminal | **sum** | **max** | max | max, exact `(A/n)^t` available |

The differences are conservative choices: an extra `1/|F|` and the sum in E00 CS. The peer review and G03_proximity
show the max is valid. Per G03_proximity, even tighter per-prefix maxima are possible. None changes a verdict: Part S
"E00 ledger" rows give `λ_q` ≤ 103 and reads within 0.6%. G03_soundness gives **no** support for the fold or switch
rows, since it analysed B0 only.

### 4.3 Inconsistencies found

| # | inconsistency | where | effect |
|---|---|---|---|
| K1 | Part C layouts are not power-of-two at levels ≥ 1, contradicting §4.5/FC-7 | E00 Part C, §0, §6, FC-11, §12 | headline numbers belong to a non-FC-7 profile (§3.4) |
| K2 | interleaving width per fold round: §4.3 writes `C_i^{≡2^{k_i−h+1}}` (input width); SPEC T1b uses the line-word width `m/2^j` | E00 §4.3 | immaterial with factor 1; decisive at 2^24 under a factor (4.4) |
| K3 | ledger conventions differ inside `e00_costs.py` (B0: max, `1+n1+n2`; CS: sum, `n0+n2+2`) while §6 claims "equal conventions" | e00_costs.py | conservative for the ratio claim; should be stated |
| K4 | radius family attributions are stale (3δn<d called G03's default) | E00 §2, §5.1, D9, §12 | text only, plus the route-Z caveat in 4.1 |
| K5 | pad fixpoint rule (least vs iterative) | E00 vs g03_params | all numeric gaps explained (3.3) |
| K6 | SPEC §12.5 quotes 8,611 / 1,049,388 for E00 | SPEC v2 | G03 owner to fix |
| K7 | the `M_0` cap: E00 §4.2 says `≲ 2^24`; §5.1 note and U-E7 say about 2^23; SPEC says N > 2^24 needs wider `m0`. Computed at `m0 = 16`: feasible up to N = 2^26 (`n0 = 2^25`); infeasible at 2^27 (MCA alone 2^-99.60) (Part M) | E00 §4.2/§5.1/U-E7 | the range statements are conservative and mutually inconsistent |
| K8 | every CS profile (E00 and SPEC) assumes factor 1 (A27 plus bridges) and the T1a–T1d inclusions | all | conditional status must be stated (M1, M3) |
| K9 | message order: E00's template sends `u2` with the terminal (§4.1). SPEC v2 and the peer review (§2.5) need `u2` before the first post-γ challenge for the fixed-prefix γ→fold link | E00 §4.1 | cost-neutral; soundness-relevant if E00's template were used (M8) |

### 4.4 Do the claimed 2^-100 totals survive? (Part S; ratios against B0 under the same variant)

| variant | N = 2^16 | N = 2^20 | N = 2^24 |
|---|---|---|---|
| assumed ledger, Part C layout (E00) | yes: 6,611 reads, λ_q 101 | yes: 8,610, λ_q 102 | yes: 10,744, λ_q 103 |
| assumed ledger, E′zp (FC-7 with two-piece) | yes: 7,275, ×9.1 | yes: 9,745, ×107.7 | yes: 12,181, ×1377 |
| assumed ledger, E′ exact (FC-7) | yes: 8,107, ×8.2 | yes: 10,641, ×98.6 | yes: 13,077, ×1283 |
| E00's conservative ledger (sum, +1/\|F\|), E′ | yes (λ_q 102) | yes | yes (λ_q 103) |
| exact pass probabilities `(A/n)^t` | yes | yes | yes |
| **column factor**, SPEC width convention | yes (MCA 2^-108) | yes (MCA 2^-104) | **marginal only:** MCA = `(1−2^-18)`·2^-100; λ_q 120–121; `t` 145 (no-pow2) / 179 (E′); reads 12,422 / 15,403 |
| **column factor**, E00 §4.3 width index | yes | yes | **NO: infeasible**, MCA alone 2^-99.42 |
| column factor, `m0` = 32 or 64, rate ≤ 1/4 | – | – | **NO: infeasible** (MCA ≈ `2S_0/(ρ_0\|F\|)`, independent of `m0`) |
| column factor, rate ≤ 1/2 repair | – | – | yes: `t = 249`, 20,919 reads (`m0 = 16`) |
| z-lean radius `3δn<d` (hypothetical interleaved lift) | yes: 13,016, ×5.1 | yes: 17,077, ×61.5 | yes: 21,033, ×797.7 |

**Conclusion.** The 2^-100 totals survive at all three sizes under the ledger E00 and SPEC assume, and on
FC-7-compatible layouts. At N = 2^24 they survive **only** if the interleaved MCA term has no column factor. That
makes ArkLib A27 (`mcaError_interleaved_eq`) and its bridges SPEC T2 (i)–(iv) load-bearing.

G03_proximity independently reports factor-1 as "load-bearing" and E′ failing at 2^24 under a factor for
`λ_q ≤ 114`. My search, up to `λ_q = 200`, adds the zero-margin rescue at `λ_q ≈ 120` under SPEC's width convention.
The two findings are consistent.

---

## 5. Task item 4: decisions D-1…D-5 (all PROPOSALS; ratification is the coordinator's/user's)

| D | on the merits | evidence required to ratify | reviewer recommendation |
|---|---|---|---|
| **D-1** B0 = base case + reference, not final | **Correct.** B0's `Q_tot`, `E_tot` and `V_pf` are Θ(q) (Part F identity); SCOPE_UPDATE forbids freezing B0 silently; SPEC v2 R0 shows `B[Σ₀] = B0` bit for bit on toy instances (COMP). | None beyond what exists. "Or an equivalent family" must be defined as "any family meeting FC-2/FC-3/FC-7 under the ratified D-3". Target names must separate the reference theorem from the efficient one. | Ratify now, with that wording. |
| **D-2** full-mask level 0 vs small masks | The full mask is the only variant with a complete [PAPER] joint-ZK argument (SPEC T3, peer §4, R3/R4 COMP) and is characteristic-free. **Cost:** about 2× level-0 oracle length and encoding, and level-0 reads `2·m0·t0` (3,936 of 8,610 at 2^20 in Part C; 4,832 of 10,641 in E′) versus a non-private protocol; Zook claims `1+o(1)` (peer F1). E00 says small masks force `T ≳ t`, but that does not bind at `T_max = 512` (`t ≈ 123–151`). The real obstacle is the unresolved char-2 fold-mask and joint-privacy mathematics (U-E2). | User acceptance of the ~2× overhead (it shapes paper claims); an independent review of the recursive joint-HVZK derivation (handoff 7.3; G03_privacy); D-2 decoupled from the mask **layout** (G03 Q5: in `Π_1` vs separate `G1`). | Ratify the full mask for the freeze, with the overhead stated in FC-1/FC-5 text. Track small masks as non-blocking research. |
| **D-3** `T ≤ 512`, `E_tot ≤ 1024`, ratio ≥ 32 from 2^20, `Σκ ≤ 2^-100`, sizes {2^16, 2^20, 2^24} | All are met by the FC-7 layouts under the assumed ledger, but `T = 512` sits **exactly at** the threshold (pow2 rounding). `E_tot ≤ 1024` is implied by `T ≤ 512` here. The ratio criterion is B0-relative and weak (a fixed `r = 1` schedule passes it while failing `T`). 2^-100 at 2^24 hinges on factor 1 (4.4). FC-11 depends on the radius family: under route Z, reads ×1.6 and ratio 61.5 at 2^20. | A user (product) decision. Profiles recomputed on the frozen FC-7 layout and the frozen ledger and radius family. U-E4 bridges proved, or explicitly carried as a named load-bearing assumption with an owner (C03). | Ratify only as user requirements. Name relUDR in FC-11. Consider an absolute read bound in place of or beside the ratio. Record that `T_max` and the pow2 rule interact. |
| **D-4** cubic Berlekamp–Welch as "must" | Acceptable: explicit and polynomial; the contract has no runtime bound. SPEC §8.1 already specifies Gao, `O(n0²)` per column. Concrete counts at `M_0 = 2^23`, `c_0 = 16`: about 2^73 cubic vs 2^50 quadratic. | B01 pseudocode: char-2 arithmetic, inversion count, novel↔monomial conversion, the FAIL branch, and the agreement proof (MC-1). | Must: an explicit polynomial-time decoder with an exact B01 count. Recommended: Gao/BM quadratic. |
| **D-5** sparse index as model data vs setup | Model data (`idx` with `idx.denote = cs`) is the standard choice; it affects only FC-6 and G05. No security impact. | A G05 interface with the denotation lemma and an `nnz` definition; a bridge to the existing F02/F03 statements over `Matrix`. | Model data. |

Decisions E00 should also surface or cross-reference (they change FC numbers):
- radius family (G03 Q2);
- FC-7 layout rule, exact E-pow2 vs zero-padded with a two-piece kernel (G03 Q4, §2.4);
- budget convention (Σ, already stated).

---

## 6. Task item 5: Rust claims versus source

| E00 claim | status | evidence |
|---|---|---|
| Layout: `used` 81,722; `L0` 10,240; `P0` 150; `m0` 10,390; `D0` 2^16; `t0` 141; `L1` 650; `D1` 2^13; `t1` 125; rates 0.15854 / 0.07935 | **VERIFIED** | Part R reimplements `Layout::new` and matches DESIGN.md and the bench log. The f64 `ceil` is unambiguous: the pre-ceil values are 140.006, 139.648 and 123.617. |
| 151,876-byte proof; section sizes | **VERIFIED** | `Layout::sections`, `merkle.rs` (`CAP = 7`, path `32(d−7)`); E00's BD-3 formula also gives 151,876. |
| 111.06 / 111.23 query bits; 1,144 squarings; 39 relations | **VERIFIED** | Part R |
| "13 rounds / public-coin phases" | **VERIFIED as Fiat–Shamir challenge phases** in `verify_inner`. As an ideal IOP it is **12 rounds** (`q0` and `ζ` need no prover message between them). D14 explains this; §12's "Rust as an IOP … 13" should say which (m3). | protocol.rs L653–728 |
| at most 4,940 field cells read (Merkle excluded) | **VERIFIED** (upper bound on distinct cells) | 684 explicit (19 + 1 + 6 + 8 + 650) + 4,256 row cells |
| relation proved by the crate: masked vector opening (`⟨a,w⟩ = b`, products, GF(2^16) membership), not R1CS | **VERIFIED** | DESIGN "What it proves"; `batch` R0–R4; member chains in `commit_with` |
| verifier materializes an `8·m0` kernel; `accumulate_points` over `D0`; `t1` basis vectors | **VERIFIED** | `kernel0`, `accumulate_points`, `evaluate`. The cost "(D0/2)·log2 m0" overestimates: the worst case from code.rs is 271,168 vs E00's 437,220, the same Θ class. §4.5 calls it "linear in n"; it is Θ(n log n), as D15 says (m4). |
| terminal `v2` 650 cells ≈ n/126 | **VERIFIED** | 650 = used/125.7 = n/124.2 |
| D1 "the R1CS-to-form reduction is in the external C++ frontend (zkgolf/GordieHowe)" | **UNSUPPORTED detail** | `rust/README.md` says only that the C++ adapter / GordieHowe frontend in zkgolf drives the backends; no source read states an R1CS reduction (m5) |
| D2–D21, D23 | **VERIFIED** | protocol.rs (two-phase API, transcript header and binding, `batch`, independent challenges, masks, pads `P0 = t+8`, `MAX_LOG = 26`, bounds `n ≤ 2^24`, `BZ3_SEC` 1..200), code.rs (`point(i) = 2^64 ^ i`, LCH14), merkle.rs (unsalted, tags, cap 7), DESIGN (DRBG, no erasure, ZK item 5), PROTOCOL_AUDIT (ZK01/ZK02, linear ZJ01, Keccak 26,824 B) |
| D9 text "G03 default 3δn<d …" | **STALE** | SPEC v2 Q2 default is relUDR |
| D22 bizook3 timings and bytes | **VERIFIED** against DESIGN.md. The bench log holds commit medians 20.3–20.9 ms only; 21.6 ms is DESIGN's range from earlier runs. | – |
| D22 "complete credential (472/178 ms, 315 KB)" | text **VERIFIED**; **attribution to bizook3 UNSUPPORTED** | README credits the integration of "these backends" (Zook and Bizook) without naming one (m5) |

---

## 7. Task item 6: U-E3 and U-E4 as stated in E00

**U-E3** (ζ-batched code-switch RBR soundness, unique decoding): **correct as a flag, incomplete as a statement.**
- It should state the exact per-round inclusions it needs, now written down as SPEC v2 §19.1 T1a–T1e:
  - γ/λ′ two-code aggregate over an **interleaved** `C_0` (N6 generalised);
  - the fold round with the degree-2 compressed sumcheck for arbitrary messages (O5);
  - the switch round with `(Q, ζ)` in one challenge, independent and uniform;
  - the terminal;
  - composition through `nativeState`.
- It should name the message-order requirement: `u2` and `O_{s+1}` fixed before their challenges. E00's own template
  violates the `u2` part (K9).
- It should name extractor compatibility: `E` reads only `Π_1`, `Valid := Sat(E(Π_1))`, and the empty-state law
  (handoff 7.4).
- It should name the exclusion of ArkLib's ToyProblem round game (`chooseRelaxedWitness` is inadmissible).
- "Not established anywhere" (E00 §4.3) is outdated: SPEC v2 gives [PAPER] derivations with R5/R6 [COMP], the peer
  review re-derived them, and G03_proximity reports the switch bound as NEW-PROVABLE and the fold far case in scratch
  Lean. It is still **not proved**. E00 should point to these, not restate them.

**U-E4** (interleaved MCA factor): **contains a false sub-claim, and is incomplete.**
- False: "a factor c_0 would tighten admissibility but not change costs". Under a factor, N = 2^24 is infeasible
  (E00 indexing) or needs `λ_q ≈ 120`, `t` +16–28 and reads +16–18% (SPEC indexing). `m0 ≥ 32` at rate ≤ 1/4 is
  infeasible; the rate ≤ 1/2 repair raises `t` to 249 (§4.4).
- Incomplete:
  - ArkLib `ProximityGap.mcaError_interleaved_eq` (`Errors.lean:1063`, "affine-line MCA is invariant under nonempty
    row-wise interleaving") exists at pin `51a35e41`. It is audited with standard axioms in G01 (REUSE_LEDGER A27) and
    in the G03_soundness audit, so "not checked here" should cite that.
  - The open part is the four bridges of SPEC T2: (i) the `mcaError` event and closeness convention match the RBR
    event; (ii) the novel-basis code equals ArkLib's `ReedSolomon.code` (C01); (iii) ENNReal→ℚ with `SampleableType`
    (I00); (iv) the relUDR formula.
  - z-lean has no interleaved MCA, so route Z is unavailable for the CS levels without new theory.
  - The per-round width index in E00 §4.3 is off by one (K2).
  - Binary per-bit folds avoid z-lean's l-ary `n²` bound.

**Missing U-items that are protocol-defining:**
- joint HVZK through the whole recursive transcript (handoff 7.3). E00 §4.1 says it "must be re-proved" but it is not
  in the U-list;
- extractor access through recursion (7.4).

Both are now SPEC T3/T4; E00 should cross-reference them. Per the brief, I did not try to resolve any of this
mathematics.

---

## 8. Verified versus unverified (E00's own claims)

**Verified by me** (independent computation or direct source reading):
- the Rust layout, bytes, query bits, squarings and relations; reads ≤ 4,940; 13 FS phases (12 IOP rounds);
- the Rust verifier code structure;
- D2–D21 and D23; D1 and D22 except the two attributions;
- the CS and B0 closed forms (E00 = SPEC = enumeration);
- the B0 degenerate point;
- the arithmetic of e00_costs.py Part C/U (exact reproduction; deterministic rerun);
- B0 formulas = G03 Profile M rows (the numbers in both outputs agree);
- Zook extract citations (Def 10.1 at about L3631, Thm 11.3 verifier time at L4015);
- VCVio `MeasuredProgram` (pin `fc54dd3d`, sha `65447006`; "pure Lean code … uncharged", "exhaustive search, costs
  zero") and ArkLib `Resources.lean` (`da9de35a`);
- NovelBasisFFT `transform_eq_encode` and `transform_zeroExtend_eq_encode` exist.

**Not verified, conditional, or wrong:**
- **Conditional:** "CS-route profiles exist with Σκ ≤ 2^-100" (unproved T1 rows; factor 1 at 2^24).
- **Wrong for its layouts:** FC-7 "meets" for Part C, and the `V_pf` ratios 25–5182×.
- **Wrong:** "a factor would not change costs".
- **Inconsistent / conservative:** the `M_0` cap statements (computed: up to 2^25).
- **Unsupported:** D1's R1CS-reduction attribution; D22's credential attribution.
- **Stale:** "G03 fails E00" (v1 only), D9, and the radius references.
- **Fails for zp-pow2:** the FC-1 inequality.
- **Not checked by anyone yet:** B01 constants; decoder costs; the existence of a quasi-linear novel-basis decoder
  (U-E5); the GF(2^128) normalizers (O1).

---

## 9. Required corrections and integration preconditions

**Must fix before integration (M):**
- **M1** Relabel every Part C use (§0.2, §6, FC-11 CS column, §12 "Verified") as an *illustrative paper count under
  the assumed §4.3 ledger*. Move it out of "Verified". State the conditions: T1a–T1d unproved, factor 1 via A27 plus
  bridges, O1 open for the primitive-cost clause.
- **M2** Replace the Part C headline numbers with an FC-7-compatible layout (E′ exact, or E′zp with the two-piece
  kernel of §2.4). Reads 8,107–8,119 / 10,641–10,656 / 13,077–13,092; ratios 8.2 / 98.5–98.6 / 1281–1283; `T = 512`;
  `E_tot` 709–760; `V_pf` ratios 12.6 / 168 / 2433 (E′). Or keep Part C but mark it explicitly as *not FC-7*.
- **M3** Rewrite U-E4: delete "would not change costs"; cite A27 (G01-audited) and SPEC T2 bridges (i)–(iv); record
  the §4.4 sensitivity (2^24 infeasible or zero-margin under a column factor); fix the §4.3 width index (K2).
- **M4** Update every v1 reference (§0.5, §7.1, §1 SPEC row, §2 δ row, §5.1 3δn<d note, D9, §12) to SPEC v2
  `d3c0301d…`. Restate §7.1 as "v1 failed E00; v2's compliance is G03/peer-review territory". Note that route Z has no
  interleaved MCA, so the CS numbers are route-U numbers.
- **M5** Restate U-E3 against SPEC v2 T1a–T1e (precise statements, current status), and add the message-order and
  extractor-compatibility items. Add joint HVZK (7.3) and extractor access (7.4) as cross-referenced open items.
- **M6** U-E7, §4.2, §5.1 note: give the computed admissible range. At `m0 = 16`, `μ0 = 4`, rate ≤ 1/4, factor 1:
  N ≤ 2^26 (`n0 ≤ 2^25`), infeasible at 2^27. With a column factor: N ≤ 2^24 with zero margin under SPEC's indexing,
  infeasible under E00's.
- **M7** FC-2/FC-7: add the quantifier structure (§2.2): shape clause, explicit fixed-field N range, and the
  asymptotic reading only for growing fields. Fix FC-1's constant for pow2 rounding (Part FC1).
- **M8** Align the §4.1 template with SPEC v2's message order (`u2` in the first post-γ string), or state that a
  different state function is needed. Decouple D-2 (full mask) from the mask layout (Q5) and state the ~2× overhead
  in D-2.

**Minor (m):**
- **m1** Report oracle length `L_tot − E_tot` separately.
- **m2** FC-9 decoder: an explicit FAIL branch.
- **m3** "13 public-coin phases" means FS phases (12 IOP rounds).
- **m4** `accumulate_points` is Θ(n log n); give the exact code.rs count.
- **m5** D1 and D22 attributions: mark them unverified.
- **m6** The §1 DOSSIER hash typo; note the SCOPE_UPDATE and tasks.json hash drift; the extra `1/|F|` in the CS line
  term and the sum-vs-max asymmetry with B0 (K3) should be stated as deliberate conservatism.

**Integration preconditions (beyond the corrections):**
1. Coordinator/user decisions D-1…D-5 on the evidence in §5. D-3 thresholds become requirements only by user
   decision, and the radius family (G03 Q2) is fixed first or FC-11 is stated for relUDR.
2. The coordinator updates the tasks.json E00 entry. Its `g03_impact` describes SPEC v1. Thresholds must not appear
   as accepted facts.
3. Not required for E00 integration, but required before FC-11 can be claimed **met**:
   - proofs of T1 (C05/C06 and the producers) and the T2 bridges (C03);
   - V04 numerics on the frozen layout;
   - O1 normalizers.

E00 is a criteria gate; it may integrate while these remain open, provided they are carried as named open items.
