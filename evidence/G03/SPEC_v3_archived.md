# G03 — Bizook construction specification, version 3 (small masks; PROPOSED)

Gate G03. Specification owner's deliverable, 2026-11-19. **Version 3 supersedes v2.**
- **v2** (`SPEC_v2_archived.md`, sha256 `d3c0301d885cd974…`) is kept verbatim as the specification of the
  full-mask **reference** `B^fm[Σ]`.
- **v1** (`SPEC_v1_archived.md`, `ebbca64c…`) is kept as history.
- §21 lists what v3 supersedes.

**Status: needs-resolution** (§20). One authoritative construction is specified here: the small-mask family
`B^sm[Σ]`. Its back-end mathematics comes from `evidence/G03_smallmask/DESIGN.md` (sha `4554fca1…`), integrated as
**[PROP]/[PAPER]**. That design's independent review (`evidence/G03_smallmask_review/`) is in progress, and its
corrections are expected to be local. Every small-mask security item is a separately labeled block (SM1–SM3,
LAY0/LAY≥1, PAD(s), FOLD, SWITCH, GAMMA, TERM, L-TRI order), so a correction replaces one block.

**Decisions applied.**

| item | value used here | source |
|---|---|---|
| D-2 ZK design | **small masks** (target ZK overhead `1+o(1)`) | user (relayed) |
| D-3 thresholds | terminal ≤ 512, `Σκ ≤ 2^-100`, ≥ 32× fewer reads than B0 from `N = 2^20`, `N` up to `2^24` | user (relayed) |
| Q1 = G-2 | `ε, λ, η` (and every challenge) in full `F`, zero allowed | technical-lead default (`DECISIONS.md` `e6bb0c4f…`) |
| G-1 | `γ ∈ F` | lead default |
| Q2 = G-5 | relUDR radius, ArkLib route U; `δ_s = ⌊(n_s−K_s)/2⌋/n_s` frozen as rationals, one δ per code | lead default |
| Q3 | pad-first aligned block (`L = 0`) for `W1` and `W2`. Levels `s ≥ 1` use the aligned **high** block (§3.3, LAY≥1), as `DECISIONS.md` Q3 anticipated for the verifier kernel. | lead default + this SPEC |
| Q4 | E′-style rule restated for pads: 16 columns, rate ≤ 1/4, power-of-two **message region** at `s ≥ 1`, stop at `K_s ≤ 512` | lead default (restated, §2.2) |
| D-4 | explicit unique decoder with FAIL branch, explicit `deg < K0` check, common-agreement check; Lean: Berlekamp–Welch; B01: Gao | lead default |
| D-5 | sparse index `idx` is model data | lead default |
| G-3 | two codes into one aggregate (N6′) | lead default |

**Kept open, user or policy level (§19.2):**
- the D-4 adapter scope (a computable, solver-parametrized Berlekamp–Welch);
- the G-4 fallback if the factor-1 interleaved bridge fails;
- Q4 terminal accounting (which cells count toward "terminal ≤ 512").

No contract, target or security predicate changes.

**Evidence-class legend.**

| tag | meaning |
|---|---|
| **[EST]** | Audited Lean result (G01 ledger, or an integrated closure), cited by exact name, at its own hypotheses. **[EST-local]** marks local `Upstreaming`/`Bizook.Model` lemmas re-audited in `G03_privacy/Audit.out` but not in the G01 ledger (PRIVACY F6). |
| **[REV]** | Independently reviewed on paper: G02 review (B0); `G03_review_v2` (full-mask `B[Σ]`). |
| **[PAPER]** | Derivation written here or in a cited evidence file. Unreviewed unless marked [REV]. |
| **[COMP]** | Deterministic Python regression over toy fields. **Never a proof.** |
| **[PROP]** | Proposed choice or parameter, possibly following a lead default. |

**Evidence files** (`evidence/G03/checks/`, all [COMP]):
- `g03_sm_check.py`: the small-mask family, 8/8 checks.
- `g03_rcs_check.py`: the full-mask reference, 8/8.
- `g03_spec_check.py`: the B0 instance, 15/15.
- `g03_params.py`: exact-rational profiles.

---

## 0. Summary and classification

**Three objects, kept apart in names and tables:**

| object | schedule / design | role | evidence |
|---|---|---|---|
| **B0** | `B^sm[(S=1, μ0=0)] = B^fm[(S=1, μ0=0)]` | **base case / reference baseline**. Its terminal check is the last-stage check of every schedule. Not efficient: reads `Θ(N)`. | [REV][PAPER][COMP]; regressions SM0, R0 bit-for-bit |
| **B^fm[Σ]** (full mask, v2) | full-length blinder `G1` beside `W1`; unpadded intermediate oracles | **reviewed reference** (`G03_review_v2`: no flaw). About 2× ZK overhead. | [REV]+[PAPER]+[COMP]; spec = `SPEC_v2_archived.md` |
| **B^sm[Σ]** (small masks, this spec) | per-level pads; sum-zero masked fold sumchecks; blinded terminal of size `N_S` | **intended final construction** (D-2). Review in progress. | [PROP][PAPER][COMP] |

**B^sm[Σ] in one paragraph.** The **front end** (rounds `1..ℓ+4`) is B0's, unchanged except that `W2` also carries
the fold-mask coins:
- commit `W1`, the `m0`-column interleaved RS word of `(pads ‖ witness ‖ sumcheck masks)`, pad-first;
- `τ`; `µ̃`; `ε`;
- masked cubic zero-check sumcheck (`α_1..α_ℓ`);
- `W2` (aux `ρ1, ρ2, π, σ` plus fold-mask coins); `λ`; `(T,U)`; `η`.

This leaves the hidden claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`. The **back end** then runs stages `s = 0..S−1` on oracles
`O_0 = W1, O_1, …`:
- each stage runs `μ_s` **masked** fold rounds over column bits; the mask is sum-zero, of degree 2, and has its
  coins in `W2`;
- a non-final stage commits the folded vector as `O_{s+1}`: message-first, with `κ_{s+1}` fresh pads per column
  in an aligned high block;
- the verifier samples `(Q_s, ζ_s)`.

After the last stage:
- the prover sends blinders `G_a = Enc(g_a)` (size `N_S`), `G2 = Enc(g2)` and `µ'`;
- the verifier sends `γ`;
- the prover sends `u_a = g_a + γv^{(S)}` and `u2 = g2 + γf2`;
- the verifier spot-checks at `(Q_{S−1}, S2)`.

**Rounds:** `ℓ + 5 + Σ_s μ_s + S`. This is the **same formula as v2**: the γ round moves to the end. It is not
"one more round" as the design note and the task statement say (§19.4).

**Headline numbers** ([COMP], exact rationals, GF(2^128), `p = 64`, relUDR, rate ≤ 1/4, Profile SM, interleaving
factor 1):

| N | S | rounds | reads | terminal `u_a` | `u2` | oracle cells | Σκ | reads vs B0 |
|---|---|---|---|---|---|---|---|---|
| 2^16 | 3 | 34 | 5,638 | 393 | 164 | 602,112 | 2^-100.78 | ×11.8 |
| 2^20 | 4 | 44 | 8,112 | 393 | 164 | 9,588,736 | 2^-100.21 | ×129.4 |
| 2^24 | 5 | 54 | 11,340 | 395 | 180 | 153,391,104 | 2^-100.83 | ×1479.5 |

Against the full-mask reference (Profile E′): reads 8,119 / 10,656 / 13,092 and proof cells (oracles plus
messages) 1,084,111 / 17,337,060 / 277,383,928. The small-mask proof cells (oracle plus explicit) are 602,741 /
9,589,387 / 153,391,795, about 0.55× the reference. This is the ZK overhead `1 + o(1)`, since the full mask's
level-0 blinder `G1` is gone.

The column-factor **fallback** (G-4) still meets `2^-100` at all three sizes, but with a thin margin at `2^24`
(2^-100.07) (§13).

**Not claimed:**
- sublinear verifier *time*: the verifier reads the circuit, `Θ(nnz + N)`, and the design is not holographic;
- compiled security (Merkle, Fiat–Shamir, leaf hiding);
- any benchmark number (§17).

### 0.1 Evidence status by item

| item | class | precisely |
|---|---|---|
| §2.3 layout, `Sat ⇔ res̃ = 0` | [EST] | F02/F03 (+F07 generic lifts) |
| §3 encoder, interleaved unique decoding, domain injectivity | [EST-local] | `NovelBasis*`, `InterleavedDistance.novelBasis_unique_decoding`, `FFT.affine_domain_injective`; O1 is open |
| §3.3 LAY0 pads (pad-first) | [EST-local] lemma + [PAPER] use | `prefix_evaluation_surjective`; `raw_queries_source_independent` (L=0) |
| §3.3 LAY≥1 pads (aligned high block) | [EST-local] lemma + [PAPER] use + [COMP] SM4/SM5 | `NovelPadPrivacy.affine_highPad_uniform`, `NovelPadQueries.affine_raw_queries_source_independent` (L=1, r=log a_s); needs the affine offset and O1 |
| §4 front-end algebra | [REV] (B0) + [COMP] | unchanged from v2 |
| §5 SM1 sum-zero | [PAPER] + **[LEAN-scratch]** (`G03_recursive_soundness/SmallMask.lean`: `sum_mask_eq_zero`, `stage_sum`) + [COMP] SM1 | not a repo module |
| §5 SM2, SM3 | [PAPER] (DESIGN §2) + [COMP] SM1 | |
| §6–§7 schedule, prover, verifier, read list | [PROP] + [COMP] SM0, SM2, SM3 | |
| §8.1 extractor | [PAPER]; decoder facts [EST] (ArkLib `BerlekampWelch.decoder_eq_some`) | AGR per `SOUNDNESS.md` §2 |
| §8.2–8.3 claim chain, state | [PAPER]; generic chain law [LEAN-scratch] (`ChainLaw.lean`) | |
| §8.4 front-end rows | [REV]/[PAPER] | |
| §8.4 FOLD / SWITCH / GAMMA / TERM rows | [PAPER] (DESIGN §4; full-mask analogues [REV] in `G03_review_v2` §2) + [COMP] SM6 (FOLD), R6 (SWITCH analogue), S1/S2 (B0 analogues) | MCA input: T2 bridges open (O2) |
| §9 joint HVZK | [PAPER] (DESIGN §3, adapted to LAY≥1) + [COMP] SM4, SM5 | L-TRI recipe per PRIVACY F2 |
| §11 completeness | [PAPER] + [COMP] SM2 | |
| §12 costs, verifier kernel layout | [PAPER] (for B01) + [COMP] SM3, SM7 | |
| §13 profiles | [COMP] exact rationals | V04 owns the proofs |

---

## 1. Sources (sha256 at reading)

| object | path | sha256 prefix |
|---|---|---|
| contract / targets | `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Bizook/Capstone/GenericTargets.lean`, `Targets.lean` | unchanged |
| small-mask design | `evidence/G03_smallmask/DESIGN.md` | `4554fca1` |
| small-mask review | `evidence/G03_smallmask_review/` | in progress; no report yet (§19.5) |
| lead defaults | `evidence/G03_decisions/DECISIONS.md` | `e6bb0c4f` |
| E00 v2 | `evidence/E00/E00.md` | `cdfb6cba` |
| E00 review | `evidence/E00_review/REVIEW.md` | `9465ea6e` |
| privacy (full mask) | `evidence/G03_privacy/PRIVACY.md` | `3d668d38` |
| recursive soundness | `evidence/G03_recursive_soundness/SOUNDNESS.md` (+ `SmallMask.lean`, `ChainLaw.lean`) | `db5d4a77` |
| proximity | `evidence/G03_proximity/PROXIMITY.md` | `63bb1519` |
| v2 peer review | `evidence/G03_review_v2/REVIEW.md` | `84a39a22` |
| baseline / review | `evidence/G02/PLAN.md`, `evidence/G02_review/REVIEW.md` | – |
| pins | ArkLib `51a35e41`, z-lean `d6202f1f`, Lean 4.35.0 | – |

---

## 2. Parameters, admissibility, layout

### 2.1 Parameters (`Params`)
**Field.**
- `F` with `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`, `|F| = 2^e`.
- `β : ℕ → F` with `β_0..β_{e−1}` 𝔽₂-independent; normalizers `W_j(β_j) ≠ 0` (O1).

**Circuit.** `cs : Generic.ConstraintSystem F p q`, given by the sparse index `idx` with `idx.denote = cs` (D-5).
- `ℓ := clog2(p+q)` and `N1 := q + 3ℓ + 1`.

**Level 0** (`W1 = O_0`):
- `μ0`, `m0 = 2^{μ0}`, `κ0` (pads per column), `L0 := ⌈N1/m0⌉`, `K0 := κ0 + L0`;
- `d0`, `n0 = 2^{d0}`, `δ0`, `t0`.

**Levels `s = 1..S−1`:**
- `μ_s`, `m_s = 2^{μ_s}`;
- message region `a_s` (a power of two); `κ_s` pads in the aligned high block; `K_s := a_s + κ_s`;
- `d_s`, `n_s = 2^{d_s}`, `δ_s`, `t_s`.

**Aux word** (`W2`): `κ2`, `K2 := κ2 + 4 + Σ_s 2μ_s`; `d2`, `n2`, `δ2`, `t2`.

**Terminal size:** `N_S := K_{S−1}`.

**Budgets** (data): `budget.knowledge`; `budget.privacy := 0`.

### 2.2 Admissibility `Adm` (shape only; never a security conclusion)
- **A-shape** `p + q ≥ 2`.
- **A-domain** `1 ≤ d ≤ e−1` and `K ≤ n` for every code (level codes, `W2`). The terminal blinder `G_a` uses level
  `S−1`'s code.
- **A-radius** (Q2): `0 < δ` and `2δn ≤ n − K` for every code.
- **A-query** `1 ≤ t_s ≤ κ_s` for **every** level `s` (including `s ≥ 1`; new in v3), and `1 ≤ t2 ≤ κ2`.
- **A-layout (s ≥ 1)** `a_s` is a power of two, `κ_s ≤ a_s`, and `m_s·a_s ≥ K_{s−1}` (zero-padded reshape).
- **A-budget** is not in `Adm`: `Σ_r κ_r ≤ budget < 1` is proved per profile (V03/V04).

**Q4 rule** (the E′ rule restated for pads; [PROP]):
- `μ0 = 4`; for `s ≥ 1`, `a_s := 2^{⌈log2⌈K_{s−1}/16⌉⌉}`, enlarged to `2^{⌈log2 κ_s⌉}` when `κ_s > a_s`;
- `μ_s := ⌈log2⌈K_{s−1}/a_s⌉⌉ ≤ 4`;
- rate ≤ 1/4 per code;
- `κ_s := t_s` (fixed point);
- stop at the first `s` with `K_s ≤ 512`.

**Nonvacuous:** Profile SM (§13) satisfies `Adm` and the budget at `N ∈ {2^16, 2^20, 2^24}`.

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
- `msg1 = (w, m_{1,1..3}, …, m_{ℓ,1..3}, tail)`, of length `N1`, split into `m0` chunks of `L0`, zero-filled.
- `f2 msg = (ρ1, ρ2, π, σ, M_0, M_1, …, M_{S−1})`, where `M_s` is the `2μ_s` fold-mask coins of stage `s` (§5), in
  stage order.

### 3.3 Per-level coefficient layouts

| level | column coefficient vector | pad lemma (PAD) | kernel on pads |
|---|---|---|---|
| **LAY0** (`W1`), `W2` | **pad-first**: `(κ` pads at basis indices `0..κ−1` ‖ message`)` | `prefix_evaluation_surjective`; raw tuples `raw_queries_source_independent` (L=0); no domain premise | 0 |
| **LAY≥1** (`O_s`, `s ≥ 1`) | **message-first, aligned high pads**: `(chunk_c(v^{(s)})` at indices `0..a_s−1` ‖ `κ_s` pads at `a_s..a_s+κ_s−1)` | `affine_highPad_uniform` / `affine_raw_queries_source_independent` with `L = 1`, `r = log2 a_s`, `p = κ_s ≤ a_s`. It needs the **affine offset** `β_{d_s}` (`basis(a_s)` nonzero on `L_s`, `Pad.basis_eval_affine_ne_zero`) and O1. | 0 |

- `chunk_c(v) := v[c·a_s .. (c+1)·a_s)`, zero beyond `len(v) = K_{s−1}` (zero-padded reshape).
- **Why LAY≥1 is message-first.** The verifier's factored kernel (§12.4) needs every carried kernel term to be an
  unshifted prefix basis vector. A pad-first layout at `s ≥ 1` would shift the chunk by `κ_s`, which breaks
  `basis_block_factor`.
- **PAD(s)** (DESIGN §1) holds at every level with these lemmas: for every column and every set of ≤ `κ_s` distinct
  domain points, pads ↦ codeword values is surjective. [EST-local]

---

## 4. Front-end algebra (B0, unchanged; R03/R05/R07)

Characteristic 2. Sumcheck round `j` binds row coordinate `X_{j−1}`.

- `P_τ := eq(τ,·)(ÃzB̃z + C̃z)` (ArkLib `firstVirtual`).
  - `deg_{X_i} ≤ 3`.
  - `Σ_b P_τ(b) = res̃(τ)`.
- Row combinations `r_M^{pub/w}(α)` are public.
  - `a = Ãz(α) = ⟨r_A^pub,x⟩ + ⟨r_A^w,w⟩`; `b` and `c` likewise.
  - `E := eq(τ,α)`.
- Front mask (`3ℓ+1` coins): `M(X) = tail + Σ_j s_j(X_{j−1})∏_{i≥j}X_i`, `s_j(Y) = Σ_{e=1}^3 m_{j,e}Y^e`.
  - `Σ M = s_1(1)`.
  - Compressed rounds are `observe(masks)`, which is challenge-free (A1).
- Masked sumcheck.
  - `Q = εP_τ + M`.
  - The prover sends `(c_{j,0}, c_{j,2}, c_{j,3})`.
  - The verifier sets `c_{j,1} := run_{j−1}+c_{j,2}+c_{j,3}` and `run_0 := µ̃`, and ends with `R := run_ℓ`.
- Gadget: `T = ρ1+λa`, `U = ρ2+λb`, `π = ρ1ρ2`, `σ = ρ1b+ρ2a`.
- Claims L1, L2, L3 are batched by `(1, η, η²)` into `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`:
  - `σ1` on the `msg1` cells: `w_i ↦ λr_A^w + ηλr_B^w + η²λ²εE r_C^w`; `m_{j,e} ↦ η²λ²α_j^e∏_{i>j}α_i`; `tail ↦ η²λ²`;
    0 on pads and zero fill.
  - `σ2` on the aux cells: `(1, η, η²εE, η²εEλ)`; **0 on the fold-mask cells and pads** at this point.
  - `µ := T + λa_pub + η(U+λb_pub) + η²(λ²R + εETU + λ²εEc_pub)`.
- Identities I4/I5 hold for arbitrary decoded data (v2 §4).

---

## 5. Back-end algebra: masked fold sumcheck (block SM; [PAPER] per DESIGN §2)

**Fold conventions.** Columns are folded top bit first. The variable `X_j` of stage `s` is the column bit bound in
fold round `j` (`X_1` is the top bit). `fold_θ(cols)[i] = cols[i] + θ(cols[i] + cols[i+m/2])`.

**Stage-`s` mask** (`μ_s ≥ 1`), with `2μ_s` coins `M_s = (m_1, m_{2,1}, m_{2,2}, …, m_{μ,1}, m_{μ,2}, tail)`:
- `s_1(Y) := m_1(Y² + Y)` and `s_j(Y) := m_{j,1}Y + m_{j,2}Y²` for `j ≥ 2`;
- `M_s(X) := tail + Σ_{j=1}^{μ} s_j(X_j)·∏_{l>j} X_l`.

**Stage polynomial.** `G_s(X) := ⟨F_X, k_X⟩ + M_s(X) + c_s·X_1⋯X_μ`, where:
- `F_X`, `k_X` are the multilinear extensions over the column index of the stage oracle's coefficient columns and
  the kernel columns;
- `c_s := ⟨f2, σ2^{(s)}⟩` is the **hidden constant**;
- `deg ≤ 2` in each variable.

**Messages.** Round `j` sends `(c0, c2)` of `h_j(Y) = Σ_{b∈{0,1}^{μ−j}} G_s(θ_{<j}, Y, b)`. The verifier sets
`c1 := run + c2` (char 2: `h(0)+h(1) = c1+c2`) and `run := h(θ_j)`.

**SM1 (sum zero).** In characteristic 2, `Σ_{b∈{0,1}^μ} M_s(b) = 0` for **every** coin value. Hence
`Σ_b G_s(b) = Σ_b⟨F_b,k_b⟩ + c_s`, which is the incoming stage claim. No `µ̃`/`ε` per stage is needed, and the
identity holds for malicious (decoded) coins.
- [PAPER] DESIGN §2.
- [LEAN-scratch] `G03RS.SmallMask.sum_mask_eq_zero`, `stage_sum`.
- The constraint `s_1(1) = 0` is load-bearing (`sum_mask_general_ne`).
- [COMP] SM1.

**SM2 (partial sums).**
`Σ_{b∈{0,1}^{μ−j}} M_s(θ_{<j}, Y, b) = s_j(Y) + Y·R_{j−1} + [j<μ]s_{j+1}(1) + [j=μ]tail`, where
`R_{j−1} = Σ_{i<j} s_i(θ_i)∏_{i<l<j}θ_l`. [PAPER] + [COMP] SM1.

**SM3 (observation bijection).**
- The mask's transmitted coefficients are:
  - `c0` of round `j`: `s_{j+1}(1)` (for `j < μ`) or `tail` (for `j = μ`);
  - `c2` of round `j`: `m_1` (for `j = 1`) or `m_{j,2}` (for `j ≥ 2`).
- This is a linear bijection `F^{2μ} → F^{2μ}`, **independent of the challenges**.
- The hidden constant and `R_{j−1}` touch only the unsent `c1`.
- [PAPER] + [COMP] SM1 (rank `2μ`, identical for `θ = 0, 1`, random; `μ = 1..4`).

**After the stage's folds.** The outgoing claim is `⟨v, k'⟩ + M_s(θ) + c_s∏_jθ_j = run`, with `v = fold(F)` and
`k' = fold(k)`. The verifier absorbs the hidden part:
`σ2^{(s+1)} := (∏_jθ_{s,j})·σ2^{(s)} + coeff(M_s(θ))` on the `M_s` cells. The coefficients are:
- `m_1 ↦ (θ_1²+θ_1)∏_{l>1}θ_l`;
- `m_{j,1} ↦ θ_j∏_{l>j}θ_l`;
- `m_{j,2} ↦ θ_j²∏_{l>j}θ_l`;
- `tail ↦ 1`.

The claim becomes `⟨v,k'⟩ + ⟨f2, σ2^{(s+1)}⟩ = run`. Stages with `μ_s = 0` have no mask and leave `σ2` unchanged.

**Switch** (`s < S−1`):
- `O_{s+1} = Enc^{m_{s+1}}_{s+1}` of the LAY≥1 columns `(chunk_c(v) ‖ fresh pads p_{s+1,c})`.
- Challenge `(Q_s ∈ (Fin n_s)^{t_s}, ζ_s ∈ F^{t_s})`.
- `z_q := Σ_c eqw(θ_s)_c·O_s[Q_q][c]`, where the row is read and folded.
- New kernel `reshape(k' + Σ_qζ_qBas_s(Q_q))`, with zero on the new pads.
- `run += Σ_qζ_qz_q`.

**Blinded terminal** (after the last stage's folds):
- the prover sends `G_a := Enc_{S−1}(g_a)` (`g_a ∈ F^{N_S}`), `G2 := Enc_2(g2)` and `µ' := ⟨g_a,k'⟩ + ⟨g2,σ2⟩`;
- challenge `γ`;
- the prover sends `u_a := g_a + γv^{(S)}` and `u2 := g2 + γf2`;
- challenge `(Q_{S−1}, S2)`.

---

## 6. Coins, challenges, rounds, proof strings ([PROP])

**Prover coins** (uniform, independent):
- front masks `F^{3ℓ+1}`;
- `(ρ1, ρ2) ∈ F²`;
- pads `p_s ∈ F^{m_s×κ_s}` for every `s = 0..S−1`;
- fold-mask coins `M_s ∈ F^{2μ_s}`;
- `p2 ∈ F^{κ2}`, `g_a ∈ F^{N_S}`, `g2 ∈ F^{K2}`.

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

- Outside `1..rounds`: `Rand := PUnit`, `len := 0`. Queries are drawn with replacement.
- Load-bearing order (DESIGN §4):
  - `W2` (mask coins) before every `θ`;
  - `O_{s+1}` before `(Q_s,ζ_s)`;
  - `G_a, G2, µ'` after all `θ` and before `γ`;
  - `u_a, u2` before the queries.

---

## 7. Algorithms (B01 pseudocode level)

### 7.1 Honest prover `P^sm`
```
R1..Rℓ+4  as B0 (v2 §6), with W1 := Enc^{m0}_0(LAY0 columns of (p_0 ‖ chunks of msg1)) and
          W2 := Enc_2(p2 ‖ ρ1, ρ2, ρ1ρ2, ρ1 b + ρ2 a ‖ M_0 ‖ … ‖ M_{S−1})
post-η    σ1 (m0 × K0 matrix), σ2, µ;  F := f1 columns;  k := σ1;  c := ⟨f2, σ2⟩
for s = 0..S−1:
   for j = 1..μ_s:   h_j(Y) := Σ_{i<m/2} ⟨F_i+Y(F_i+F_{i+m/2}), k_i+Y(k_i+k_{i+m/2})⟩ + SM2-mask terms + c·∏θ_{<j}·Y
                     send (c0, c2);  receive θ;  F := fold_θ(F);  k := fold_θ(k)
   σ2 := (∏θ)σ2 + coeff(M_s(θ));  c := ⟨f2, σ2⟩;  v := F_0;  k' := k_0
   if s < S−1:  cols := LAY≥1(chunks of v ‖ p_{s+1});  send O_{s+1} := Enc^{m_{s+1}}(cols)
                receive (Q_s, ζ_s);  F := cols;  k := reshape(k' + Σ_q ζ_q Bas_s(Q_q))   // zero on new pads
send G_a := Enc_{S−1}(g_a), G2 := Enc_2(g2), µ' := ⟨g_a,k'⟩ + ⟨g2,σ2⟩;  receive γ
send u_a := g_a + γ v,  u2 := g2 + γ f2
```

### 7.2 Verifier `V^sm`: non-adaptive read list and decision
**Read list** (a function of `ρ` only):
1. `µ̃`, the `3ℓ` front round cells and `(T, U)`.
2. Every fold `(c0, c2)`.
3. For each `s` and `q ∈ Q_s`, row `q` of `O_s` (`m_s` cells; `Π_1` for `s = 0`).
4. `µ'`; all of `u_a` and `u2`.
5. `G_a[q]` for `q ∈ Q_{S−1}`.
6. `W2[x]` and `G2[x]` for `x ∈ S2`.

Nothing else is read.

```
R := run_ℓ (front);  σ1, σ2, µ from (x, cs, ρ, T, U, R);  run := µ;  k := σ1
for s = 0..S−1:
   for j: c1 := run + c2;  run := c0 + c1 θ + c2 θ²;  k := fold_θ(k)
   σ2 := (∏θ)σ2 + coeff(M_s(θ));  k' := k_0;  z_q := Σ_c eqw(θ_s)_c · O_s[Q_q][c]
   if s < S−1:  run += Σ_q ζ_q z_q;  k := reshape(k' + Σ_q ζ_q Bas_s(Q_q))
accept iff  ⟨u_a, k'⟩ + ⟨u2, σ2⟩ = µ' + γ·run
       and  ∀ q ∈ Q_{S−1}:  ⟨u_a, Bas_{S−1}(q)⟩ = G_a[q] + γ·z_q
       and  ∀ x ∈ S2:       ⟨u2, Bas_2(x)⟩ = G2[x] + γ·W2[x]
```

**Query complexity** (distinct cells per string):
- `W1`: `m0|set Q0|`. `µ̃`: 1. Front rounds: 3. `W2`: `|set S2|`. `(T,U)`: 2. Fold strings: 2.
- `O_s` (`s ≥ 1`): `m_s|set Q_s|`.
- Blinder string: `|set Q_{S−1}| + |set S2| + 1`.
- Terminal: `N_S + K2`.

### 7.3 Extractor `E_B` (unchanged from v2 §8.1; D-4 applied)
```
E_B(x, Π, ()):   reads ONLY Π_1 (W1); no challenges, no coins, no relation
  for each column c: y_c := (Π_1[x·m0+c])_x;
     f_c := UniqueRSDecode(L_0, y_c, K0, e) with e = ⌊δ0 n0⌋     // FAIL branch; explicit check deg f_c < K0
  if FAIL, or |{x : ∀c f_c(L_0(x)) = y_c[x]}| < n0(1−δ0): return 0
  v_c := NovelCoefficients(f_c);  msg1 := concat_c v_c[κ0..K0);  return msg1[0..q)
```

- **Agreement (AGR):** `dec(Π_1) = some V ⇒ E_B = wpart(V)`. It follows from decoder completeness at any
  `e ∈ [⌊δ0n0⌋, (n0−K0)/2]` (`SOUNDNESS.md` §2). Decoder facts are [EST]: ArkLib
  `BerlekampWelch.decoder_eq_some`.
- **Lean instance:** Berlekamp–Welch. **B01:** Gao, `O(n0²)` per column. **Cost:**
  `O(m0·n0²) + O(m0K0 log K0)`, deterministic, no search.
- **Open policy item:** the D-4 adapter (§19.2).

### 7.4 Simulator `S^sm` (explicit; witness-free; no rejection; DESIGN §3)
```
S^sm(x; ρ, Y):  Y = (T_sc ∈ F^{3ℓ+1}, (T,U) ∈ F², for each s one row in F^{m_s} per distinct q ∈ Q_s,
                     all fold (c0,c2), W2 cells at set S2, u_a ∈ F^{N_S}, u2 ∈ F^{K2})       // uniform
  run the verifier's own computation on these cells → run, k', σ2, z_q
  G_a[q] := ⟨u_a, Bas_{S−1}(q)⟩ + γ z_q   (q ∈ Q_{S−1});   G2[x] := ⟨u2, Bas_2(x)⟩ + γ W2[x]   (x ∈ S2)
  µ' := ⟨u_a, k'⟩ + ⟨u2, σ2⟩ + γ·run
  return (x, ρ, answers of V's read program on this virtual proof)
```

**Cost:** the verifier's work plus `O(Σ_s m_st_s + t_{S−1}N_S + t2K2)` samples and arithmetic.

---

## 8. Soundness (route R2; named extractor; unique decoding)

### 8.1 Extractor: §7.3. `Valid :⇔ cs.Sat x (E_B x Π ())`.

### 8.2 Claim at every arrow ([PAPER])
`D1 := dec^{m0}_0(W1)` and `D2 := dec_2(W2)`. `D2` carries the decoded aux and the decoded mask coins `M'_s`.

**Front end, v2 claims** (unchanged):
- `C_1`: `D1 ≠ none ∧ res̃_{x,w'}(τ) = 0`;
- `C_2`: `D1 ≠ none ∧ Σ_b Q'(b) = µ̃`;
- `C_{2+j}`: the partial sums;
- `C_λ`: `Φ'(λ) = 0`;
- `C_η`: `D1, D2 ≠ none ∧ ⟨D1,σ1⟩+⟨D2,σ2⟩ = µ`.

**Back end** (block FOLD/SWITCH claims). For `0 ≤ j ≤ μ_s`, with `O_s^{(j)}` the `j`-fold and
`c'_s := ⟨D2, σ2^{(s)}⟩`:

    D_{s,j} :≡ D2 ≠ none ∧ ∃v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)})
               ∧ Σ_{b∈{0,1}^{μ_s−j}} [⟨v_b, k^{(s,j)}_b⟩ + M'_s(θ_{≤j}, b) + c'_s·θ_1⋯θ_j·b_1⋯b_{μ_s−j}] = run_{s,j}

- `D_{0,0} ≡ C_η` (SM1, `Σ_b∏b = 1`).
- After a switch, the chain continues at `D_{s+1,0}`.
- After the last stage:

      C_γ :≡ ∃ v_a v2, Close_{δ_{S−1}}(Enc_{S−1} v_a, G_a + γF_{S−1}) ∧ Close_{δ2}(Enc_2 v2, G2 + γW2)
             ∧ ⟨v_a,k'⟩ + ⟨v2,σ2⟩ = µ' + γ·run,

  where `F_{S−1}` is the fully folded word of `O_{S−1}`. Then `decision`.

**Bad events.** `bad_0 := C_1` and `bad_j := ¬C_j ∧ C_{j+1}` along the chain. Use `nativeState`.

**Terminal law.** Accept implies some `bad_j`, by induction along the chain (`ChainLaw.lean` `terminalLaw_of_chain`,
[LEAN-scratch]).

### 8.3 Per-round bounds (fixed prefix; `¬Valid` used only in round 1; lifted by I01)

| round | bound | block | derivation (paper) | status |
|---|---|---|---|---|
| τ | `ℓ/|F|` | – | Schwartz–Zippel on `res̃ ≠ 0` | [REV] B0 |
| ε | `1/|F|` | – | degree 1 | [REV] |
| α_j | `3/|F|` | – | compressed cubic, `ĥ ≠ h*` | [REV] |
| λ, η | `2/|F|` each | – | I5, I4 | [REV] |
| fold `(s,j)` | `(n_s + 2)/|F|` | **FOLD** | Far case: MCA of the line `(lo, lo+hi)` in `C_s^{⋈m_s/2^j}` (factor 1, HYP-CA). Close case: the true round polynomial of the decoded `G'_s` has degree ≤ 2 and is fixed before `θ` (`O_s`, `W2` fixed). `h*(0)+h*(1)` is the true partial sum by **SM1 applied to `M'_s`**, while `ĥ(0)+ĥ(1) = run`, so there are ≤ 2 roots. | [PAPER]; full-mask analogue [REV]; [COMP] SM6 |
| switch `s` | `(1−δ_s)^{t_s} + 1/|F|` | **SWITCH** | As v2 / `G03_review_v2` §2.2. The hidden term `⟨D2,σ2^{(s+1)}⟩` is prefix-fixed and appears on both sides. The new pads are unconstrained; the kernel is zero there. | [PAPER]; analogue [REV]; [COMP] R6 |
| γ | `(n_{S−1} + n2 + 1)/|F|` | **GAMMA** | N6′ on the pairs `(G_a, F_{S−1})` and `(G2, W2)`. `F_{S−1}` is a fixed function of `O_{S−1}` and the `θ`s. | [PAPER]; analogue [COMP] S1 |
| terminal | `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})` | **TERM** | as the B0 terminal | [PAPER]; analogue [COMP] S2 |

**Proposed ledger** (contract-facing `κ_r`, exact rationals, ≥ 0):
- `(ℓ, 1, 3^{×ℓ}, 2, 2)/|F|`, giving a front-end total of `(4ℓ+5)/|F|`;
- `μ_s × (n_s+2)/|F|` per stage;
- `(1−δ_s)^{t_s} + 1/|F|` per switch;
- `(n_{S−1}+n2+1)/|F|`;
- the terminal maximum.

v2 §0's "`4ℓ+6`" was a wording error (`SOUNDNESS.md` §10.6).

**Fallback ledger (G-4, user-level):** fold MCA terms × `m_s/2^j`. GAMMA uses single-column words, so its factor is
1 either way.

### 8.4 Named target
G06's `KnowledgeSoundWith π R κ Unit E_B nativeState`. S06 proves it via `knowledgeSound_of_claimChain`
([LEAN-scratch]) and I01.

### 8.5 Retained-oracle invariants
- `W1` (round 1) and `W2` (round ℓ+3, including all fold-mask coins) are fixed before every fold challenge.
- `O_{s+1}` is fixed before `(Q_s, ζ_s)`.
- `G_a`, `G2`, `µ'` are fixed before `γ`.
- All claims use the same decodings `D1` and `D2`. The far cases are charged to MCA events, never assumed away.
- The verifier reads each oracle only at its own level's query set.

---

## 9. HVZK (block PRIV; [PAPER] per DESIGN §3, layout per §3.3)

**Core vector:**

    Y := (T_sc, (T,U), for s = 0..S−1: [rows of O_s at set Q_s, (c0,c2)_{s,1..μ_s}], W2 cells at set S2, u_a, u2)

**Triangular order of the coins:** `front masks, (ρ1,ρ2), p_0, M_0, p_1, M_1, …, p_{S−1}, M_{S−1}, p2, g_a, g2`.

| block of `Y` | coins | map (onto its range, for every challenge value) | shift depends on |
|---|---|---|---|
| `T_sc` | front masks | `observe`, a bijection (A1, [EST-local] `Mask.Proofs.observation_bijective`) | `w, ρ` |
| `(T,U)` | `(ρ1,ρ2)` | translation | `w, ρ` |
| `O_s` rows at `set Q_s` | `p_s` | surjective per column by PAD(s) (LAY0 or LAY≥1) | `v^{(s)}`: `w`, front masks, `p_{<s}` |
| `(c0,c2)_{s,·}` | `M_s` | bijection by SM3 | non-pad cells of `F^{(s)}` (the kernel is zero on `p_s`); `c_s` affects only the unsent `c1` |
| `W2` at `set S2` | `p2` | surjective (LAY0) | `(ρ1,ρ2)`, all `M_s` |
| `u_a` | `g_a` | translation | `v^{(S)}` |
| `u2` | `g2` | translation | `f2` |

Then `Y` is uniform on its range for every `w`. Use **L-TRI** in the form PRIVACY F2 requires: `prob_product`
(public in `Bizook/Capstone/Work/M00.lean`; private in `Bizook/Model/PadPrivacy.lean`) plus
`prob_masked_surjective` (or an ordered chain of `prob_adaptive_joint_mask`). A plain iteration of
`prob_joint_mask` does not fit, because its `source` is fixed.

**PAD(s) instantiation** ([EST-local] statements, checked for this layout). Level `s ≥ 1` uses
`Bizook.Model.NovelPadPrivacy.affine_highPad_uniform beta N d k r L p q` (distinct rows) or
`Bizook.Model.NovelPadQueries.affine_raw_queries_source_independent` (raw rows, repeats allowed) with:
- `N := d := d_s` (the affine offset `β_{d_s}`);
- `r := log2 a_s`, `L := 1` (pads at basis indices `a_s + j`);
- `p := κ_s ≤ 2^r = a_s` (A-layout), `q := |set Q_s| ≤ κ_s` (budget);
- `k` with `K_s ≤ 2^k`, `k ≤ d_s + 1`;
- normalizers O1.

These apply per column; columns have independent pads (product). Level 0 and `W2` use the pad-first lemmas
(`LinearCodes.NovelBasis.prefix_evaluation_surjective`, `NovelPadQueries.raw_queries_source_independent` at
`L = 0`).

Every other read cell is `Ψ(x, ρ, Y)`:
- `run`, `σ2`, `k'` and the `z_q` are verifier computations on read cells;
- `G_a[q] = Enc(u_a)[q] + γz_q`, and `G2[x] = Enc_2(u2)[x] + γW2[x]`;
- `µ' = ⟨u_a,k'⟩ + ⟨u2,σ2⟩ + γ·run` uses the final-claim identity, which holds for satisfying `w`
  (**L-COMP**, PRIVACY F4).

The simulator (§7.4) samples `Y` and runs the read program on `Ψ`. Averaging over `ρ` gives `ζ = 0`.

**Per-level budgets (frozen hypotheses of the M08 claim; intermediate oracles are NOT freely readable):**
- `|set Q_s| ≤ κ_s` for every `s`. At `s = S−1`, the `G_a` cells are read at the same positions.
- `|set S2| ≤ κ2`, with `W2` and `G2` read at the same positions.

Control SM5: one extra row at level 0 or level 1, `κ1` below the reads, no fold masks, or no terminal blinder each
change the law.

**Read criterion** (replaces v2's "never reveal" list; PRIVACY F1): an additional read is safe iff, for every `ρ`, it
is a function of `(x, ρ, Y)`. Otherwise it must consume a fresh coin dimension. Known violations at generic
challenges:
- any `O_s` row outside `Q_s`;
- any `W2`, `G2` or `G_a` cell outside the query sets;
- `M(α)`, `M_s(θ)`, `c_s`, aux entries, `⟨f2,σ2⟩`;
- folded pad values;
- any out-of-domain value.

**O1 is privacy-load-bearing** at every level's code (PRIVACY F5).

**[COMP]** SM4: exact complete-view laws `real(w1) = real(w2) = sim` for three schedules × three patterns. This is
regression only.

---

## 10. (reserved; numbering kept aligned with v2 where possible)

---

## 11. Completeness ([PAPER] + [COMP] SM2)

For `Sat(x,w)`:
- The front end is as in B0, which gives `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`.
- Each honest stage message is the true `h_j` of `G_s`. By SM1, `h_j(0)+h_j(1) = run`, so `run` tracks
  `Σ⟨F,k⟩ + c_s` exactly, and after the folds `⟨v,k'⟩ + ⟨f2,σ2^{(s+1)}⟩ = run`.
- At a switch, honest `O_{s+1}` encodes `v`'s chunks plus pads, and `z_q = Enc_s(v)[Q_q]`, so the batched claim
  holds for every `ζ`. The kernel is zero on pads.
- At the terminal, `⟨u_a,k'⟩ + ⟨u2,σ2⟩ = ⟨g_a,k'⟩ + ⟨g2,σ2⟩ + γ(⟨v,k'⟩ + ⟨f2,σ2⟩) = µ' + γ·run`.
- The spot checks hold by linearity at every position.

`prob = 1`. [COMP] SM2: 32/32 (4 schedules, including `S = 1` × query patterns {random ×2, zero, repeated} × 2
witnesses).

---

## 12. Efficiency (paper formulas for B01; query and error bounds remain main-track)

### 12.1 Cost model
- `M`/`A` field operations.
- Sparse `idx` with `nnz` entries (D-5).
- `Enc(n,K) ≤ (n/2)⌈log₂K⌉·M + n⌈log₂K⌉·A` (LCH14; `FFT.transform_eq_encode`).
- `PtEval(K) ≈ K·M + O(log²K)`.

### 12.2 Formulas (exact; [COMP] SM3)
- **Oracle cells:** `m0n0 + n2 + Σ_{s=1}^{S−1} m_sn_s + n_{S−1} + n2` (`W1`, `W2`, `O_s`, `G_a`, `G2`).
- **Message cells:** `3ℓ + 3 + 2Σ_sμ_s + 1 + N_S + K2`. These are also the explicit cells.
- **Distinct reads:** `Q ≤ 3ℓ + 3 + 2Σ_sμ_s + Σ_{s=0}^{S−1} m_st_s + 1 + N_S + K2 + t_{S−1} + 2t2`.
- **Rounds:** `ℓ + 5 + Σ_sμ_s + S`.
- **Prover coins:** `3ℓ + 3 + Σ_s(m_sκ_s + 2μ_s) + κ2 + N_S + K2`.
- **Verifier randomness:** `2ℓ + 3 + Σμ + 1 + Σ_{s<S−1} t_s` field elements, plus `Σ_s t_s + t2` indices.

### 12.3 Prover work (worst case)
- **Setup:** none required. CSR/CSC of `idx` costs `O(nnz)`.
- **Online:**
  - `3nnz` for `Âz`, `B̂z`, `Ĉz`;
  - **`m0·Enc(n0,K0)`** for `W1`, a single level-0 encoding against two for the full mask;
  - `≈16·2^ℓ` for the front sumcheck, and `3nnz + 2^ℓ` for `σ1`;
  - `Enc(n2,K2)` for `W2`;
  - `Σ_s(4m_sK_s + O(μ_s²))` for the masked folds;
  - `Σ_{s<S−1} t_s·PtEval(K_s)` for the kernel updates;
  - `Σ_{s≥1} m_s·Enc(n_s,K_s)`;
  - `Enc(n_{S−1},N_S) + Enc(n2,K2)` for `G_a` and `G2`.
- **Leading term:** `m0n0⌈log₂K0⌉/2·M`.

### 12.4 Verifier work and exact kernel layout (proof-dependent work independent of `N`)
- **`V_in`** (input and index; it depends on challenges, so it is online):
  - `3nnz + O(2^ℓ)` for `r_M(α)`;
  - `O(m0K0)` to assemble `σ1` and fold its dense part through every stage. This is geometric: `O(m0K0)` in total.
  - `O(K2)` for `σ2`.
- **`V_pf`** (proof-dependent). **Kernel representation:** dense `σ1` part + a list of terms
  `(point x, scalar c, length L)`, each meaning `c·(basis_j(x))_{j<L}`.
  - At switch `s`, each query adds `(L_s(Q_q), ζ_q, K_s)`.
  - At the next reshape and fold (LAY≥1, message region `a`, `μ` bits, `c* = ⌊L/a⌋`, `r = L mod a`), a term becomes
    **at most two prefix pieces**, using `basis(c·a + j) = basis(c·a)·basis(j)` for `j < a`
    (`LinearCodes.NovelBasis.Pad.basis_block_factor`, `Upstreaming/NovelBasisPad.lean`, [EST-local]):
    - `(x, c·P(c*), a)` with `P(c*) = Σ_{c<c*} eqw(θ)_c·∏_{bits h of c}Ŵ_{log a + h}(x)`, computed by an `O(μ)` digit
      recursion;
    - `(x, c·eqw_{c*}·basis(c*a)(x), r)` if `r > 0`.
  - Full pieces stay single at later levels, so each term has ≤ `S` pieces.
  - At the terminal, pieces are expanded at `O(N_S)` per point.
- **Total:** `V_pf = O(Σ_s t_s(m_s + μ_{s+1} + log K_s) + (Σ_s t_s)·N_S + t2·K2 + ℓ + Σμ)`. It is independent of
  `N`, `q` and `nnz` up to `S = O(log N)`.
- [COMP] SM7: the factored kernel equals the dense kernel at every switch and at the terminal, under zero-padded
  reshapes, 12/12.
- **Correction of v2 (E00 U-E13).** v2 §2.2 claimed that a zero-padded reshape costs `O(K_{s+1})` per query. That
  was wrong: the two-piece representation costs `O(1)` extra scalars per term per level (E00_review Part K;
  SM7 here). Exact E-pow2 is sufficient but not necessary.

### 12.5 Extractor and simulator: §7.3, §7.4.

**ZK overhead.**
- Extra committed cells over a non-private recursion: pads `Σ_sm_sκ_s(n_s/K_s)`, plus `W2` (`n2`), `G_a`
  (`n_{S−1}`) and `G2` (`n2`).
- That is `O(Σ_sm_st_s·rate⁻¹ + n_{S−1} + n2)`, independent of `N` up to `S`, so the overhead is `1 + o(1)`.
- The full mask's `G1` doubled the level-0 oracle and its reads.

### 12.6 E00 reconciliation (misquotes corrected)
- **E00 v2** (`cdfb6cba`), full-mask E′-type headline: reads 8,107 / 10,641 / 13,077 against B0's 66,314 /
  1,049,378 / 16,778,042.
- **v1 Part C** at `2^20`: 8,610 and B0 1,049,378.
- v2 §12.5 of this SPEC misquoted them as 8,611 / 1,049,388. Corrected here.
- This SPEC's own full-mask E′ numbers (10,656 at `2^20`) differ from E00's by ≤ 15 reads (the `κ2` fixed-point
  convention).
- E00's FC criteria were written for the full mask. Their quantities map one to one (FC-1 oracle cells, FC-2 reads,
  FC-3 explicit cells, FC-4 rounds, FC-7 `V_pf`). §13 evaluates the accepted D-3 thresholds for `B^sm`.

---

## 13. Profiles (GF(2^128) corollary layer; `g03_params.out` PART SM; [COMP] exact rationals)

**Profile SM** (the proposed Q4 rule of §2.2: `p = 64`, relUDR, rate ≤ 1/4, `κ_s = t_s`, least `λ_q ≥ 101` with
`Σκ ≤ 2^-100`, interleaving factor 1). Stages are listed as `(m, a, κ, K, n, t)`. At level 0 the `a` entry is the
chunk length `L0 = ⌈N1/m0⌉`, which need not be a power of two (pad-first layout).

| N | S | rounds | reads | explicit | `u_a` (message region) | `u2` | oracle | Σκ | `λ_q` | reads vs B0 | stages |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2^16 | 3 | 34 | 5,638 | 629 | 393 (256) | 164 | 602,112 | 2^-100.78 | 102 | 11.8 | (16,4096,124,4220,2^15,124), (16,512,130,642,2^12,130), (4,256,137,393,2^11,137) |
| 2^20 | 4 | 44 | 8,112 | 651 | 393 (256) | 164 | 9,588,736 | 2^-100.21 | 102 | 129.4 | (16,65536,123,65659,2^19,123), (16,8192,124,8316,2^16,124), (16,1024,126,1150,2^13,126), (8,256,137,393,2^11,137) |
| 2^24 | 5 | 54 | 11,340 | 691 | 395 (256) | 180 | 153,391,104 | 2^-100.83 | 103 | 1479.5 | (16,1048577,125,1048702,2^23,125), (16,131072,125,131197,2^20,125), (16,16384,125,16509,2^17,125), (16,2048,126,2174,2^14,126), (16,256,139,395,2^11,139) |

`W2`: `(K2, n2, t2)` is `(164, 1024, 130)`, `(164, 1024, 130)` and `(180, 1024, 135)`.

**D-3 check (accepted thresholds).** Under reading (A) of the terminal, all three rows meet
`terminal ≤ 512` (`u_a` 393–395), `Σκ ≤ 2^-100`, and ≥ 32× fewer reads from `2^20` (×129.4, ×1479.5). Readings:
- (A) all `u_a` cells, including the folded pad images: 393–395, which meets the threshold;
- (B) the message region only: 256, which meets it;
- (C) `u_a + u2` (557–575): this **would fail** 512 unless the stop rule targets about 340.

Reading C is open (Q4 terminal accounting, §19.2).

**Fallback** (column factor `m_s/2^j` per fold round; G-4): same layouts, Σκ 2^-100.78 / 2^-100.17 / 2^-100.07. It
still meets `2^-100`, but the margin at `2^24` is thin (0.07 bits). GAMMA is single-column, unlike v2's level-0 line,
so the fallback is much milder than v2's (Profile E′ column-union 2^-99.18 at `2^24`, which fails; `PROXIMITY.md`
§1 and §3).

**Comparison rows** (not proposed):
- "flat" layout (non-pow2 chunks, no verifier shortcut): reads 5,171 / 7,230 / 9,325, rounds 31 / 40 / 49 (DESIGN
  §5 illustration, now exact);
- full-mask reference Profile E′: 8,119 / 10,656 / 13,092;
- B0 at the same convention: 66,353 / 1,049,417 / 16,778,054.

**GF(2^128) corollary (proposed statement).**

> For `F = GaloisField 2 128`, `β` per O1, the §2.2 Q4 rule and every circuit with `N = p+q ≤ 2^24`,
> `B^sm[Σ]` satisfies `Generic.Targets.capstoneFor` with knowledge budget `2^-100` and privacy budget 0.

- It is exhibited exactly only at `N ∈ {2^16, 2^20, 2^24}`, `p = 64`. Every other `N ≤ 2^24` is a V04 obligation.
- Every profile verdict is **conditional on O2** (the factor-1 HYP-CA bridges), unless the fallback rows are used.

**Profile T** (tiny regression) and **Profile M** (B0) are as in v2.

---

## 14. Corrections C1–C10 (G02 review)

| corr. | requirement | how v3 applies it |
|---|---|---|
| C1 | read-union budget | now per level (`|set Q_s| ≤ κ_s`; `G_a` and `G2` share positions) |
| C2 | aligned pad blocks | pad-first `L = 0` at level 0 and `W2`; aligned high block `L = 1` at `s ≥ 1` |
| C3–C8 | as v2 | unchanged |
| C9 | non-adaptive read list | §7.2 |
| C10 | no Zook Lemma 7.3 import | direct triangular proof (§9) |

---

## 15. G05 data interfaces (suggested)

v2 §15 plus the following:
- `Bsm.Sched` (per-level `μ, a, κ, d, t, δ`);
- `Bsm.layout0` / `Bsm.layoutHi` (LAY0 / LAY≥1);
- `Bsm.maskCoins`, `Bsm.Mstage` (eval), `Bsm.maskCoeff`, `Bsm.sigma2Update`;
- `Bsm.foldMsg`, `Bsm.reshape`;
- `Bsm.Ga`, `Bsm.blinderMsg`, `Bsm.terminal`;
- `Bsm.readList`, `Bsm.decision`;
- `Bsm.D` (the claim family `D_{s,j}`), `Bsm.bad`, `Bsm.kappa`;
- `Bsm.SimCoins` (`Y`), `Bsm.Psi`, `Bsm.sim`;
- the kernel representation `KTerm = (point, scalar, length)` for B01 (verifier cost only; security does not use
  it).

---

## 16. Item → task map

| item | tasks |
|---|---|
| SM1–SM3 | M01 (degree-2 instance of the mask algebra, G02 A9 with `s_1(1) = 0`) |
| PAD(s) for LAY0 and LAY≥1 | C08 |
| L-TRI with `2S+5` blocks; `Ψ` identity; L-COMP | M04, M05, M07, with R03/R07 |
| FOLD (masked, degree-2, hidden constant) | R05, C05 |
| SWITCH, GAMMA (N6′), TERM | C05, C06 |
| HYP-CA bridges | C01, C03 (O2) |
| `E_B` / AGR | I04, C07, B01 (D-4 adapter, §19.2) |
| claim chain, `nativeState` | I05, I06, S05 |
| costs and kernel layout | B01 (E01–E04 optional) |
| profiles | V03, V04 |
| delta list | B00, B02 |

---

## 17. Theorem-to-implementation delta list (for B00)

B00 starts from **E00 §8's D-numbering** (D1–D24). v2 §17's `G-` ids are kept in `SPEC_v2_archived.md` for
cross-reference.

Small-mask changes relative to E00 §8 (which was written for the full mask):
- **E00 D5 (masks):** bizook3 uses **full** mask columns `r` in the first tree. `B^sm` uses per-level pads,
  sum-zero fold masks inside `W2` and a terminal blinder of size `N_S`. This is a larger delta than before.
- **E00 D6 (pads):** bizook3 has high pads at `L0` (a multiple of 256) on its first tree only, and none at later
  levels. `B^sm` uses pad-first at level 0 and aligned high pads at **every** level `s ≥ 1`.
- **E00 D11 (schedule):** bizook3's fixed 2-stage schedule has a clear terminal of about `N/128`. `B^sm` grows `S`
  with `N` and has a **blinded** terminal of ≤ 512 cells.
- **E00 D13/D12:** the fold convention and `ζ` batching are unchanged. bizook3's fold sumchecks are **unmasked**.

**No bizook3 measurement applies** to B0, `B^fm` or `B^sm`.

---

## 18. Validation ([COMP] only)

```
python3 -I evidence/G03/checks/g03_sm_check.py     # B^sm: ALL CHECKS PASSED (8)     ~8 s
python3 -I evidence/G03/checks/g03_rcs_check.py    # B^fm reference: ALL CHECKS PASSED (8)
python3 -I evidence/G03/checks/g03_spec_check.py   # B0: ALL CHECKS PASSED (15)
python3 -I evidence/G03/checks/g03_params.py       # profiles incl. PART SM: ALL PROFILE CHECKS PASSED
```

`g03_sm_check` (GF(2^8)/GF(16); own implementation of §5–§7 with LAY0/LAY≥1):
- **SM0** `B^sm[Σ₀]` equals the B0 class bit for bit.
- **SM1** SM1/SM2/SM3 for `μ = 1..4`.
- **SM2** completeness 32/32 (4 schedules × 4 query patterns × 2 witnesses).
- **SM3** the §12.2 formulas, including rounds = `ℓ+5+Σμ+S`.
- **SM4** exact laws `real(w1) = real(w2) = sim` for 3 schedules × {random, zero, repeated}.
- **SM5** five controls differ, so the per-level budgets, the masks and the blinder are load-bearing.
- **SM6** the masked fold-round inclusion `⊆ MCA ∪ root`: 500 families × 16 θ, 0 violations.
- **SM7** factored kernel = dense kernel, 12/12.

These are not proofs. Soundness is checked only per round, on toy words.

---

## 19. Open items

### 19.1 Mathematical obligations (producers)
- **O1** (C00/F04) normalizers for `β`. Privacy-load-bearing at every level.
- **O2** (C01/C03) HYP-CA bridges (i)–(iv) for interleaved codes (`PROXIMITY.md`). Every profile verdict is
  conditional on them.
- **O3** (C05/C06) FOLD (masked), SWITCH, GAMMA (N6′), TERM lemmas in Lean.
- **O4** (M01) SM1–SM3. SM1 already has scratch Lean.
- **O5** (R05) compressed degree-2 rounds with a hidden constant, for arbitrary messages.
- **O6** (R07/R08) the front-end identities.
- **O7** (C08/M04/M05/M07) PAD(s) for LAY≥1, `Ψ`, L-TRI in the PRIVACY F2 form, L-COMP.
- **O8** (B01) the cost derivations of §12, the decoder cost and agreement (MC-1), and the kernel-representation
  correctness proof (`basis_block_factor` + digit recursion).
- **O9** the Zook Nov-16 revision is unread; no Zook theorem is imported.
- **O10** the `Prover` co-import plan.
- **O11** (G05/F07/I02) Lean encodings, including the stage-indexed families.
- **O12** (V04) profile numerics for every `N ≤ 2^24`.
- **O14** (B00/B02) the delta list.

### 19.2 Kept open (user or policy level; not decided here)
- **D-4 adapter scope.** Is `Classical.choose` inside ArkLib's BW `linsolve` acceptable for the Lean definition of
  `E_B`, or is a solver-parametrized adapter required before the capstone closes? The lead's default is "required,
  non-blocking". The coordinator or user decides.
- **G-4 fallback.** If the factor-1 bridge fails, Profile SM's fallback rows still meet `2^-100` (thin margin at
  `2^24`). Whether to accept that margin, narrow the size range, or raise `λ_q` is user-level.
- **Q4 terminal accounting.** Reading (A) counts all `u_a` cells (393–395), (B) counts the message region (256), and
  (C) counts `u_a + u2` (557–575). Under (C) the rule must stop near 340, which costs about one more level at some
  sizes. User-level.

### 19.3 Choices the design note left to the owner (resolved here as [PROP])
- **Pad placement and kernel layout:** LAY0 pad-first; LAY≥1 message-first with aligned high pads; two-piece
  kernel (§3.3, §12.4).
- **Sum-zero masks** (no per-stage `µ̃`/`ε`): adopted.
- **Last-stage fold before the blinders:** allowed (`μ_{S−1} ≥ 0`; the profiles use 2–4 folds).
- **`B^fm[Σ]`:** kept only as the reviewed reference, not as a second admissible instance of the final theorem. This
  is [PROP]; the lead may decide otherwise.

### 19.4 Discrepancies noted (not decided)
- **Round count.** DESIGN §1 (its line "`ℓ + 4 + Σ_s μ_s + (S − 1) + 2`. This is one more than SPEC v2's
  `ℓ + 5 + Σ_s(μ_s + 1)`") and the task statement say "one more round than v2". Both expressions equal
  `ℓ + 5 + Σμ + S`, so this is an arithmetic slip: v2 has its γ round before the folds, and `B^sm` has the blinder
  round after them. SM3 checks the
  formula, and SM0 shows that `B^sm[Σ₀]` has B0's `ℓ+6` rounds. The extra rounds in Profile SM (34 / 44 / 54 against
  E′'s 31 / 40 / 49) come from one more **level** caused by power-of-two message regions plus pads, not from the
  design.
- **DESIGN §1.** It describes `O_s` columns as "`chunk` and `κ_s` fresh pads" without fixing an order. v3 fixes
  LAY≥1 as message-first with aligned high pads. Pad surjectivity then needs the affine offset (true for
  `β_d + span`; [EST-local] lemma) instead of the pad-first lemma.
- **DESIGN §5 illustration.** It used non-pow2 chunks: about 7,200 reads and about 8.95M oracle cells at `2^20`.
  The exact "flat" row is 7,230 / 8,949,760. The proposed pow2 layout is 8,112 / 9,588,736.

### 19.5 Pending review
When v3 was written, `evidence/G03_smallmask_review/` held only work in progress (`scripts/sm_model.py`,
`scripts/smr_lib.py`, an empty `lean/`) and no review report. v3 does not use that material. Corrections are
expected to touch at most one labeled block each (SM, LAY, PAD, FOLD, SWITCH, GAMMA, TERM, PRIV, L-TRI). The
§13 numbers would change only if a correction alters a formula of §12.2 or a ledger row of §8.3.

---

## 20. Completion template

**Task ID and status:** G03, **needs-resolution.** v3 specifies one authoritative construction, `B^sm[Σ]` (small
masks, per the user's D-2), as **PROPOSED/[PAPER]**. The full-mask `B^fm[Σ]` (`SPEC_v2_archived.md`, `d3c0301d`) is
the reviewed reference, and B0 is the base case. The lead's defaults are applied where they are not user-level. The
D-4 adapter scope, the G-4 fallback and the Q4 terminal accounting remain open (§19.2). The small-mask review is
pending.

**Files (evidence only):**
- `evidence/G03/SPEC.md` (v3);
- `SPEC_v2_archived.md` (`d3c0301d…`, verbatim);
- `SPEC_v1_archived.md`;
- `SHA256SUMS`;
- `checks/g03_sm_check.py` (+ `.out`, new);
- `checks/g03_params.py` (+ `.out`, PART SM added);
- `checks/g03_rcs_check.*` and `checks/g03_spec_check.*` (unchanged).

No `.lean`, `tasks.json`, interface, pin, `Review/`, `rust/` or other worker's file was edited.

**Theorems:** none; this is a design gate. Typed targets are proposed in §8, §9 and §15.

**Reused, [EST]:**
- ArkLib `Spartan.Algebra.*`, `BerlekampWelch.decoder_eq_some`, `ProximityGap.{rs_mcaError_le_of_le_relUDR, mcaError_interleaved_eq}`;
- Mathlib Schwartz–Zippel;
- integrated F02/F03/I00/I01/M00/M06.

**Reused, [EST-local]:** `NovelBasis*`, `NovelPadPrivacy.affine_highPad_uniform`,
`NovelPadQueries.{raw_queries_source_independent, affine_raw_queries_source_independent}`,
`Pad.{basis_block_factor, basis_eval_affine_ne_zero}` (`Upstreaming/NovelBasisPad.lean`), `InterleavedDistance.*`,
`Mask.Proofs.observation_bijective`, `PadPrivacy.{prob_masked_surjective, prob_adaptive_joint_mask}`,
`M00.prob_product`.

**Reused, [LEAN-scratch]:** `SmallMask.lean` (SM1), `ChainLaw.lean`.

**Proof outline ([PAPER]):**
- **Completeness:** SM1 plus linearity.
- **Knowledge soundness:** the claim chain with masked fold transitions (SM1 on decoded masks), ζ-batched switches,
  the two-code γ lemma and the spot-checked terminal; `E_B` decodes `Π_1`.
- **HVZK:** one block-triangular change of variables over `Y`, with the order
  `p_0, M_0, p_1, M_1, …, p2, g_a, g2` and per-level budgets.

**Validation ([COMP]):** 8/8 (small mask), 8/8 (full mask), 15/15 (B0), profiles pass. **Axioms:** N/A.

**Remaining assumptions:** O1–O14; §19.2 (user/policy); the §19.5 review.

**Discrepancies:**
- The round count is not "+1" (§19.4).
- v2's `O(K_{s+1})` reshape claim was wrong (corrected, §12.4).
- v2's E00 quotes were wrong (corrected, §12.6).
- v2 §0's `4ℓ+6` should read `4ℓ+5`.

**Delivered SPEC.md sha256:** in `evidence/G03/SHA256SUMS` and the session report.

---

## 21. Superseded by v3
- v2's final-design status for the full mask: `B^fm[Σ]` becomes the reviewed reference (D-2).
- v2's "intermediate oracles may be read freely" no longer holds for the final design: per-level budgets (§9).
- v2 Profile E′ as the proposed profile is replaced by Profile SM.
- v2 §2.2's `O(K_{s+1})` reshape cost is corrected (§12.4).
- v2 §12.5's E00 quotes are corrected (§12.6).
- v2's "never reveal" list is replaced by the PRIVACY F1 read criterion (§9).
- v2's L-TRI recipe "iterate `prob_joint_mask`" is replaced by the PRIVACY F2 form (§9).
