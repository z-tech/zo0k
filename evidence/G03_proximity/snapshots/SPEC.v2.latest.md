# G03 — Bizook construction specification, version 2 (PROPOSED; scope update applied)

Gate G03 ("Freeze complete mathematical Bizook construction"). Specification worker's deliverable, 2026-11-19,
version 2. It supersedes version 1 of this file. Every v1 formula survives as the B0 instance `Σ₀` of the family
below (§21 lists what is superseded).

**This document does not freeze the construction.** Per the coordinator's update, a technical lead (separate
session; entry point `evidence/HANDOFF_TECH_LEAD.md`) decides the unresolved construction mathematics. Here every
item is labeled with its evidence class (legend below), and every outstanding choice or obstruction is collected for
the lead in §19. Nothing in this file decides those choices. Where a default is named, it is a **proposal**.

**Inputs.**
- **Baseline.** B0 from `evidence/G02/PLAN.md`, with the review corrections C1–C10 from
  `evidence/G02_review/REVIEW.md`.
- **Coordinator / G04 notes.** Unique decoding; a named first-message extractor; native route R2
  (`evidence/G04_prep/DOSSIER.md`).
- **Scope update** (`Bizook/Scaffold/SCOPE_UPDATE.txt`, cards E00/B00–B02/E01–E04/F06/F07):
  - generic over finite characteristic-two fields, codes and admissible parameters;
  - GF(2^128) is a corollary;
  - B0 is classified;
  - an efficient recursive terminal is required where needed;
  - explicit algorithms with paper cost formulas go to B01;
  - there is a theorem-to-implementation delta list;
  - Lean cost proofs (E01–E04) are optional and shaped nothing here.

No contract, target or security predicate is changed.

**Evidence-class legend** (used throughout; summary table in §0.1):

| tag | meaning |
|---|---|
| **[EST]** | Established. A Lean result already audited (G01 types and axioms, or an integrated closure: F02/F03/I00/I01/M00/M06, local `Mask*`/`NovelBasis*`/`InterleavedDistance`), cited by exact name. Only its stated hypotheses are claimed. |
| **[REV]** | Reviewed on paper: the G02 independent review of B0 (C1–C10 applied). |
| **[PAPER]** | A derivation written in this file. Unreviewed, and not a proof until a producer task proves it. |
| **[COMP]** | Computational regression evidence: deterministic Python over toy fields, GF(2^4)/GF(2^8). **Never a proof**, only a consistency check of the stated formulas on small instances. |
| **[PROP]** | A proposed choice (parameter, layout, schedule or library route). Decision pending (§19). |

**Status: needs-resolution** (§20). The recursive family `B[Σ]` is **[PROP]** with **[PAPER]** arguments; its open
mathematical points are in §19.1. B0 is **[REV]** + **[PAPER]** + **[COMP]**, labeled *base case / reference*,
and cannot close the efficient-protocol gate by itself.

**Evidence files** (`evidence/G03/checks/`, all [COMP]; §18):
- `g03_spec_check.py`: the B0 instance, 15/15.
- `g03_rcs_check.py`: the recursive family `B[Σ]`, 8/8. Includes the bit-for-bit regression `B[Σ₀] = B0`, exact
  toy-field view laws, the fold-round inclusion, the switch-round bound and the factored-kernel regression (R7).
- `g03_params.py`: exact-rational evaluation of the proposed admissibility and ledgers for GF(2^128) profiles.

---

## 0. Summary and classification

**One named family `Bizook.B[Σ]`** of public-coin IOPs for the fixed square R1CS `cs : Generic.ConstraintSystem F p q`.
Its parameters are:
- a finite field `F` with `CharP F 2`;
- the novel-basis Reed–Solomon codes of §3;
- the admissible parameters `Π = (κ, t, d, δ, Σ)` (§2).

Relation `cs.Sat x w`; statement `x : Fin p → F`; witness `w : Fin q → F` (arbitrary field elements).

**Front end**, shared by every schedule (rounds `1..ℓ+5`; B0 algebra unchanged):
1. Commit `W1` (witness, sumcheck masks, pads) as an `m0`-column interleaved RS codeword.
2. Row point `τ`, then masked zero-check sumcheck (suffix-selector mask; compressed cubic rounds; challenges
   `ε, α_1..α_ℓ`).
3. Hidden product gadget (`W2`, `λ`, `T`, `U`).
4. Batched hidden linear claim (`η`).
5. Full blinders `G1`, `G2` and the aggregate `µ'`, then `γ`.

**Terminal: the recursive code-switching schedule `Σ = (S; μ_s, codes, t_s)`.**
- The masked vector `u1 = g1 + γf1` is never sent.
- Stage `s` runs a column-fold sumcheck over `μ_s` column bits of its oracle `O_s`, then either commits the folded
  vector as the unpadded interleaved codeword `O_{s+1}` (queries and batching follow), or, at the last stage, sends
  the folded vector in the clear.
- The small aux codeword `W2` keeps a B0-style blinded mini-terminal: `u2` in full, spot checks at the end.

**Classification (scope update, E00):**

| construction | schedule | terminal | reads (N = 2^20, GF(2^128), Σκ ≤ 2^-100) | role |
|---|---|---|---|---|
| **B0** | `Σ₀ = (S=1, μ0=0)` | `u1` in full: `K1 ≈ q` cells | ≈ 1,049,417 | **base case / reference baseline** [REV][PAPER][COMP]. Its terminal check is the last-stage check of every schedule. It **cannot close the efficient-protocol gate**: witness-linear terminal and reads fail E00 FC-2/3/7/11. |
| **B[Σ_E]** | `μ0 = 4`, `μ_s = 4`, stop at column dimension `≤ 512` (S = 3 at 2^20) | ≤ 512 cells | ≈ 10,656 (Profile E′, exact E-pow2; ×98.5 fewer) | **proposed** efficient member [PROP][PAPER][COMP]. Meets the *draft* E00 FC-11 numerically (§12.5, §13). Its soundness and joint-HVZK arguments are [PAPER] only (§19.1). |

The proposal is to state one Lean capstone for every admissible `Σ`, with stage-indexed families, so that B0 is an
instance. This is [PROP]; the lead may instead stage a B0 milestone under a distinct target name (E00 §6).

Verifier **computation** stays `Θ(nnz + N)`: the circuit is read online to form `r_M(α)`, and the kernel `σ1` has
witness length. The construction is **not holographic**, and no sublinear verifier *time* is claimed. Reads and the
explicit terminal are what shrink (§12).

**Proposed errors** (§8.5; [PAPER] derivations in §8.4, exact rationals):
- front end `(4ℓ+6)/|F|`;
- `γ`: `(1+n0+n2)/|F|`;
- each fold round `(n_s+2)/|F|`;
- each switch `(1−δ_s)^{t_s} + 1/|F|`;
- terminal `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})`.

**HVZK:** perfect (`ζ = 0`) for every `Σ` by one change of variables over the whole view (§10.3), [PAPER] +
[COMP].

**Open D-2.** `B[Σ]` as written is the **full-mask** variant: a full-length blinder `G1` beside `W1`. It roughly
doubles oracle length, level-0 encoding work and level-0 reads relative to a non-private protocol (peer review F1).
Zook claims `1 + o(1)` ZK overhead.
- The small-mask alternative (per-level pads, degree-2 suffix masks in fold sumchecks, a masked terminal, and a joint
  argument across levels) is **unresolved mathematics** (E00 U-E2).
- Choosing between them is E00 D-2, a user/lead decision. **This SPEC does not decide it.** The full-mask variant is
  specified because it is the only one with a complete [PAPER] argument here. **Extraction:** unique-decode `W1` with an explicit decoder (§8.1); agreement is [PAPER].

### 0.1 Evidence status by section

| section / item | class | what exactly is established, and what is not |
|---|---|---|
| §2.3 layout, residual ⇔ Sat | [EST] | F02/F03 (+F07 generic lifts) |
| §3 novel-basis encoder, injectivity, prefix span, pad surjectivity, interleaved unique decoding | [EST] for the cited local lemmas (`NovelBasisRank.prefix_evaluation_surjective`, `NovelPadQueries.raw_queries_source_independent`, `InterleavedDistance.novelBasis_unique_decoding`, `FFT.affine_domain_injective`) | Normalizer nonvanishing for the chosen `β` is **not** established (O1). The code-image identification with ArkLib/z-lean RS submodules is not done (C01). |
| §3 pad-first layout (C2 resolution) | [PAPER] + [COMP] (K1, K2, Z1, N7) | uses `highPadHom` at `L = 0` |
| §4 front-end algebra | [REV] (B0) + [PAPER] + [COMP] (I1–I7) | the ArkLib `Spartan.Algebra` identities cited are [EST]; the A1 Lean link is not |
| §5 schedule, coins, challenge domains | [PROP] | full-field challenges (Q1), mask layout (Q5) |
| §6 prover, §7 verifier, read list | [PROP] + [COMP] (C1, R0–R2) | exact cost formulas [PAPER] (§12) |
| §8.1 extractor algorithm | [PAPER] | decoder agreement with `dec` is a B01/C07 obligation (MC-1) |
| §8.2–8.3 claims, bad events, `nativeState` | [PAPER] | generic skeleton [EST] in G04 scratch Lean (`knowledgeSound_of_firstMessage_badEvents`) |
| §8.4 front-end rows (τ, ε, α, λ, η) | [REV]/[PAPER] + [COMP] | lifting lemmas I01 [EST]; Schwartz–Zippel [EST] (Mathlib) |
| §8.4 γ row (two codes, one aggregate) | [PAPER] + [COMP] (S1; analyst F) | the MCA theorems are [EST] **for their own events**; the bridge to `Close^m` and the two-code inclusion are not (§19.1 T1, T2) |
| §8.4 fold, switch, terminal rows (recursive) | [PAPER] + [COMP] (R5, R6) | no library theorem covers them as stated (§19.1 T1) |
| §10 joint HVZK, simulator | [PAPER] + [COMP] (Z1, R3, R4, N1–N7) | M00/M06 are [EST]; their application to the recursive view is [PAPER] (§19.1 T3) |
| §11 completeness | [PAPER] + [COMP] (C1, R1) | – |
| §12 cost formulas | [PAPER] (for B01) + [COMP] (R2) | primitive-cost justifications are B01's |
| §13 profiles | [COMP] (exact-rational evaluation) | `norm_num` proofs are V04's |
| §17 delta list | [PAPER] | B00 owns it |

---

## 1. Sources and pins

| Object | Path / pin |
|---|---|
| Contract (frozen) | `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Review/R1CS.lean` |
| Targets | `Bizook/Capstone/GenericTargets.lean` (main, F06), `Bizook/Capstone/Targets.lean` + `Field.lean` (GF(2^128) corollary layer) |
| Scaffold | `Bizook/Scaffold/{README,SOURCES,WORKER_PROMPT,SCOPE_UPDATE,CONTINUE_BROADENED_PROMPT}.txt`, `tasks.json` |
| Reuse ledger | `evidence/G01/REUSE_LEDGER.txt` |
| Baseline / review | `evidence/G02/PLAN.md`, `evidence/G02_review/REVIEW.md` |
| G04 | `evidence/G04_prep/DOSSIER.md`, `NativeRoute.lean` (`nativeState`, `TerminalLaw`, `knowledgeSound_of_firstMessage_badEvents`) |
| Analyst | `evidence/G03_soundness/{ANALYSIS.md, params.*, soundness_checks.*, Audit.*}` |
| E00 draft | `evidence/E00/e00_costs.{py,out}` (no requirements text yet at the time of writing) |
| Integrated | `evidence/{F02,F03,I00,I01,M00,M06}/CLOSURE.txt`; F06 in `evidence/capstone-scope-update-2026-11-19/` |
| ArkLib | `.lake/packages/Arklib` @ `51a35e417c2ebbace76e4fff746d3f521bf1f812` |
| z-lean | `.lake/packages/sumcheck` @ `d6202f1fd5d51d001158313e20a66bc26a0be414` |
| Local Lean | `Bizook/{MaskAlgebra,MaskTargets}.lean`, `Bizook/Proofs/Mask{,2}.lean`, `Bizook/Model/{PadPrivacy,NovelPadPrivacy,NovelPadQueries}.lean`, `Upstreaming/{NovelBasis*,InterleavedDistance}.lean` |
| Benchmarked implementation | `rust/bizook` (crate `bizook3`): `DESIGN.md`, `src/protocol.rs` (read for §17 only) |

---

## 2. Parameters and admissibility (`Params`, `Adm`)

### 2.1 Parameter list
**Field.**
- `F` with `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`, and `e := finrank (ZMod 2) F`, so `|F| = 2^e`.
- `β : ℕ → F` with `β_0..β_{e−1}` linearly independent over `𝔽_2` (data, with its proof).

**Circuit.**
- `cs : Generic.ConstraintSystem F p q`.
- `ℓ := clog2(p+q)` (row variables).
- `N1 := q + 3ℓ + 1` (message cells of `W1`).
- `nnz := Σ_M #nonzero(cs.M)` (representation size, §12.1).

**Level-0 code** (`W1`, `G1`): `μ0`, with `m0 := 2^{μ0}` columns; `κ0` (pads per column); `L0 := ⌈N1/m0⌉`
(message cells per column); `K0 := κ0 + L0`; `d0`, with `n0 := 2^{d0}`; `δ0 ∈ ℚ`; `t0`.

**Aux code** (`W2`, `G2`): `κ2`; `K2 := κ2 + 4`; `d2`, with `n2 := 2^{d2}`; `δ2`; `t2`.

**Schedule `Σ`.** `S ≥ 1` stages. For `1 ≤ s ≤ S−1` the stage has:
- `μ_s ≥ 0`, with `m_s := 2^{μ_s}`;
- `K_s ≥ ⌈K_{s−1}/m_s⌉` (column dimension);
- `d_s`, with `n_s := 2^{d_s}`;
- `δ_s`, `t_s`;
- pads `κ_s := 0`.

The terminal size is `N_S := K_{S−1}`. Stage 0 is the level-0 code above. B0 is
`Σ₀ := (S = 1, μ0 = 0)` with `K0 = κ0 + N1`.

**Budgets** (data; their truth is a V-task): `budget.knowledge`, and `budget.privacy := 0`.

### 2.2 Admissibility `Adm` (shape conditions only, never a security conclusion)
- **A-shape.** `p + q ≥ 2` (so `ℓ ≥ 1`).
- **A-domain.** `1 ≤ d_s ≤ e − 1` for every code (the affine offset `β_{d}` exists), and `K_s ≤ n_s`.
- **A-radius (proposed, Q2: unique decoding, relative UDR; unique decoding itself is a coordinator decision).** `0 < δ_s` and `2·δ_s·n_s ≤ n_s − K_s` (i.e.
  `δ_s ≤ (dist_s − 1)/(2n_s)`), for every code `s ∈ {0..S−1, 2}`.
  - This is ArkLib `rs_mcaError_le_of_le_relUDR`'s premise.
  - It implies unique decoding (`2δn < dist`) and the spot-check margin `2δn ≤ dist`.
  - Single-column codes with `3δn < dist` may alternatively use z-lean `MCA_unique_decoding_bound`.
- **A-query.** `1 ≤ t0 ≤ κ0` and `1 ≤ t2 ≤ κ2`: the ZK read budget, with C1 read-union. Also `1 ≤ t_s` for
  `s ≥ 1` (no pad requirement there, §10).
- **A-reshape.** `m_s·K_s ≥ K_{s−1}` for `1 ≤ s ≤ S−1`. Equality is a special case; the zero-padded tail is honest 0
  and harmless (§6 prover, §19.1 T1c: the kernel is zero on the tail).
- **A-budget.** Not part of Adm: `Σ_r κ_r ≤ budget.knowledge < 1` must be **proved** per profile (V03/V04).
- **E-pow2 (efficiency profile condition, not security).** **Exact** reshape with power-of-two next-column
  dimension: `K_s = m_{s+1}·2^{a_{s+1}}` and `K_{s+1} = 2^{a_{s+1}}`, for `0 ≤ s ≤ S−2`.
  - At level 0 the message region is enlarged with zero slack cells, so `L0 := K0 − κ0`.
  - With the column-major reshape of §5.4, this makes the verifier's tensor shortcut exact (§12.4, E00 §4.5 / FC-7).
  - With zero-padded reshape, the last partial column breaks the factorization, and the correction costs
    `O(K_{s+1})` per query, which is linear in `N` at `s = 0`.
  - Soundness, completeness and ZK do not use E-pow2.

`Adm` is nonvacuous: every profile in §13 satisfies it, and its budget inequality holds there.

Small fields or huge dimensions can be admissible yet fail the budget. GF(2^32) at `N = 2^20` gives only 2^-10; see
the analyst's §5. **No theorem is claimed for every parameter combination.**

### 2.3 Layout (F03, generic in F per F07)
- `ℓ := clog2(p+q)`; rows `2^ℓ` via `rowIndex` (public rows first, zero rows after `p+q`).
- `pow2Matrices`, `pow2Statement`, `pow2Witness` (padded witness entries are 0 **by definition**; only `w` is
  committed).
- LSB-first cube `cubeIndex`.
- Row vectors `y_M := Â_M ẑ`.
- `Sat ⇔ residualMLE = 0` (F03 `sat_iff_residualMLE_eq_zero`; the generic-F lift is F07's job).
- The constant-one pin is the application's (F03 `withOne`).

---

## 3. Codes (C00–C02, C07 data)

- **Basis and domain.** `basis β k i = ∏_{j<k, bit_j(i)} Ŵ_j` (LCH14). Code `(d, K)` uses `k := d` bits.
  - Domain `L(s) := β_d + Σ_{j<d} bit_j(s)·β_j` for `s ∈ Fin 2^d` (`FFT.span`/`addressEquiv`; injective by
    `affine_domain_injective`).
  - Encoder `Enc_{d,K}(c)[s] := Σ_{i<K} c_i·basis(β,d,i)(L(s))` (`NovelBasis.encode`).
  - It is linear and injective, and its image is `RS[L, K]` (C01, via `prefix_span_degreeLT` and
    `FFT.message_polynomial_injective`).
- **Generator row.** `Bas_{d,K}(x) := (basis(β,d,i)(L(x)))_{i<K}`, so `Enc(c)[x] = ⟨c, Bas(x)⟩`.
- **Interleaving.** An `m`-column interleaved word is `y ∈ (F^m)^n`, stored row-major (cell `x·m + c`).
  `Enc^m(c_0..c_{m−1})` is row `x` ↦ `(Enc(c_c)[x])_c`.
- **Pad-first aligned block (C2).** `W1` column `c` has coefficients `(p1^{(c)} ‖ chunk_c(msg1))`:
  - `κ0` pads at basis indices `0..κ0−1`;
  - message cells after them;
  - `chunk_c := msg1[c·L0 .. (c+1)·L0)`, zero-filled beyond `N1`.

  `W2` is `(p2 ‖ ρ1, ρ2, π, σ)`. This is the `L = 0` instance of `NovelPadPrivacy.highPadHom` (factor
  `basis(0) = 1`), so pad surjectivity at `≤ κ` distinct points is `NovelBasisRank.prefix_evaluation_surjective`
  and raw tuples are `raw_queries_source_independent` (L = 0).
  - No `0 ∉ L` premise is used (checks K2, Z1).
  - B0's message-first high-pad layout leaks at `0 ∈ L` (check N7) and is rejected.
- **Closeness (proposed definition; matches z-lean's MCA event shape).** `Close^m_{δ}(c, y) :⇔ ∃ T ⊆ Fin n, |T| ≥ n(1−δ) ∧ ∀ x ∈ T, c[x] = y[x]` (row equality).
- **Decoder (definition).** `dec^m_s(y) := some v` iff `Close^m_{δ_s}(Enc^m v, y)`, and `none` otherwise.
  - Unique by A-radius (`InterleavedDistance.novelBasis_unique_decoding`, any `columns`).
  - Total.
  - This mathematical definition is what the security proof uses. The explicit algorithm computing it is §8.1, and
    the agreement proof is C07/B01.

---

## 4. Front-end algebra (unchanged from B0; R03, R05, R07 data)

Characteristic 2 (`+ = −`). Sumcheck round `j` binds row coordinate `X_{j−1}` (ArkLib Sumcheck order).

- **Row polynomials** (ArkLib `Spartan.Algebra`):
  - `eq(b,X) = ∏_i (b_iX_i + (1+b_i)(1+X_i))`;
  - `M̃z := rowProduct`;
  - `P_τ := firstVirtual = eq(τ,·)(ÃzB̃z + C̃z)`, with `deg_{X_i} ≤ 3`;
  - `Σ_b P_τ(b) = res̃(τ)` and `res̃ = 0 ⇔ Sat`.
- **Row combinations** (public):
  - `r_M^pub(α)_j = Σ_s eq(bits(rowIndex s),α)·cs.M[s, inl j]`;
  - `r_M^w(α)_i = Σ_s eq(…)·cs.M[s, inr i]`;
  - so `M̃z(α) = ⟨r_M^pub, x⟩ + ⟨r_M^w, w⟩` (I6).
  - `a, b, c`, `a_pub`, `a_w`, … are defined as these combinations, and `E := eq(τ,α)`.
- **Mask** (`3ℓ+1` coins `m_{j,e}`, `tail`):
  - `s_j(Y) = Σ_{e=1}^3 m_{j,e}Y^e`;
  - `M(X) = tail + Σ_j s_j(X_{j−1})·∏_{i≥j} X_i`;
  - `Σ_b M(b) = s_1(1)`;
  - round-`j` partial sum `h^M_j(Y) = s_j(Y) + Y·R^M_{j−1} + [j<ℓ]s_{j+1}(1) + [j=ℓ]tail`;
  - challenge-free compressed observation (`MaskTargets.observe`);
  - `M(α) = tail + Σ_j s_j(α_j)∏_{i>j}α_i`.
  - A1 is paper-proved in the G02 review; its Lean link to the local `Mask` proofs is pending.
- **Masked sumcheck.**
  - `Q := εP_τ + M` and `h_j(Y) := Σ_{b∈{0,1}^{ℓ−j}} Q(α_{<j},Y,b)`; the prover sends `(c_{j,0},c_{j,2},c_{j,3})`.
  - The verifier sets `run_0 := µ̃`, `c_{j,1} := run_{j−1}+c_{j,2}+c_{j,3}`, `run_j := ĥ_j(α_j)`, `R := run_ℓ`.
  - `ĥ_j(0)+ĥ_j(1) = run_{j−1}` for **arbitrary** messages (I7).
- **Gadget.** `π = ρ1ρ2`, `σ = ρ1b + ρ2a`, `T = ρ1+λa`, `U = ρ2+λb`, and `TU = π + λσ + λ²ab`.
- **Claims and batching.**
  - L1 `ρ1+λa_w = T+λa_pub`;
  - L2 `ρ2+λb_w = U+λb_pub`;
  - L3 `εEπ + εEλσ + λ²εEc_w + λ²M(α) = λ²R + εETU + λ²εEc_pub`.

  The batched claim is `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`, with these vectors (pads 0):
  - **σ1** on the message cells of `f1`:
    - `w_i ↦ λr_A^w(α)_i + ηλr_B^w(α)_i + η²λ²εE r_C^w(α)_i`;
    - `m_{j,e} ↦ η²λ²α_j^e∏_{i>j}α_i`;
    - `tail ↦ η²λ²`.
  - As an `m0 × K0` matrix, `σ1[c][κ0+i] := σ1^{msg}[c·L0+i]`, and 0 elsewhere.
  - **σ2** on `(ρ1, ρ2, π, σ)`: `(1, η, η²εE, η²εEλ)`.
  - **µ** `:= T + λa_pub + η(U+λb_pub) + η²(λ²R + εETU + λ²εEc_pub)`.

  Identities for **arbitrary** decoded data:
  - `⟨f1,σ1⟩ + ⟨f2,σ2⟩ + µ = e1 + ηe2 + η²e3` (the L1–L3 residuals);
  - `e3(T*,U*) = Φ(λ) = λ²Δ + εEλ(σ'+σ*) + εE(π'+π*)`, with `Δ = εE(a'b'+c') + M'(α) + R` (I4, I5).
- **Blinders.**
  - `g1 ∈ F^{m0×K0}` and `g2 ∈ F^{K2}` are uniform.
  - `G1 := Enc^{m0}_0(g1)`, `G2 := Enc_2(g2)`, `µ' := ⟨g1,σ1⟩ + ⟨g2,σ2⟩`.
  - After `γ`: `u1 := g1 + γf1` (not sent) and `u2 := g2 + γf2` (sent).
  - Virtual oracle `O_0 := G1 + γW1` (row-wise) and `Y2 := G2 + γW2`.

---

## 5. Coins, challenges, rounds, proof strings (P00, I02 data) [PROP]

### 5.1 Prover coins (uniform, independent, finite, nonempty)
`Coins := F^{3ℓ+1} (masks) × F^{m0×κ0} (p1) × F² (ρ1, ρ2) × F^{κ2} (p2) × F^{m0×K0} (g1) × F^{K2} (g2)`.
- The prover uses no other randomness. In particular, intermediate oracles `O_s` (`s ≥ 1`) carry **no** pads.
- Derived cells are not coins.

### 5.2 Round schedule (one string, then one challenge, per round; `rounds = ℓ + 5 + Σ_s (μ_s + 1)`)
| round | prover string `Π_r` (cells) | challenge `ρ_r` (uniform) |
|---|---|---|
| 1 | `W1` (`m0·n0`) | `τ ∈ F^ℓ` |
| 2 | `µ̃` (1) | `ε ∈ F` |
| 2+j, j≤ℓ | `(c_{j,0},c_{j,2},c_{j,3})` (3) | `α_j ∈ F` |
| ℓ+3 | `W2` (`n2`) | `λ ∈ F` |
| ℓ+4 | `(T,U)` (2) | `η ∈ F` |
| ℓ+5 | `G1 ‖ G2 ‖ µ'` (`m0n0 + n2 + 1`) | `γ ∈ F` |
| post-γ, per stage `s = 0..S−1`: `μ_s` fold rounds | `(c0,c2)` of the stage-`s` fold round (2) | `θ_{s,j} ∈ F` |
| then the switch round of stage `s < S−1` | `O_{s+1} = Enc^{m_{s+1}}_{s+1}(reshape(v^{(s+1)}))` (`m_{s+1}n_{s+1}`) | `(Q_s ∈ (Fin n_s)^{t_s}, ζ_s ∈ F^{t_s})` |
| then the terminal round (`s = S−1`) | `v^{(S)}` in the clear (`N_S`) | `(Q_{S−1} ∈ (Fin n_{S−1})^{t_{S−1}}, S2 ∈ (Fin n2)^{t2})` |

- `u2` (`K2` cells) is appended to the **first** post-γ string, after its other cells.
- For B0 (`S=1`, `μ0=0`) the first post-γ string is the terminal one: `u1 ‖ u2`, with challenge `(S1, S2)`. This is
  exactly v1.
- `Rand r := PUnit` and `len r := 0` outside `1..rounds`.
- **All challenges are full-field or full index tuples, and zero is allowed.** Every zero value is a root counted in
  §8.4 (the analyst's checks H; Q1).
- Query positions are sampled **with replacement**.

### 5.3 Layout constants
- `Π_1`: cell `x·m0 + c` holds `Enc_0(f1^{(c)})[x]`.
- `Π_{ℓ+5}`: `G1` likewise at `[0, m0n0)`, `G2[x]` at `m0n0 + x`, `µ'` at `m0n0 + n2`.
- `O_{s+1}`: row-major, `m_{s+1}` columns.

### 5.4 Fold conventions (rust-compatible)
Columns fold **top bit first**: `fold_θ(cols)[i] := cols[i] + θ·(cols[i] + cols[i + m/2])` for `i < m/2`.
- Row weights: `eqw(θ⃗)_c := ∏_j (bit_{μ−j}(c) ? θ_j : 1+θ_j)`, with the first challenge on the top bit.
- Reshape: `v ∈ F^{K_s} ↦ columns chunk_c(v ‖ 0)` of length `K_{s+1}`.

---

## 6. Honest prover `P` (explicit algorithm; B01 pseudocode level) [PROP]

```
Input: x, w (any; behaviour total), coins.  Each message uses only earlier challenges.
R1   z := (x, w); y_A, y_B, y_C := Â z, B̂ z, Ĉ z                         // sparse mat-vec
     f1 := columns (p1^(c) || chunk_c(w || masks || tail)); W1 := Enc^{m0}_0(f1)        → send
R2   send µ̃ := m_{1,1}+m_{1,2}+m_{1,3}
R2+j for j=1..ℓ: tables of eq(τ,·), Ã z, B̃ z, C̃ z and the mask bound at α_{<j};
     h_j := Σ_b Q(α_{<j}, Y, b) by linear-time table folding; send (c_{j,0}, c_{j,2}, c_{j,3})
Rℓ+3 a, b := folded tables at α; aux := (ρ1, ρ2, ρ1ρ2, ρ1 b + ρ2 a); W2 := Enc_2(p2 || aux)  → send
Rℓ+4 send (T, U) := (ρ1 + λa, ρ2 + λb)
Rℓ+5 r_M^w(α) for M ∈ {A,B,C} (sparse, using the eq(·,α) table); σ1, σ2 (§4)
     send G1 := Enc^{m0}_0(g1), G2 := Enc_2(g2), µ' := ⟨g1,σ1⟩ + ⟨g2,σ2⟩
post u := g1 + γ f1 (m0 × K0); u2 := g2 + γ f2; k := σ1 (m0 × K0)
     for s = 0..S−1:
        for j = 1..μ_s:  h := m/2;  c0 := Σ_{i<h} ⟨u_i,k_i⟩;  c2 := Σ_{i<h} ⟨u_i+u_{i+h}, k_i+k_{i+h}⟩
                         send (c0, c2) [‖ u2 if first post-γ string];  receive θ;  u := fold_θ(u); k := fold_θ(k)
        v := u_0;  k' := k_0                                         // single column, length K_s
        if s < S−1:  cols := reshape(v); send O_{s+1} := Enc^{m_{s+1}}_{s+1}(cols) [‖ u2 if first]
                     receive (Q_s, ζ_s);  k̂ := k' + Σ_q ζ_q·Bas_s(Q_s(q));  u := cols;  k := reshape(k̂)
        else:        send v [‖ u2 if first]                          // terminal
```

The prover never checks `Sat`. For a satisfying witness every check passes (§11).

---

## 7. Verifier `V`: non-adaptive read program and decision (P01, I03, V01; C9) [PROP + COMP]

### 7.1 Read list (fixed order; a function of `ρ` only; repeats re-read the same cell)
1. `Π_2[0]`; `Π_{2+j}[0..2]` for `j=1..ℓ`; `Π_{ℓ+4}[0,1]`; `Π_{ℓ+5}[m0n0+n2]` (µ').
2. `u2`: the last `K2` cells of the first post-γ string.
3. Each fold-round string: `(c0, c2)`.
4. The terminal string: all `N_S` cells of `v^{(S)}`.
5. For each `q` in `Q_0`: row `q` of `W1` (`m0` cells of `Π_1`), then row `q` of `G1` (`m0` cells of `Π_{ℓ+5}`).
6. For each `s ≥ 1` and `q` in `Q_s`: row `q` of `O_s` (`m_s` cells of the stage-`(s−1)` switch string).
7. For each `x` in `S2`: `W2[x]`, then `G2[x]`.

Nothing else is read:
- no `W1`/`G1` row outside `Q_0`;
- no `W2`/`G2` cell outside `S2`;
- no out-of-domain point, and no `c_{j,1}`.

Any change to this list re-opens the §10 leakage ledger.

### 7.2 Decision (total; on arbitrary cells)
```
R := run_ℓ (§4); E := eq(τ,α); r_M(α) (sparse, reads cs once); σ1, σ2, µ
run := µ' + γ µ + ⟨u2, σ2⟩;  k := σ1;  ok := true
for s = 0..S−1:
   for j = 1..μ_s: (c0,c2) read; c1 := run + c2; run := c0 + c1 θ + c2 θ²; k := fold_θ(k)
   k' := k_0;  for q: row := (s=0 ? G1_row(q) + γ·W1_row(q) : O_s_row(q));  z_q := Σ_c eqw(θ⃗_s)_c row_c
   if s < S−1:  k̂ := k' + Σ_q ζ_q Bas_s(Q_s(q));  run := run + Σ_q ζ_q z_q;  k := reshape(k̂)
   else:        ok &= ⟨v^(S), k'⟩ = run;  ok &= ∀q: ⟨v^(S), Bas_{S−1}(Q(q))⟩ = z_q
ok &= ∀x∈S2: ⟨u2, Bas_2(x)⟩ = G2[x] + γ W2[x]
accept iff ok
```

For B0 this is exactly v1:
- (i) `⟨u1,σ1⟩+⟨u2,σ2⟩ = µ'+γµ`;
- (ii) `Enc(u_i)[x] = G_i[x] + γW_i[x]` on `S_i`.

There is no intermediate check. Every consistency obligation is pushed into the next claim, as in the front-end
sumcheck.

### 7.3 Query complexity (distinct cells per string; proposed `bounds.queries`)
- `W1`: `m0·|set Q0| ≤ m0t0`.
- `µ̃`: 1. Rounds: 3 each. `W2`: `|set S2| ≤ t2`. `(T,U)`: 2.
- `G`-string: `1 + m0|set Q0| + |set S2| ≤ 1 + m0t0 + t2`.
- Fold strings: 2 each, plus `K2` on the first post-γ string.
- `O_s` strings: `m_s|set Q_s| ≤ m_st_s`.
- Terminal: `N_S` (plus `K2` if it is the first post-γ string).

Total `≤ 4 + 3ℓ + K2 + 2Σμ_s + N_S + 2m0t0 + Σ_{s≥1} m_st_s + 2t2` (check R2).

---

## 8. Soundness specification (route R2; named extractor; unique decoding)

### 8.1 Named extractor `E_B` (explicit algorithm; G04-D2; B01/E03 obligations) [PAPER]
```
E_B(x, Π, c : Unit):                      // permitted inputs: x, the prover strings Π; reads ONLY Π_1
  for c in 0..m0−1:  y_c := (Π_1[x·m0 + c])_{x < n0}
     f_c := UniqueRSDecode(L_0, y_c, K0, e := ⌊δ0·n0⌋)   // Berlekamp–Welch or Gao; deg f_c < K0 or FAIL
  if some FAIL or #{x : ∀c, f_c(L_0(x)) = y_c[x]} < n0(1−δ0):  return 0
  v_c := NovelCoefficients(f_c) ∈ F^{K0}                // inverse LCH14 transform on 2^{⌈log2 K0⌉} points
  msg1 := concat_c v_c[κ0 .. K0);  return (msg1[0..q))
```

- **Agreement obligation (C07/B01):** `E_B x Π () = wpart(dec^{m0}_0(Π_1))`, and `0` when `none`.
  - Per-column decoding with radius `e ≤ (n0−K0)/2` is correct by A-radius.
  - A common agreement set of size `≥ n0(1−δ0)` is equivalent to interleaved closeness.
- **Cost (paper, B01):**
  - Gao's algorithm with schoolbook arithmetic costs `O(n0²)` field operations per column; with fast polynomial
    arithmetic, `O(n0 log² n0)`.
  - The total is `O(m0·n0²)`, or `O(m0 n0 log² n0)`, plus `O(m0 n0)` for the check and `O(m0 K0 log K0)` for the
    basis conversion.
  - It is deterministic and worst-case, independent of any success probability.
- **Not acceptable as the efficient extractor:** satisfiability search, `Classical.choose` (allowed only in the
  analysis definition `dec`), and reading challenges.

### 8.2 Intermediate relations at every arrow (R00; `D1 := dec^{m0}_0(Π_1)`, `D2 := dec_2(W2)`; primes = decoded) [PAPER]
**Front-end claims `C_1..C_{ℓ+4}`:**

| after | claim |
|---|---|
| τ | `D1 ≠ none ∧ res̃_{x,w'}(τ) = 0` |
| ε | `D1 ≠ none ∧ Σ_b Q'(b) = µ̃` |
| α_j | `D1 ≠ none ∧ Σ_{b∈{0,1}^{ℓ−j}} Q'(α_{≤j}, b) = run_j` |
| λ | `D1, D2 ≠ none ∧ Φ'(λ) = 0` |
| η | `D1, D2 ≠ none ∧ ⟨D1,σ1⟩ + ⟨D2,σ2⟩ = µ` |

**γ claim:** `C_γ :≡ ∃ v1 v2, Close^{m0}_{δ0}(Enc^{m0}_0 v1, O_0) ∧ Close_{δ2}(Enc_2 v2, Y2) ∧ ⟨v1,σ1⟩+⟨v2,σ2⟩ = µ'+γµ`.
It is over the raw words, with no `D_i` conjunct.

**Post-γ claims.**
- `Ok2 :≡ Close_{δ2}(Enc_2 u2, Y2)`, with `u2` fixed by the first post-γ string.
- `O_s^{(j)}` is the `j`-fold of `O_s` by `θ_{s,≤j}`, `k^{(s,j)}` the folded kernel, and `run_{s,j}` the verifier's
  running value. Here `run_{0,0} = µ'+γµ+⟨u2,σ2⟩` and `run_{s,0} = c_s`.
- `D_{s,j} :≡ Ok2 ∧ ∃ v (unique), Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ Σ_b ⟨v_b, k^{(s,j)}_b⟩ = run_{s,j}`.

Post-γ state sequence:
- after fold round `(s,j)`: `D_{s,j}`;
- after switch `s < S−1`: `D_{s+1,0}`, with `O_{s+1}` the committed string,
  `k^{(s+1)} = reshape(k' + Σ_q ζ_qBas_s(Q_s(q)))` and `c_{s+1} = run_{s,μ_s} + Σ_q ζ_q z_q`;
- after the terminal round: `decision = accept`.

**Link from γ to the post-γ chain.** For every first post-γ string (any `u2`), `¬C_γ ⇒ ¬D_{0,0}`:
- if `Ok2` holds, `u2` is the unique close `v2`, and no `v1` completes the γ claim;
- if `Ok2` fails, `D_{0,0}` is false.

So the first post-γ challenge is charged as `¬D_{0,0} ∧ (next claim)`. The next claim is:
- `D_{0,1}` if `μ0 ≥ 1` (fold bound);
- `D_{1,0}` if `μ0 = 0` and `S ≥ 2` (switch bound);
- `accept` if B0 (terminal bound).

Witnesses per arrow:
- `w` (input);
- decoded `(w', masks')` from the retained `W1` (rounds 1..ℓ+2);
- plus decoded aux from the retained `W2` (ℓ+3, ℓ+4);
- the γ-combination codewords (γ);
- the decoded stage messages `v` (post-γ).

Every claim is a function of the prefix only.

### 8.3 Bad events and state (G04 `nativeState`) [PAPER; generic skeleton EST]
- `bad_0 := C_1`, and `bad_j := ¬C_j ∧ C_{j+1}` along the chain above. The γ claim and `D_{s,j}` are links; the
  last link is `decision`.
- `afterVerifier x i := [0<i] ∧ (Valid ∨ ∃ j<i, bad_j)`, with `Valid :⇔ cs.Sat x (E_B x Π ())`.

`empty` and `proverMoves` hold for every statement and string (dossier F1/F3).

**Terminal law (S05):** `accept ⇒ ∃ j, bad_j`, by induction along the claim chain, since the last claim is
`decision`.

### 8.4 Per-round bounds (fixed prefix, `¬Valid`, no earlier bad event; lifted by I01) [PAPER + COMP]
| round | bound | derivation | reuse / new |
|---|---|---|---|
| τ | `ℓ/|F|` | `¬Valid ∧ D1 ≠ none ⇒ res̃ ≠ 0`, total degree ≤ ℓ | Mathlib `schwartz_zippel_totalDegree`; F03 (generic via F07); I01 — R01/R02 |
| ε | `1/|F|` | `εres̃(τ) + s'_1(1) + µ̃`: degree 1, nonzero | ArkLib `firstVirtual_cubeSum_eq_residualMLE`; A1; I01 — R03/R06 |
| α_j | `3/|F|` | `ĥ ≠ h*`, both of degree ≤ 3 and fixed before α_j | `decompress_consistent`; degree lemmas; I01 — R03/R05/R06 |
| λ | `2/|F|` | `Δ ≠ 0` ⇒ `Φ'` nonzero, degree ≤ 2 | I5; I01 — R07/R08 |
| η | `2/|F|` | `(e1,e2,e3) ≠ 0` (`T, U` fixed) | I4; I01 — R07/R08 |
| γ | `(1 + n0 + n2)/|F|` | `[¬C_η ∧ C_γ] ⊆ MCA_0(γ) ∪ MCA_2(γ) ∪ Root(γ)` (two codes, one aggregate, see below) | ArkLib `rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq` (interleaved `m0`); z-lean `MCA_unique_decoding_bound` (m0 = 1, 3δn < d) — C03/C05/C06 |
| fold `(s,j)` | `(n_s + 2)/|F|` | far → close is an MCA event of the line `(lo, lo+hi)` on `C_s^{⋈m/2^j}`; else `dec(O^{(j)}) = fold(v)` and the degree-2 sumcheck has `ĥ ≠ h*` | ArkLib relUDR + A27; new degree-2 compression lemma — C03/C05/R05 |
| switch `s` | `(1−δ_s)^{t_s} + 1/|F|` | either `F_s := O_s^{(μ_s)}` is far, or the next decoding `v' ≠ dec(F_s)`, so agreement ≤ `(1−δ_s)n_s` (margin `2δn ≤ dist`); or `v' = v` with a false kernel claim and a nonzero ζ-affine form | I01 `condProb_triple_queries_le` + root count — C04/C05/C06 |
| terminal | `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})` | `Ok2` false: S2 spot check. Else `v^{(S)} ≠ dec(F_{S−1})` (agreement ≤ (1−δ)n), or `v^{(S)} = dec(F_{S−1})` and the kernel check fails | I01 — C04/C05/C06 |

γ-round inclusion (new lemma N6, two codes; checks S1 and analyst F):
- if no MCA event occurs, the witnessing sets give correlated agreement for both pairs;
- uniqueness then gives `v_i = dec(G_i) + γD_i`, so `D_1, D_2 ≠ none`;
- `¬C_η` makes the γ-polynomial nonzero of degree 1 (`Root`).

Fold rounds (check R5): if `dec(O^{(j−1)}) = v`, then `dec(O^{(j)}) = fold_θ(v)` for **every** θ (rows agree on the
same set), so MCA is charged only when the word is far.

### 8.5 Proposed knowledge-error ledger `κ_r` (rational, ≥ 0, independent of x; [PAPER])
`(ℓ, 1, 3^{×ℓ}, 2, 2, 1+n0+n2)/|F|`, then per stage `s`:
- `μ_s × (n_s+2)/|F|`;
- `(1−δ_s)^{t_s} + 1/|F|` if `s < S−1`;
- finally `max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})`.

The MCA term `n_s/|F|` is valid for both library routes: z-lean's `(max(nδ,1)+1) ≤ n` for `n ≥ 2`.
B0 instance: `(ℓ,1,3,…,3,2,2,1+n1+n2)/|F|, max((1−δ1)^{t1},(1−δ2)^{t2})`, the same as v1.

### 8.6 Target form (G04-D3)
G06 publishes `KnowledgeSoundWith π R κ Unit E_B nativeState`. S06 proves it for the named `E_B` and derives
`Generic.Targets.knowledgeFor`. The proof skeleton is G04 F3 through I01 `knowledgeSound_of_fiber`.

### 8.7 Retained-oracle invariants
- `W1` is fixed at round 1 and `W2` at ℓ+3; `G1`, `G2`, `µ'` before γ; `O_{s+1}` before `(Q_s, ζ_s)`.
- Every claim refers to the **same** decodings of retained strings (masks and witness come from one `W1`).
- `C_γ` and the `D` claims use raw words, so far words are charged to MCA events, never assumed away.
- The verifier touches `W1`/`G1` only at rows `Q_0`, and `W2`/`G2` only at `S2`.

---

## 9. (reserved; v1 numbering of the dependency map is merged into §8.4)

---

## 10. HVZK specification (M01–M08; C1, C4, C9, C10)

### 10.1 Leakage ledger (fixed ρ; every schedule) [PAPER + COMP]
`Y_real := (T_sc, (T,U), W1|rows(set Q0), W2|set S2, u1, u2)`:
- `T_sc` is translated by `observe(masks)`, a challenge-free bijection;
- `(T,U)` is translated by `(ρ1,ρ2)`;
- `W1` rows use the pads `p1^{(c)}` per column, surjective at `≤ κ0` distinct rows (`prefix_evaluation_surjective`);
- `W2` cells use `p2`;
- `u1` is translated by `g1`, and `u2` by `g2`.

The map is block-triangular in the coin order (masks, ρ, p1, p2, g1, g2), so `Y_real` is uniform for every `w`
(A6, from M00).

**Every other read cell is a public function** `Φ_Σ(x, ρ, Y)`:
- `µ' = ⟨u,σ⟩ + γµ` (needs the completeness identity, hence `Sat`);
- `G1` rows `= Enc(u1)[x] + γW1[x]`, and `G2` cells likewise;
- all fold-round messages, all `O_s` cells (`s ≥ 1`) and `v^{(S)}` are deterministic functions of `u1` and `ρ`.

Hence intermediate oracles need **no pads and no read budget** (check R4: reading all of `O_1` keeps the laws
equal).

**C1 read-union budget** (proposed M08 hypothesis): the distinct rows read in `W1` or `G1` number `|set Q0| ≤ t0 ≤ κ0`
per column, and those in `W2` or `G2` number `|set S2| ≤ t2 ≤ κ2`.

**Never reveal:**
- `M(α)`, any `s_j(α_j)`, `a, b, c, π, σ, ρ1, ρ2`;
- any `W1`/`G1` row outside `Q0`, or `W2`/`G2` cell outside `S2`;
- out-of-domain or evaluation claims of `W_i`/`G_i`;
- `c_{j,1}`.

### 10.2 Simulator `S_B` (explicit algorithm; M03/B01) [PAPER]
```
S_B(x; coins):  coins = (ρ, T_sc ∈ F^{3ℓ+1}, (T,U) ∈ F², u1 ∈ F^{m0×K0}, u2 ∈ F^{K2},
                          f1 : Fin n0 → F^{m0}, f2 : Fin n2 → F)            // all uniform; no witness
  R := reconstruct(T_sc, ρ); σ1, σ2, µ := public formulas (x, ρ, T, U, R)
  virtual proof Ψ:  Π_1 := f1;  Π_2, Π_{2+j} := T_sc;  Π_{ℓ+3} := f2;  Π_{ℓ+4} := (T, U)
                    Π_{ℓ+5} := (Enc^{m0}(u1) + γ f1) ‖ (Enc_2(u2) + γ f2) ‖ (⟨u1,σ1⟩ + ⟨u2,σ2⟩ + γ µ)
                    post-γ strings := the honest terminal algorithm of §6 run on (u1, u2, k := σ1, ρ)
  return (x, ρ, answers of V's read program run on Ψ)
```

- Cost (B01): `O(nnz + 2^ℓ)` for `σ`, which is the same as the verifier.
- Plus the post-γ terminal: `Σ_s (4m_sK_s + t_sK_s) + Σ_{s≥1} m_s Enc(n_s,K_s)`. Lazily, only the read rows are
  needed: `t_s·m_s` point evaluations.
- Plus `G1` rows at `Q0`: `t0·m0·K0` (or one encode).
- The random functions can be sampled in full at linear cost (`m0n0 + n2` elements) or lazily.
- There is no search and no witness.

### 10.3 Proof route [PAPER + COMP]
For a satisfying `w` and fixed `ρ`, real read cells `= Ψ(x, ρ, Y_real)` (identities above), and `Y_real` is uniform
on `F^{3ℓ+1} × F² × F^{m0·|set Q0|} × F^{|set S2|} × F^{m0K0} × F^{K2}`. The simulator's `Y` has the same law.
Averaging over `ρ` (M00 `prob_product`) gives `ZeroKnowledge … (fun _ => 0)`.

C10: Zook Lemma 7.3 is not cited. Checks:
- Z1 (B0: 8 patterns, `κ>t`, `0∈L`);
- R3 (three recursive schedules × random/zero/repeated patterns): `real(w1) = real(w2) = sim` exactly;
- N1–N7, R4 controls.

Obligations (A-labels):

| ID | obligation | producer |
|---|---|---|
| A1 | mask partial sums `= observe` (challenge-free); paper-proved | M01 (+R03) |
| A2 | `T_sc = ε·compress(P-rounds) + observe(masks)` | M01, M04 |
| A3 | gadget translation and L3 equivalence | M04, R07 |
| A4 | per-column pad-first surjectivity at `≤ κ0` rows; `W2` likewise; two words jointly with the read-union rule | C08 |
| A5 | blinder block, and **post-γ terminal outputs are functions of `(u1, u2, ρ)`** (new for Σ) | M05, C09 |
| A6 | n-block triangular uniformity (M00) or M06 with ε = 0 | M00/M05/M06 |
| A7 | real `= Ψ` on read cells; the simulator runs the same Query program; finite nonempty coins | M02, M03, M07, M08 |
| A8 | Adm | F04, C00 |

---

## 11. Completeness trace (P02, P03, S01) [PAPER + COMP]
For `Sat(x,w)` and any coins and `ρ` (zeros included):
1. `res̃ ≡ 0` gives `Σ_bQ(b) = µ̃`. The compressed rounds reconstruct `h_j`, and `R = Q(α) = εE(ab+c) + M(α)`.
2. L1 and L2 hold by definition, and L3 by the gadget identity. So `⟨f,σ⟩ = µ`, and the initial post-γ claim
   `Σ_c⟨u1_c,σ1_c⟩ = µ'+γµ+⟨u2,σ2⟩` holds.
3. Each honest fold message is the true round polynomial, so `run` tracks `⟨fold u, fold k⟩` exactly.
4. At a switch, honest `O_{s+1}` encodes `v`. Every `z_q = Enc_s(v)[Q(q)] = ⟨v, Bas_s(Q(q))⟩` (linearity), so the
   batched claim holds for every `ζ`.
5. At the terminal, `⟨v^{(S)},k'⟩ = run` and all row checks hold. The `W2` checks hold by linearity.

Hence `prob = 1`. Checks: C1 (96/96, B0) and R1 (40/40, five recursive schedules, including zero-padded reshape).

---

## 12. Efficiency (paper cost formulas for B01; formal query bounds remain main-track V-items)

### 12.1 Cost model (primitives; B01 must justify each for GF(2^128))
- `M`, `A`: a field multiplication and an addition.
- Matrix representation: `A, B, C` as sparse lists, `nnz` entries total (CSR/CSC). One pass costs `nnz` multiply-adds.
- `Enc(n, K)`: the LCH14 additive transform, at most `(n/2)⌈log₂K⌉` `M` + `n⌈log₂K⌉` `A`. Levels above
  `2^{⌈log₂K⌉}` only copy, as Rust `DESIGN.md` states. Correctness is `FFT.transform_eq_encode`.
- `PtEval(K)`: `Bas(x)` at one point, about `K` `M` (tensor product) plus `O(log² K)` for the `Ŵ_j(x)`.
- Weighted multipoint accumulation `Σ_q ζ_qBas(x_q)`: `t·PtEval(K)`, or one transposed transform `O(n log K)`.
- Randomness is counted in field elements.

### 12.2 Communication, reads, rounds (exact formulas; check R2)
- **Proof length (oracle cells):**
  `|Π| = 2m0n0 + 2n2 + 3ℓ + 4 + K2 + 2Σ_s μ_s + Σ_{s=1}^{S−1} m_sn_s + N_S`.
- **Distinct reads:** `Q ≤ 4 + 3ℓ + K2 + 2Σ_s μ_s + N_S + 2m0t0 + Σ_{s≥1} m_st_s + 2t2`.
- **Rounds:** `ℓ + 5 + Σ_s (μ_s+1)`.
- **Terminal / base-case size:** `N_S` cells in the clear, plus the `W2` mini-terminal `K2 = κ2 + 4` cells.
- **Verifier randomness:** `2ℓ + 4 + Σ_s μ_s + Σ_{s<S−1} t_s` field elements (τ, ε, α, λ, η, γ, θ, ζ), plus
  `Σ_s t_s + t2` indices.
- **Prover randomness:** `3ℓ + 3 + m0(κ0 + K0) + κ2 + K2` field elements.

For the proposed Profile E′ (§13) at `N = 2^20`: `Q = 10,656`, of which `N_S = 512`, against `1,049,417` for B0. The oracle length
`|Π| ≈ 2·rate⁻¹·N` stays linear for every schedule (it is an IOP proof length).

### 12.3 Prover work (worst case; deterministic given coins)
- **Setup** (per circuit, witness-independent, optional):
  - CSR/CSC of `A, B, C` (`O(nnz)`);
  - row-index map;
  - domain points and transform twiddles per code (`O(n_s)` each).

  There is **no commitment to matrices** (not holographic).
- **Online:**
  - `3nnz` (`Âz, B̂z, Ĉz`);
  - `+ 2m0·Enc(n0,K0)` (`W1`, `G1`);
  - `+ 2Enc(n2,K2)`;
  - `+ ≈16·2^ℓ` (front-end sumcheck by table folding; masks `O(ℓ)`);
  - `+ 3nnz + 2^ℓ` (`r_M^w(α)`, `σ1`);
  - `+ m0K0` (`µ'`) and `+ m0K0 + K2` (`u1`, `u2`);
  - `+ Σ_s 4m_sK_s` (fold sumchecks and folds; geometric per stage);
  - `+ Σ_{s<S−1} t_s·PtEval(K_s)` (kernel updates);
  - `+ Σ_{s≥1} m_s·Enc(n_s,K_s)` (intermediate commitments).

  The dominant term is `2m0·Enc(n0,K0) ≈ m0n0⌈log₂K0⌉` `M ≈ 2·rate⁻¹·N·log(N/m0)`.

### 12.4 Verifier work (worst case)
- **Online public-matrix access:** `3nnz + O(2^ℓ)` to form `r_M(α)`. It depends on the challenge α, so it cannot be
  precomputed in this non-holographic design.
- **Plus:**
  - `O(ℓ)` (sumcheck);
  - `m0K0` (forming `σ1`);
  - `Σ_s 2m_sK_s` (kernel folds);
  - `Σ_s t_s m_s` (row folds);
  - `Σ_{s<S−1} t_s·PtEval(K_s)`, or transposed transforms;
  - `t_{S−1}·PtEval(N_S) + N_S` (terminal);
  - `t2·PtEval(K2)`.
- **Total:** `Θ(nnz + N)` computation; reads are polylogarithmic in `N` for `Σ_E`.

**Split into `V_in` and `V_pf`** (E00 FC-7):
- `V_in` is the input- and index-dependent part: `r_M(α)`, `σ1` and the fold of the public kernel `σ1` through all
  `Σμ_s` rounds, `O(nnz + 2^ℓ + m0K0)`.
- `V_pf` is the proof-dependent part.

**Tensor shortcut under exact E-pow2.** Then `V_pf` is independent of `q`, `N` and `nnz` up to logarithmic factors:
- Let `K_{s+1} = 2^a`. Then `Bas_s(x)[c·2^a + j] = basis_{c·2^a}(x)·basis_j(x) = [∏_{h: bit_h(c)} Ŵ_{a+h}(x)]·basis_j(x)`
  (`NovelBasisPad.basis_block_factor`).
- So the stage-`(s+1)` fold of the `ζ_q·Bas_s(x_q)` part of the kernel is the scalar
  `∏_h((1+θ_h) + θ_hŴ_{a+h}(x_q))` (top-bit-first order) times `Bas_{(a)}(x_q)`.
- The verifier keeps these kernel parts in factored form and expands only at the terminal, at `O(N_S)` per query
  point.

`V_pf = O(Σ_s t_s(m_s + d_s + μ_{s+1}) + (1 + Σ_s t_s)·N_S + Σμ_s + ℓ + t2·K2)`.

B0 (`m0 = 1`, `S = 1`) has `V_pf = Θ(q)` (`⟨u1,σ1⟩` and `Enc(u1)` at `t1` points), so it fails FC-7.

Sublinear verifier time would need holography (preprocessed matrix commitments plus a second sumcheck). That is
**not** in this construction (§19.3 O8; E00 U-E1).

### 12.5 Reconciliation with the E00 draft (`evidence/E00/e00_costs.out`)
- E00's CS-route has the same structure:
  - level 0 with `2^{k0}` columns, pad-first `κ0 = t0` and full mask rows of width `2c0`;
  - unpadded later levels;
  - a clear terminal and a B0-style `W2` mini-terminal;
  - rounds `ℓ + 6 + r + K`, equal to `ℓ + 5 + Σ(μ_s+1)` here.
- Its ledger agrees: fold `(2+M)/|F|`, switch `1/|F| + (1−δ)^t`, line term about `(M0+n2)/|F|`.
- Its numbers agree to within the `κ2` fixed point and `+1` conventions: at `N = 2^20`, reads 8,611 (E00) versus
  8,625 (`g03_params` Profile E, the like-for-like comparison; the proposed E′ has 10,656), and B0 1,049,388 versus
  1,049,417.
- E00 union-bounds the terminal (sum); §8.4 uses `max`, which is tighter and also justified.
- `Σ_E` meets E00's **proposed** FC-11: for `N ≥ 2^20`, `Q ≤ Q(B0)/32`, `N_S ≤ 512` and `Σκ ≤ 2^-100`
  (`g03_params` PART E).

**E00.md** (`evidence/E00/E00.md`, read 20:20; draft) criteria versus this SPEC:

| E00 | requirement (abridged) | this SPEC | B0 instance |
|---|---|---|---|
| FC-0 | cost analysis is about the model's actual prover, verifier, named `E`, named `S` | §6, §7, §8.1, §10.2 are those algorithms; B01 names them | – |
| FC-1 | `L_tot` formula, linear | §12.2 (= E00 §4.4 with `ω = 1`) | meets |
| FC-2 | `Q_tot` exact, no `q`/`N`/`nnz` term | §7.3/§12.2: `4+3ℓ+K2+2Σμ+N_S+2m0t0+Σm_st_s+2t2` | fails |
| FC-3 | explicit cells `≤ 3ℓ+4+2K+T+K2`, `T ≤ T_max` | `N_S ≤ 512` by the `Σ_E` stopping rule; S grows with N | fails |
| FC-4 | rounds `ℓ+K+r+6` | `ℓ+5+Σ(μ_s+1)` (identical) | meets |
| FC-5 | quasi-linear prover, no dense or enumerative steps | §12.3 | meets |
| FC-6/7 | setup `O(nnz)`; `V_on = V_in + V_pf`, `V_pf` sublinear | §12.4 with E-pow2 | fails FC-7 |
| FC-8 | sparse index | §12.1 representation | – |
| FC-9 | explicit extractor, exact agreement, `T_dec ≤ c·M_0³`, no search | §8.1 (BW must be cubic; Gao quadratic) | meets |
| FC-10 | explicit, witness-free simulator running the real Query program | §10.2 | meets |
| FC-11 | GF128 nonvacuity (`Σκ ≤ 2^-100`, `T ≤ 512`, `E_tot ≤ 1024`, ratio ≥ 32) | Profile E′ (§13, exact E-pow2): explicit cells 719/740/760, ratios 8.2/98.5/1281.6 | fails |
| FC-12 | randomness accounting | §12.2 | meets |

Recorded differences (none changes any formula class):
- **(a) Mask layout.** E00 places the full mask in `Π_1` (`ω` layout, Rust-like). This SPEC keeps B0's order: `G1`
  is its own oracle at round ℓ+5. `L_tot`, `Q_tot`, `E_tot`, `R_tot` and every bound are identical. Re-layout is a
  coordinator choice (Q5).
- **(b) Terminal union.** E00 union-bounds the terminal round; §8.4 uses `max`.
- **(c) U-E3.** E00's "RBR state for ζ-batched code switching" is specified in §8.2–§8.4, checked by R5/R6, and has
  named proof obligations O3/O5.
- **(d) U-E4.** The interleaved MCA uses ArkLib `mcaError_interleaved_eq` (no column factor).
- **(e) U-E7.** Over GF(2^128) with `m0 = 16`, `Σκ ≤ 2^-100` was exhibited for `N ≤ 2^24`. Larger `N` needs wider
  `m0` (row width grows), because every fold-round MCA term is `n0/|F|`.
- **(f) U-E8.** `W2` keeps its mini-terminal.

E00's final acceptance is still pending (its D-1…D-5). G03 closure waits on it (Q4).

---

## 13. Profiles (GF(2^128) corollary layer; `g03_params.py/.out`, exact rationals)

Discharging the corollary needs:
- `GaloisField 2 128` facts (`CharP 2`, `e = 128`: `field128_finrank`);
- a fixed `𝔽_2`-basis `β` with normalizers `W_j(β_j) ≠ 0` (O1);
- the code facts (C00–C02);
- the numeric rows below (V04 `norm_num`).

Every row below is [COMP]: exact-rational evaluation of the [PAPER] ledger. The profiles are proposals (Q4), not
decisions.

**Profile E′ (the single proposed efficient profile; Q4).**
- `p = 64`, rate ≤ 1/4 per code, relUDR radii `δ = ⌊(n−K)/2⌋/n`.
- `m0 = m_s = 16` (`μ = 4`); stop at column dimension `≤ 512`.
- Exact E-pow2: `K0 = 16·K1`, and all `K_s` (`s ≥ 1`) are powers of two, so the FC-7 tensor shortcut is exact
  (regression R7).
- `κ0 = t0`, `κ2 ≥ t2`.
- Per-round query target: the least `λ_q ≥ 101` with `Σκ ≤ 2^-100`.

| N | S | rounds | reads | explicit cells | terminal | oracle cells | Σκ | stages `(K, n, t)` | reads ratio vs B0 |
|---|---|---|---|---|---|---|---|---|---|
| 2^16 | 2 | 31 | 8,119 | 719 | 512 | 1,084,111 | 2^-100.03 | (8192, 2^15, 149), (512, 2^11, 149) | 8.2 |
| 2^20 | 3 | 40 | 10,656 | 740 | 512 | 17,337,060 | 2^-100.78 | (131072, 2^19, 151), (8192, 2^15, 151), (512, 2^11, 151) | 98.5 |
| 2^24 | 4 | 49 | 13,092 | 760 | 512 | 277,383,928 | 2^-100.11 | (2097152, 2^23, 151), (131072, 2^19, 151), (8192, 2^15, 151), (512, 2^11, 151) | 1281.6 |

`W2`: `K2 ∈ {139, 140, 141}`, `n2 = 1024`, `t2 ≈ 124–127`. E′ meets every number in the *draft* E00 FC-11.

**Superseded variants** (kept in `g03_params.out` for traceability; not proposed):
- **Profile E** has no E-pow2. Its reads are 6,623 / 8,625 / 10,760, but it gets no tensor shortcut.
- **Profile E′zp** has power-of-two `K_s` for `s ≥ 1` but a zero-padded level-0 reshape. Its reads are 7,287 /
  9,760 / 12,196, and its shortcut is not exact at the 0→1 switch.

The reviewed revision of this SPEC called E′zp "E′".

**GF(2^128) corollary statement (proposed form; F6).**

> For `F = GaloisField 2 128`, the basis `β` of O1, Profile E′'s schedule rule and parameter formulas, and every
> circuit with `N := p + q ≤ 2^24` and `p ≤ 64`, the model `B[Σ_E′]` satisfies `Generic.Targets.capstoneFor` with
> knowledge budget `2^-100` and privacy budget `0`.

The admissible range is **part of the statement**.
- Exhibited exactly (exact rationals, [COMP]) only at `N ∈ {2^16, 2^20, 2^24}`, `p = 64`.
- Extending to every `N ≤ 2^24` is a V04 obligation: either a per-`N` table, or monotonicity of the ledger in `N` for
  the fixed rule. It is not yet shown.
- `N > 2^24` needs wider `m0`: every fold-round MCA term is `n0/|F|`, and `n0` grows with `N/m0`. It is outside the
  proposed statement.

**Reference B0 at the same convention:** reads 66,353 / 1,049,417 / 16,778,054 and terminals 65,670 / 1,048,722 /
16,777,347 at `N = 2^16 / 2^20 / 2^24`.

**Profile M** (B0, v1; also admissible now): `κ = t = 256`, `δ = 6/25`, rate ≤ 1/4. Σκ is about 2^-101.36 to 2^-101.25
over `(p,q) ∈ {(2,0),(1,1),(1001, 1046576),(2^20,2^20)}`.

**Profile T** (tiny, for regression only, **not** a security profile): `p=2, q=3`, `κ=t=8`, `δ=1/5`;
`Σκ ≈ 2^-2.58 ≤ 1/2`.

Generic small fields: GF(2^32)/GF(2^64)/GF(2^96) failure regimes are tabulated by the analyst (`ANALYSIS.md` §5).
Their parameters may be admissible, but the budget is not useful. No claim is made there.

**Ideal-IOP error only.** Merkle/Fiat–Shamir/QROM losses, hiding of the actual commitment, and bytes/time are not
included (scope update).

---

## 14. Corrections C1–C10 (where applied)

| C1 | `G` reads only at `Q0`/`S2`; read-union hypothesis; never-reveal list (§7.1, §10.1; N2, N3) |
|---|---|
| C2 | pad-first aligned block, `L = 0` (§3); K1/K2/Z1/R3; N7 shows the rejected layout leaks |
| C3 | legacy results cited by name (`Bizook.Mask.Proofs.*`, `Mask.Proofs2.terminal_suffix`, `MaskAlgebra.*`) |
| C4 | A6 via M00/M06 (§10.3) |
| C5 | A1 paper-proved, Lean pending |
| C6, C7 | no Zook 11.x or informal theorem is imported (§19.3 O9) |
| C8 | A0 not adopted |
| C9 | exact non-adaptive read list fixed in the proposal (§7.1) |
| C10 | direct triangular proof, no Lemma 7.3 import (§10.3) |

---

## 15. G05 data interfaces (suggested names; data only)

- **Parameters:** `B.Params F` (field facts, `β` with its independence proof, the §2.1 lists); `B.Adm`;
  `B.Sched` (`S`, per-stage `μ, d, K, t, δ`).
- **Layout:** F03 layout reexports (generic per F07).
- **Codes:**
  - `B.dom d`, `B.enc d K`, `B.encInter m d K`, `B.Bas d K x`;
  - `B.Close m δ`, `B.dec m s` (definition);
  - `B.RSDecode` and `B.decodeAlg` (the explicit algorithm of §8.1).
- **Messages:** `B.msg1`, `B.chunk`, `B.f1`, `B.aux`, `B.f2`, `B.Masks`.
- **Algebra:**
  - `B.rowComb`, `B.P`, `B.Mask`, `B.Q`, `B.roundPoly`;
  - `MaskAlgebra.compress`/`decompress`, `B.reconstruct`;
  - `B.sigma1` (matrix), `B.sigma2`, `B.mu`, `B.Phi`, `B.residuals`;
  - `B.foldCols`, `B.eqw`, `B.reshape`, `B.kernelUpdate`.
- **Protocol:** `B.Coins`, `B.Rand r`, `B.len r`, `B.rounds`; `B.prover` (§6), `B.readList ρ`, `B.decision` (§7.2),
  `B.verifier : Query`.
- **Security data:** `B.E` (= `E_B`), `B.claim r`, `B.bad j`, `B.kappa r`, `B.queries r`, `B.budgets`.
- **ZK data:** `B.SimCoins`, `B.virtualProof`, `B.sim`.
- **Typed targets:** `KnowledgeSoundWith` plus every §8.4 row, the §4 identities and §10.3 A1–A8, for G06.

The schedule-indexed claims `D_{s,j}` should be one family indexed by `(s, j)`, with uniform lemmas (no per-stage
copies).

---

## 16. Item → task map

| spec item | tasks |
|---|---|
| §2 parameters, Adm, generic field | G05, F04, F07, V03 |
| §3 basis, domain, encoder, interleaving | C00, C01 |
| §3 Close, unique decoding | C02, C07 |
| §3 pad-first rank and privacy | C08 |
| §4 front-end algebra | R01, R03, R05, R07, R08, M01 |
| §4 blinders | C09, R07 |
| §5 coins, rounds, layout | P00, I02, G05 |
| §6 prover algorithm | P00, P02, P03, B01 |
| §7 read program, decision, query bounds | P01, I03, V00, V01 |
| §8.1 extractor definition + algorithm | I04, C07, B01 (E03 optional) |
| §8.2–8.3 claims, bad events, nativeState, terminal law | R00, I05, I06, S05 |
| §8.4 front-end rows | R02, R06, R08, I07 |
| §8.4 γ / fold / switch / terminal rows | C03, C04, C05, C06 |
| §8.5 ledger | P05, V02, V03 |
| §8.6 named target | G06, S02–S04, S06 |
| §10 ZK | M01–M05, M07, M08 (M00/M06 integrated) |
| §10.2 simulator algorithm cost | B01 (E03 optional) |
| §11 completeness | P02–P04, S01 |
| §12 costs | E00, B01 (E01/E02 optional) |
| §13 profiles | V04 |
| §17 delta list | B00 → B02 |
| capstone | H00 (generic), H01–H03 |

---

## 17. Theorem-to-implementation delta list (initial, for B00; `rust/bizook` = crate `bizook3`)

**Scope of this list.** E00 §8 (D1–D23) is the more detailed, independently written list. B00 should start from
E00 §8 and use this table as a cross-check. The two agree in substance. The numbering differs.

**What bizook3 shares with `B[Σ]`:**
- the full-mask level-0 mechanism (`u = r + λW`, never sent; one aggregate scalar before the line challenge);
- unpadded intermediate commitments;
- compressed degree-2 column folds, top bit first, with `c1 = run + c2`;
- `ζ`-batched code-switch consistency;
- the LCH14 novel basis on an affine domain;
- unique decoding.

**What must change before its numbers can support the theorem:**
- the relation and front end: R1CS zero-check, mask, gadget (E00 D1, D3);
- the pad layout (E00 D6) and the schedule, from a fixed linear terminal to a growing `S` (E00 D11);
- power-of-two column dimensions for the verifier shortcut (E00 D8, D15);
- the field-representation correspondence (E00 D18);
- the radius, query rule and summed-error convention (E00 D9, D10);
- the round correspondence (E00 D14);
- in addition, the compiled layer and API, which are outside the theorem (E00 D4, D16, D17, D19).

**No `bizook3` measurement applies to B0 or to `B[Σ]`.** The DESIGN.md figures (commit 20–22 ms, prove 4.1–4.3 ms,
verify 1.8–1.9 ms, 151,876 bytes) are withheld until B00/B02 establish correspondence or the implementation is
adapted.

| G03 id | E00 §8 id | aspect | bizook3 (DESIGN.md / protocol.rs) | spec `B[Σ]` | resolution owner |
|---|---|---|---|---|---|
| G-1 | D1 | relation | `⟨a,w⟩ = b` + product triples + GF(2^16) membership on a committed vector | general square R1CS `Sat` with public inputs; zero-check sumcheck | B00: implement the front end, or restrict claims |
| G-2 | D3 | products | `µ_j`-batched squarings + per-triple `(ρ_k, π_k)` inside `W` | one gadget `(ρ1,ρ2,π,σ)` in a separate `W2` after α | B00 |
| G-3 | D3 | sumcheck front end | none (no τ/ε/α rounds, no suffix mask) | masked cubic sumcheck, `3ℓ+1` mask coins | implementation work |
| G-4 | D5 | first commitment | 8 witness + 8 random mask columns in **one** tree before any challenge | `W1` (`m0` columns, round 1); blinder `G1` as a separate oracle at round ℓ+5 | B00; layout open (Q5); both are IOP-sound with identical formulas |
| G-5 | D6 | pads | high pads at aligned index `L0` (multiple of 256), `P0 = t+8`, msg-first | pad-first `κ0 ≥ t0` per column (`L = 0` aligned block) | B00 |
| G-6 | D7 | domain | `x_i = 2^64 + i` (offset bit 64; integer bits as `β_j = x^j`) | `β_d + span(β_0..β_{d−1})`; any `𝔽_2`-basis `β`; offset `β_d` | B00 (instantiate `β_j = x^j`, offset rule) |
| G-7 | D18 | field representation | GF(2^128) mod `x^128+x^7+x^2+x+1`, polynomial basis | abstract `F`; corollary `GaloisField 2 128` | B02: field isomorphism / representation lemma |
| G-8 | D5 | mask challenge and order | `c_r = ⟨ā, r⟩`, then `λ`, `u = r + λW` | `µ'`, then `γ`, `u1 = g1+γf1` | naming/order; B00 |
| G-9 | D11 | code-switching schedule | fixed `S=2`: fold 2^3 (8 cols), re-lay as 16 cols, fold 2^4, terminal `L1 ≈ N/128` in the clear (linear) | general `Σ`; `Σ_E` stops at ≤ 512; bizook3 ≈ `Σ = (μ0=3; μ1=4)` with a linear terminal | B00: adopt `Σ_E`, or record that bizook3 is a non-succinct instance |
| G-10 | D13 | fold convention | top bit first; `c1 = run + c2`; `v_lo + g(v_lo+v_hi)` | same (§5.4) | none |
| G-11 | D12 | query batching | one `ζ_q` per query, kernel via transposed transform | same (independent `ζ`) | none |
| G-12 | D9, D10 | query count / radius | `t = ⌈SEC/−log2((1+ρ)/2)⌉ + 1`, `SEC=110`, max-per-round convention, `f64` | relUDR `δ`, exact rational `(1−δ)^t`, **sum** of per-round κ for `BoundsValid` | B00/V04 |
| G-13 | D10 | proximity bound source | BCIKS20 UDR `n/q`, "quoted from memory" | audited ArkLib `rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq`; z-lean Z6 | none for the theorem; B00 notes it |
| G-14 | D4 | sampling | indices from SHA-256 transcript | uniform `Rand`, with replacement | compiled layer (out of scope) |
| G-15 | D16 | compilation | Merkle (SHA-256, caps), Fiat–Shamir, DRBG | ideal IOP only | separate compiler task; never claimed |
| G-16 | (D10 note) | knowledge soundness | not proved ("outside this accounting") | RBR KS with named `E_B` | none |
| G-17 | D19 | API | one opening per commitment | single-session IOP | none |

E00 §8 items with no G03 row (B00 adopts them from E00):
- D2, commit before the statement is known;
- D8, rates, lengths and powers of two;
- D14, round correspondence;
- D15, verifier work as implemented;
- D17, statement bound only by a hash;
- D19, the DRBG part (G-17 covers only the one-opening flag);
- D20, GF(2^16) membership chains;
- D21, parameter bounds;
- D22, measurements and their scope;
- D23, the older ZK01/ZK02 kernel.

**B00 should start from E00 §8's numbering.** The `G-` ids here exist only for cross-reference.

---

## 18. Validation evidence (all [COMP]: regression on toy fields, not proofs)

Commands (from the repo root):
```
python3 -I evidence/G03/checks/g03_spec_check.py   # B0 instance:  ALL CHECKS PASSED (15)   ~7 s
python3 -I evidence/G03/checks/g03_rcs_check.py    # B[Sigma]:     ALL CHECKS PASSED (8)    ~8 s
python3 -I evidence/G03/checks/g03_params.py       # profiles M/T/E/E'zp/E' (E' proposed), Adm, ledgers: ALL PASSED
```

**B0 instance** (`g03_spec_check.out`; GF(2^8) and GF(2^4)):
- C1 completeness (96/96);
- I1–I7 identities, including the soundness-direction identities for arbitrary decoded data;
- Q1 read counts;
- K1/K2 code facts;
- Z1 exact view laws (8 challenge patterns, `κ>t`, `0∈L`);
- N1–N7 leakage controls;
- S1 two-code γ inclusion (600 families, 0 violations);
- S2 query-round inclusion (9,368 cases).

**`B[Σ]`** (`g03_rcs_check.out`):
- **R0** `B[Σ₀]` reproduces the B0 class bit for bit.
- **R1** completeness 40/40, five schedules, including zero-padded reshape.
- **R2** the §12 length, read and round formulas.
- **R3** exact complete-view laws `real(w1) = real(w2) = sim` for three schedules × three patterns.
- **R4** reading all of `O_1` keeps the laws equal, while an extra `W1` row breaks them.
- **R5** fold-round inclusion (GF(16), interleaved RS, 500 families × 16 θ, 0 violations).
- **R6** switch-round inclusion and bound: exhaustive over `(Q, ζ)` for 144 false prefixes, 0 violations; worst
  observed 0.121 against the bound 0.625.
- **R7** (peer F5) the §12.4 factored kernel equals the dense kernel at every stage and at the terminal, under exact
  E-pow2, for three schedules × four patterns (12/12). This includes the top-bit-first index convention.

What these checks **are not**: proofs for general fields, dimensions or schedules. The exact-law checks enumerate
all `(ρ1,ρ2)` but only after verifying, at random points, that the view is affine in the other coins. The
soundness checks sample word families and do not cover all words.

---

## 19. Outstanding choices and obstructions for the technical lead (none decided here)

### 19.1 Mathematical items (precise statements, current derivation status)

**T1 — code-switching soundness, unique decoding, batched checks** (E00 U-E3; handoff 7.1). The claims (§8.2):
- `D_{s,j} :≡ Ok2 ∧ ∃v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ Σ_b⟨v_b, k^{(s,j)}_b⟩ = run_{s,j}`;
- `C_γ` as stated.

Each item below is prefix-fixed: every object other than the fresh challenge is fixed before that challenge.

- **T1a (γ, two codes, one aggregate).**
  - *Claim:* `¬C_η ⇒ {γ : C_γ} ⊆ MCA_0(γ) ∪ MCA_2(γ) ∪ Root`, with `|Root| ≤ 1`.
  - *Derivation:* §8.4. Without an MCA event, the witnessing agreement sets give correlated agreement. Unique
    decoding gives `v_i = dec(G_i) + γ·D_i`. `¬C_η` makes the γ-polynomial
    `γ(⟨D,σ⟩+µ) + (⟨dec G,σ⟩ + µ')` nonzero of degree 1.
  - *Status:* [PAPER] + [COMP] S1 and the analyst's "N6". No library theorem covers two codes feeding one
    aggregate. ArkLib `ToyProblem.gamma_transition_prob_le` is single-code, and its round game uses
    `chooseRelaxedWitness`, which is inadmissible as a Review extractor.
- **T1b (fold round `(s,j)`).**
  - *Claim:* `¬D_{s,j−1} ⇒ {θ : D_{s,j}(θ)} ⊆ MCA(lo, lo+hi; θ) ∪ {θ : ĥ(θ) = h*(θ)}`, where `ĥ ≠ h*` both have
    degree ≤ 2.
  - *Derivation:*
    - If `dec(O^{(j−1)}) = none` and no MCA event occurs at θ, the agreement set `T` of `O^{(j)}` makes
      `lo|T, (lo+hi)|T` codeword restrictions. Then `O^{(j−1)}|T ∈ C^{m'}|T` with `|T| ≥ (1−δ)n`, which contradicts
      `none`.
    - If `dec(O^{(j−1)}) = v`, then `dec(O^{(j)}) = fold_θ(v)` for every θ (shared agreement set).
      `¬D_{s,j−1}` gives `Σ⟨v_b,k_b⟩ ≠ run`, hence `ĥ(0)+ĥ(1) = run ≠ h*(0)+h*(1)`, and `D_{s,j}(θ) ⇔ ĥ(θ) = h*(θ)`.
  - *Bound:* `ε_mca(C_s^{⋈m'/2}, δ_s) + 2/|F|`.
  - *Status:* [PAPER] + [COMP] R5. No library statement; the MCA input depends on T2.
- **T1c (switch `s → s+1`, ζ-batched).**
  - *Claim:* `¬D_{s,μ_s} ⇒ Pr_{Q,ζ}[D_{s+1,0}] ≤ (1−δ_s)^{t_s} + 1/|F|`.
  - *Derivation:* Let `v'' := flat(dec O_{s+1})[0..K_s)`; if it is `none`, the claim is false. Let
    `r_q := ⟨v'',Bas_s(Q_q)⟩ + F_s[Q_q]` and `k_res := ⟨v'',k'⟩ + run`. Then
    `D_{s+1,0} ⇔ k_res + Σ_q ζ_q r_q = 0`.
    - If `F_s` is far, or `v'' ≠ dec(F_s)`, then `agree(Enc_s v'', F_s) ≤ (1−δ_s)n_s` (using `2δn ≤ dist`). So
      `Pr_Q[∀q, r_q = 0] ≤ (1−δ_s)^{t_s}`, with independent uniform positions with replacement.
    - If `v'' = dec(F_s)`, then `k_res ≠ 0`.
    - In every case, if some `r_q ≠ 0`, `Pr_ζ[…] ≤ 1/|F|` (a nonzero affine form; `ζ` is uniform and independent of
      `Q` in the product challenge).
  - *Status:* [PAPER] + [COMP] R6. A new lemma; ArkLib `spotcheck_round_game_bound` is a pattern only.
- **T1d (terminal).**
  - *Claim:* `¬D_{S−1,μ} ⇒ Pr[accept] ≤ max((1−δ_{S−1})^{t_{S−1}}, (1−δ2)^{t2})`.
  - *Derivation:* the same case split, with `v^{(S)}` sent in the clear and the `Ok2` branch on `S2`.
  - *Status:* [PAPER]; [COMP] only for its B0 analogue S2.
- **T1e (composition into Review KS).** `nativeState` with `bad_0 = C_1` and `bad_j = ¬C_j ∧ C_{j+1}`. The terminal
  law follows by induction because the last claim is `decision`. The lift is I01 `knowledgeSound_of_fiber`, through
  G04 F3.
  - *Status:* generic skeleton [EST] (G04 scratch Lean, std axioms); instantiation [PAPER].

**T2 — interleaved proximity factor** (E00 U-E4; handoff 7.2).

*Proposed source:* ArkLib 51a35e41 [EST], types and axioms per G01 A27 and the G03_soundness audit:
- `ProximityGap.mcaError_interleaved_eq (C : ModuleCode ι F A) (t) (δ) : 0 < t → mcaError (AffineLineGenerator F) (C ^⋈ Fin t) δ = mcaError (AffineLineGenerator F) C δ`;
- `ProximityGap.rs_mcaError_le_of_le_relUDR : 0 < δ → δ ≤ Code.relativeUniqueDecodingRadius (RS.code domain deg) → mcaError (AffineLineGenerator F) (RS.code domain deg) δ ≤ |ι|/|F|`.

Together they would give `ε_mca(C^{⋈m}, δ) ≤ n/|F|`, **with no column factor**.

**Not yet shown** (each is a precise bridge obligation, not a known obstruction):
- (i) ArkLib's `CoreDefinitions.mcaError` event, unfolded, equals or upper-bounds the event used in T1a/T1b:
  `∃T, |T| ≥ n(1−δ) ∧ combo ∈ C^m|T ∧ (u0 ∉ C^m|T ∨ u1 ∉ C^m|T)`. That includes its closeness convention (strict
  versus non-strict; `ℝ≥0` δ versus our `ℚ` δ) and its sup over word pairs.
- (ii) The novel-basis code image equals ArkLib `ReedSolomon.code domain K` for `domain : Fin n ↪ F` (C01).
- (iii) The rational transfer from `ENNReal` via I00, with `SampleableType F` from I00 `ofFintype`.
- (iv) `Code.relativeUniqueDecodingRadius (RS) = (n−K)/(2n)` (ArkLib `ReedSolomon.dist_eq`; mind truncated
  subtraction).

If (i) fails, the fallback is z-lean `MCA_unique_decoding_bound` per column, plus a **new** interleaving lemma (the
row-wise argument of rust `DESIGN.md`, unpublished). z-lean has no interleaved MCA theorem. The generic alternative
(Zook Lemma 3.15, factor `#columns`) would multiply the MCA terms by `m_s`. That is a ledger change, still admissible
for the §13 profiles only after recomputation.

**T3 — joint HVZK through the entire recursive transcript** (handoff 7.3).

*Claim:* for every satisfying `w` and fixed `ρ`, `ReadView_ρ(w, coins) = Φ_Σ(x, ρ, Y)`, where:
- `Y := (T_sc, (T,U), W1|rows(set Q0), W2|set S2, u1, u2)`;
- `Φ_Σ` is witness-free;
- `Y` is uniform on `F^{3ℓ+1} × F^2 × F^{m0·|set Q0|} × F^{|set S2|} × F^{m0K0} × F^{K2}`.

*Derivation:*
- (a) **Every post-γ read cell at every level is a deterministic function of `(u1, u2, ρ)` and public data:**
  - fold messages are `Σ⟨u_i,k_i⟩` with `u` the folds of `u1` and `k` public;
  - `O_s` rows are encodings of reshaped folds of `u1`;
  - the terminal is a fold of `u1`;
  - `G1` rows are `Enc(u1)[x] + γW1[x]`;
  - `µ' = ⟨u,σ⟩ + γµ` uses the completeness identity, hence `Sat`;
  - the `W2`/`G2` cells follow likewise.

  So **accumulated openings across levels and all their correlations are carried by the single function `Φ_Σ` of
  one uniform vector `Y`**. No per-level privacy argument is used, and none would suffice.
- (b) The only witness-dependent openings are level-0 rows of `W1` (pads per column, `≤ κ0` distinct rows, columns
  independent) and `W2` cells (`≤ κ2`).
- (c) The coin map `(masks, ρ1ρ2, p1, p2, g1, g2) ↦ Y` is block-triangular, with surjective additive diagonal blocks:
  - `observe` (challenge-free bijection, [EST] `Bizook.Mask.Proofs.observation_bijective`);
  - identity on `(ρ1, ρ2)`;
  - `PadMap_{rows}` per column (surjective at `≤ κ0` distinct points, [EST] `prefix_evaluation_surjective`);
  - `PadMap_{S2}`;
  - identity on `g1`, `g2`.

  Each shift depends only on earlier blocks and on `(w, ρ)`. Iterating [EST] `M00.prob_joint_mask` (hypotheses: an
  additive `f : A →+ B` with `Surjective f`, a fixed `source : B`, an arbitrary `shift : A → C`, events `B × C → Bool`)
  five times, then [EST] `M00.prob_product` over `ρ`, gives the equality of laws. [EST] `M06.prob_view_run_eq` (with
  stagewise equality, ε = 0, on positive-mass prefixes) is an alternative composition route.

*Status:* [PAPER] + [COMP] (Z1 for B0; R3 for three recursive schedules; R4 shows that unpadded `O_s` may be read
arbitrarily). I found no gap.

What remains for proof is the precise definitional fact (a), which is the M05 "A5′" obligation, and the n-block
iteration (A6). The one caveat to verify in Lean is that the Query answers depend on `W1` only through **distinct**
read rows. This holds by the contract's `QueryAnswers` semantics (one entry per cell).

**T4 — extractor access through recursion** (handoff 7.4).
- `E_B` reads only `Π_1` (the `W1` columns) and no challenges.
- Intermediate oracles `O_s` and `W2`/`G1`/`G2` are decoded **only inside the analysis claims**, as the dossier
  allows.
- Knowledge comes from `W1` alone. The recursion contributes soundness transitions only (T1).
- The Review empty-state law is met because round 1 pays for extraction: `bad_0 = C_1` under `¬Valid` gives
  `res̃ ≠ 0`.
- *Open:* the explicit decoder (§8.1, BW/Gao per column + common-agreement check + inverse LCH14) agreeing exactly with
  the analysis `dec` (E00 MC-1). [PAPER] only. Decoder exponent: E00 D-4.

**T5 — profile and radius consistency** (handoff 7.5).
- Profile M uses `δ = 6/25` (both routes). Profiles E/E′ and E00 use relUDR `δ = ⌊(n−K)/2⌋/n`. The analyst's B0
  tables use route U (relUDR) and route Z.
- All share the §8.5 term structure. Differences:
  - this SPEC's MCA term is `n/|F|` for both routes, while z-lean is tighter;
  - E00 union-bounds the terminal, while this SPEC uses `max`;
  - E00 counts `(n0+n2+2)/|F|` at the line, while this SPEC counts `(1+n0+n2)/|F|`.

  None changes a profile verdict (`g03_params` PART E, E00 Part C).

### 19.2 Choices proposed here (decision belongs to the lead and coordinator)
- **Q1** ε, λ, η ∈ `F`, versus PLAN's `F^×`. Proposed: `F`. The analyst agrees that `F^×` is optional.
- **Q2** Radius family: relUDR (needed for T2's ArkLib route), versus `3δn < d` (z-lean, `m = 1` only).
- **Q3** Pad-first aligned block (`L = 0`), versus message-first with zero padding to `2^r ≥ κ`. Pad-first is
  [COMP]-checked; message-first leaks at `0∈L` (N7).
- **Q4** Schedule `Σ_E` (`μ0 = μ_s = 4`, `T_max = 512`), with exact E-pow2 (Profile E′) for FC-7, as the default
  efficient member, or another member.
- **Q5** Mask layout: separate `G1` at round ℓ+5 (B0 order; this SPEC), versus E00's full mask inside `Π_1` (`ω`
  layout, closer to Rust). Formulas and bounds are identical.
- **E00 D-1…D-5** (not decided here):
  - D-1 B0 classification: this SPEC agrees it is base case/reference.
  - D-2 full-mask versus small-mask levels. **Open, user-level.** `B[Σ]` here is full-mask, with about 2× ZK
    overhead (peer F1). Small-mask would need G02 A9/A10, `κ_s ≥ t_s` at every level, a masked terminal and a new
    joint-privacy argument; that is unresolved (E00 U-E2).
  - D-3 thresholds.
  - D-4 decoder exponent.
  - D-5 sparse index as model data versus setup.
- **Unique decoding only** (peer F2): per-level query counts `t ≈ 123–151` follow from the unique-decoding radius.
  No Zook (list-decoding) query counts may be suggested for `B[Σ]`.
- **G03_soundness G-1…G-5:** γ domain `F` (this SPEC: `F`); `F` versus `F^×`; two-code aggregate (this SPEC: per-code
  MCA + one root, T1a) versus a single-domain redesign; budget bar; route Z versus U (Q2).

### 19.3 Proof obligations (producer tasks), assuming the lead adopts the family
- **O1** (C00/F04): independence of `β` ⇒ `W_j(β_j) ≠ 0`.
- **O2** (C03): T2 bridges (i)–(iv).
- **O3** (C05/C06): T1a–T1d as lemmas.
- **O4** (M01/R03): A1/A2.
- **O5** (R05/R06): compressed cubic and quadratic rounds for arbitrary messages.
- **O6** (R07/R08): I4/I5 and the nonzero-polynomial bounds.
- **O7** (C08/M05): per-column pad privacy with read-union, A5′ (T3a), A6.
- **O8** (E00/B01): costs of §12, including the non-holographic `V_in`.
- **O9**: provenance (Zook Nov-16 is unread; no Zook theorem is imported).
- **O10**: the `Prover` co-import plan.
- **O11** (G05/I02/F07): Lean encodings.
- **O12** (V04): profile numerics.
- **O13** (B01/C07): decoder agreement (MC-1).
- **O14** (B00/B02): delta list.

### 19.4 Peer outputs (read at the time of writing; discrepancies only)
- `evidence/G03_soundness/ANALYSIS.md`: consistent for B0. Its recursive §6 sketches a small-mask variant (degree-2
  suffix masks in fold sumchecks). `B[Σ]` here is full-mask and needs none (E00 D-2).
- `evidence/E00/E00.md`: consistent structure and formulas (§12.5). Layout difference Q5.
- `evidence/G03_review_v2/REVIEW.md` (peer session bizook-6b; reviewed SPEC sha `0d9f15ab…`). It found no
  soundness or privacy flaw. It re-derived T1 (fold, switch, terminal, γ), T2 (no column factor; same two ArkLib
  statements), T3 (joint HVZK by one change of variables) and T4. These are **review evidence, not proofs**, so this
  SPEC keeps those items labeled [PAPER]/[PROP].
  - The peer's switch-round case 2 bounds agreement by `(K−1) + δn ≤ (1−δ)n`. §8.4 states the same, using
    `n − dist + δn`.
  - Findings F4–F9 are applied in this revision: the single proposed profile E′, with E′ made exact; R7; the
    GF(2^128) range; the v1 archive and pinned hash; the references; the delta-list mapping.
  - F1 (D-2) is kept open. F2 and F3 are recorded.
- `evidence/E00_review/`, `evidence/G03_privacy/`, `evidence/G03_recursive_soundness/`: not present at the time of
  writing. `evidence/G03_proximity/`: directories only, no findings.

---

## 20. Completion template

**Task ID and status:** G03 — **needs-resolution.**
- `SPEC.md` v2 documents one family `B[Σ]` ([PROP]) with B0 as the labeled base case/reference `Σ₀`.
- It covers every stage relation, retained oracle, encoding, fold, fresh randomness, challenge order, opening set,
  pad budget and terminal test; explicit prover, verifier, extractor and simulator algorithms with permitted inputs;
  cost formulas; profiles; and an initial delta list.
- Every item carries an evidence class (§0.1).
- The open construction mathematics (§19.1 T1–T5) and the choices (§19.2) are handed to the technical lead. None is
  decided here.
- A B0-only or linear-terminal specification does not close the efficient-protocol gate.

**Files changed (evidence only):**
- `evidence/G03/SPEC.md`;
- `evidence/G03/SPEC_v1_archived.md` (verbatim v1, sha `ebbca64c…`, the revision E00 read);
- `evidence/G03/SHA256SUMS`;
- `evidence/G03/checks/{g03_spec_check.py,.out, g03_rcs_check.py,.out, g03_params.py,.out}`.

No `.lean`, `tasks.json`, lakefile, manifest, `Review/`, target, `.lake/packages`, `rust/` or other worker's file was
edited.

**Exact theorem names/types:** none; this is a design gate. Proposed typed targets are in §8.4, §8.6, §10.3, §15 and
§19.1.

**Reused (cited, [EST]):**
- ArkLib 51a35e41 `Spartan.Algebra.*`, `ProximityGap.{rs_mcaError_le_of_le_relUDR, mcaError_interleaved_eq}`;
- z-lean d6202f1f `LinearCodes.{MCA_unique_decoding_bound, Generator.affineLine_IsMDS}`;
- Mathlib `MvPolynomial.schwartz_zippel_totalDegree`;
- integrated F02/F03/I00/I01/M00/M06;
- local `MaskAlgebra`, `Mask.Proofs*`, `NovelBasis*`, `NovelPadQueries`, `InterleavedDistance`;
- G04 scratch `nativeState`, `knowledgeSound_of_firstMessage_badEvents`.

**Proof outline ([PAPER]):**
- Completeness: §11.
- Knowledge soundness: the claim chain plus prefix-fixed transitions (root counts, MCA, spot checks, ζ-forms), the
  induction terminal law, and `E_B` decoding `Π_1`.
- HVZK: a single block-triangular change of variables. Everything after γ, across all levels, is a function of
  uniform `(u1, u2)`.

**Validation ([COMP]):** §18, 15/15, 8/8 and profiles pass. **Axioms:** N/A (no Lean).

**Remaining assumptions:** T1–T5 and Q1–Q5, E00 D-1…D-5, G-1…G-5 (lead/coordinator); O1–O14 (producers in §19.3).

**Discrepancies:**
- B0's message-first high-pad layout leaks at `0 ∈ L` (N7).
- `F^×` challenges are unnecessary.
- bizook3 is a different relation, front end and schedule. Its numbers do not transfer (§17, E00 §8 D1–D23).
- A fixed two-stage schedule keeps a linear terminal (E00 Part S).

**Delivered SPEC.md sha256** (peer F7): pinned in `evidence/G03/SHA256SUMS`, written after the last edit together with
the hashes of the archived v1 and the check files, and in the session's final report. A file cannot contain its own
hash.

**Peer review (`evidence/G03_review_v2`).**
- F4 applied: one proposed profile E′, now with exact E-pow2.
- F5 applied: R7.
- F6 applied: the range is in the §13 corollary statement.
- F7 applied: v1 archived, hashes pinned.
- F8 applied: dangling references fixed.
- F9 applied: `G-` ids mapped to E00 §8.
- F1/D-2 is left open. F2 and F3 are recorded.

---

## 21. Superseded by this version
- v1's "frozen B0 as the construction". B0 is now the `Σ₀` base case/reference.
- v1 §16 O8 "succinctness out of scope". Replaced by the recursive terminal (§5.2, §7, §8.2–8.4, §10, §12).
- v1 A-radius `3δn < d`. It is now proposal Q2: relUDR, with `3δn < d` as the z-lean-compatible subfamily.
- v1 MCA ledger term per code `n_i/|F|`: kept, and extended to interleaved codes (T2).
- v1's S2 placement for B0 is unchanged. For `S ≥ 2`, `S2` moves to the terminal challenge.
- Earlier v2 revisions: "Profile E′" with a zero-padded level-0 reshape is now **E′zp** (superseded). The proposed
  E′ uses exact E-pow2.
- v1 text is archived verbatim in `evidence/G03/SPEC_v1_archived.md` (peer F7).
