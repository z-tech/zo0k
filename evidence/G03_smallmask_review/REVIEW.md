# Independent review of the small-mask design `B^sm[Σ]` (evidence/G03_smallmask/DESIGN.md)

Reviewer: independent session, 2026-11-19. Written only under `evidence/G03_smallmask_review/`. Nothing else was
edited: no DESIGN, SPEC, `tasks.json`, Lean source of the repo, lakefile or manifest. Lean was run only with
`lake env lean` on scratch files in this directory (existing oleans, nothing rebuilt).

## 0. Verdict: ACCEPT WITH CORRECTIONS

I attacked the design and found **no privacy leak, no soundness gap and no obstruction**. The three load-bearing
mathematical claims hold:

1. **Joint perfect HVZK through the whole recursive transcript** (DESIGN §3).
   - Re-derived by hand: the coin order front masks, `(ρ1,ρ2)`, `p_0, M_0, …, p_{S−1}, M_{S−1}`, `p2`, `g_a`, `g2`
     gives a block-triangular map with surjective diagonal blocks.
   - Confirmed by **exact laws** of the complete view (front end included) in 310 cases on GF(16)/GF(64).
   - 13 negative controls leak, in both layouts; the positive controls stay equal.
2. **Dropping the per-stage `µ̃`/`ε` is sound**, also for malicious committed mask cells. The fold mask sums to
   zero over the cube for every coin value. This is **machine-checked in Lean for every `μ ≥ 1`** over any
   char-2 commutative ring, standard axioms only.
3. **The soundness chain is complete.** The moved `γ` round is justified by N6 on `(G_a, folded O_{S−1})` and
   `(G2, W2)`. It needs only width-1 correlated agreement, so no interleaving bridge. Every per-round bound was
   checked exhaustively against adversarial messages, and **each bound is attained** by an explicit adversary.

**Costs.** The DESIGN's headline numbers are confirmed by exact-rational recomputation at `N = 2^20`: 7,230 reads
(DESIGN: "about 7,200") and 8,949,760 oracle cells (DESIGN: "about 8,950,000"). D-3 is met at
`N = 2^16/2^20/2^24` under the interleaving factor 1, **and also under a per-column factor**.

**Per area:**
- **Privacy:** ACCEPT.
- **Soundness:** ACCEPT. This agrees with the independent `SOUNDNESS_SMALLMASK.md` (§6a).
- **Layout and costs:** ACCEPT WITH CORRECTIONS (C2, C3, C7).
- **SPEC v3:** three blocks need correction and one block carries a recommendation (§6b).

**Corrections (exact list in §6).** The substantive one is **C3**: the DESIGN's default pad-first "flat" layout
**fails E00 FC-7**, because proof-dependent verifier work grows like `N`. The exact-reshape + dense-pad layout
that §5 only sketches must become part of the construction. I made it precise and tested it. It keeps the same
cell counts and makes `V_pf` independent of `N`, but it makes the affine domain offset privacy-load-bearing at
levels ≥ 1. The other corrections are a wrong round-count remark, a mislabeled cost table, wording, and statements
the SPEC must make explicit.

---

## 1. Inputs (sha256)

| object | sha256 |
|---|---|
| `evidence/G03_smallmask/DESIGN.md` (reviewed; unchanged during review) | `4554fca1bcf46817dd4a529d5086b93d95f513f2d245b1bb8c2f61b9349cd21a` |
| `evidence/G03_smallmask/scripts/smallmask_check.py` / `.out` (re-run: byte-identical output) | `07cabfa3…9fed` / `f909773e…b465` |
| SPEC v2, base of the DESIGN delta (now `evidence/G03/SPEC_v2_archived.md`) | `d3c0301d885cd974a634d2954cc1ca85f5e2734f2f04078848d6fd07a2e2a184` |
| `evidence/G03/SPEC.md` = **SPEC v3**, which appeared during this review and integrates the DESIGN. First seen as `d93f365f…`, re-revised during the review. Not reviewed in full; mapped in §4.6, §7 and §6b. | `97799b74851df6798668242d58e3353d6cebde93b8a180cdb056779b144f975a` (at writing) |
| `evidence/HANDOFF_TECH_LEAD.md` (first read `6e22b8bb…`; addenda §20–§22 appeared later) | `dc20d131…3a45` |
| `G03_privacy/PRIVACY.md`, `G03_recursive_soundness/SOUNDNESS.md`, `G03_proximity/PROXIMITY.md` | `3d668d38…`, `db5d4a77…`, `63bb1519…` |
| `G02/PLAN.md`, `G02_review/REVIEW.md`, `G03_decisions/DECISIONS.md`, `E00/E00.md` (v2) | `487ba059…`, `d1c13c60…`, `e6bb0c4f…`, `cdfb6cba…` |
| `G03_recursive_soundness/ChainLaw.lean` | `afd19558…50b9` |
| `G03_recursive_soundness/SOUNDNESS_SMALLMASK.md` (appeared during this review; cross-reference only, **not used**) | `0e052af3…0886` |

All my scripts were written from scratch for this review. They share no code with the author's script, the
privacy worker's model or `g03_params.py`. My field moduli, novel-basis `β` (random, seeded) and instances differ
from all of them.

---

## 2. (1) Joint privacy through the whole recursive transcript

### 2.1 Re-derivation (paper)

Fix `(x, w)` with `Sat` and the whole challenge sequence `ρ`, with any values, zeros and repeats included.

**Coins and core vector.** Coins `c = (front masks, (ρ1,ρ2), p_0, M_0, …, p_{S−1}, M_{S−1}, p2, g_a, g2)`.
`Y = (T_sc, (T,U), rows of O_s at set Q_s, (c0,c2)_{s,1..μ_s}` for each `s`, `W2|set S2, u_a, u2)`.

**Block triangularity.** I checked each claimed dependency against the honest algorithms:

| `Y` block | diagonal map on its own coins | shift depends on | why no later coin enters |
|---|---|---|---|
| `T_sc` | `observe` (bijective, challenge-free; A1/A2) | `w` | — |
| `(T,U)` | identity on `(ρ1,ρ2)` | `w` | — |
| rows of `O_s` at `set Q_s` | per-column pad map, onto when `‖set Q_s‖ ≤ κ_s` (PAD(s)) | `v^{(s)}`, i.e. `w`, front masks, `p_{<s}` | `O_s` contains no mask cell; `v^{(s)}` is a fold of `F^{(s−1)}` |
| `(c0,c2)_{s,·}` | SM3 matrix (bijective, challenge-independent) | the `⟨F_X,k_X⟩` partial sums of the non-pad cells (`p_{<s}`, `w`, front masks) | **the kernel is zero on the fresh pads of `O_s`**, so `p_s` does not enter; `c` enters only `c1` (not sent) |
| `W2|set S2` | pad map of `p2` | `(ρ1,ρ2)` (nonlinearly, via `π = ρ1ρ2`), `w` (via `σ = ρ1b+ρ2a`), all `M_s` | `W2` holds no pad of any `O_s` and no blinder |
| `u_a`, `u2` | identity on `g_a`, `g2` | `v^{(S)}`, `f2` | — |

**Every other read cell is `Ψ(x, ρ, Y)`.**
- `µ' = ⟨u_a,k'⟩ + ⟨u2,σ2⟩ + γ·run`, using the completeness identity `⟨v^{(S)},k'⟩ + ⟨f2,σ2⟩ = run` (needs `Sat`).
- `G_a[q] = Enc(u_a)[q] + γ·z_q`, where `z_q` is the eqw-fold of the read row `q` of `O_{S−1}`.
- `G2[x] = Enc_2(u2)[x] + γ·W2[x]`.

L-TRI then gives the theorem exactly as DESIGN §3 states it.

**The specific questions.**
- **Per-level budget, no accumulation.** `p_s` is exposed directly only through the rows of `O_s` at `Q_s`. Its
  images then travel inside `v^{(s+1)}` and appear in three places:
  - in `O_{s+1}`'s rows, absorbed by `p_{s+1}`;
  - in stage `s+1`'s fold messages, absorbed by `M_{s+1}`;
  - in `u_a`, absorbed by `g_a`.

  So `‖set Q_s‖ ≤ κ_s` per level suffices and nothing accumulates across levels. Each oracle is read at exactly
  one level.
- **Repeated positions** only reduce `‖set Q_s‖`.
- **Zero, one and binary challenges.** No diagonal map depends on a field challenge. SM3 is constant, PAD(s)
  concerns distinct points, and translations stay bijective at `γ = 0`. So `θ ∈ {0,1}`, `ζ = 0`, `γ = 0`,
  `ε = 0`, `λ = 0` need no special case.
- **γ-free ordering.** The folds run on the raw `W1` with no `γ`-combination. Privacy then comes only from
  per-level pads and masks. That is why the order `p_s` before `M_s` before `p_{s+1}` matters, and it is respected.
- **Aux claim as a hidden constant.** `Σ_b c·θ_{<j}·Y·∏b = c·θ_{<j}·Y`, so `c` enters only the unsent `c1`.
  Revealing `c` leaks (controls N10, N11).
- **Terminal blinder.** `u_a, u2` are fresh translations. `µ'`, `G_a` and `G2` cells are functions of `Y`.
  Reading `G_a` outside `Q_{S−1}` leaks when `γ ≠ 0` (C1-type, control N7) and is harmless at `γ = 0` (P2).
- **Masks as `W2` message cells.** The same coins `M_s` appear bijectively in `(c0,c2)_s`, inside `W2` cells
  (absorbed by `p2`), inside `u2` (absorbed by `g2`), and only through public `σ2` coefficients elsewhere. An extra
  `W2` cell leaks (N9). Revealing `M_s(θ)` leaks (N12).
- **Malicious committed masks** are a soundness question, not an HVZK one (§3.2). For HVZK the masks are honest
  and uniform.

### 2.2 Exact-linear-algebra evidence (`scripts/sm_privacy_check.py` → `.out`: 49/49) [COMP, not proof]

**Method.** For fixed `ρ` the view is `A·c + b0 + ρ1b1 + ρ2b2 + ρ1ρ2b3`. Its law is the uniform mixture over
`(ρ1,ρ2) ∈ F²` of uniform laws on cosets of `Im A`. The simulator's view has the same shape in `(T,U)`. Laws are
equal **iff** the images and the coset multisets agree, so the check is decided exactly. Honest round polynomials
are computed by **brute-force hypercube sums**, not by the SM2/SM3 closed forms.

| part | result |
|---|---|
| A1–A5 | SM1 is the **zero form** for `μ = 1..6` (hence for every coin value). SM2 closed form, SM3 matrix and the hidden-constant-in-`c1` property hold at 16 challenge vectors (all-0, all-1, binary, random). The SM3 matrix equals the DESIGN §2 table. |
| A6, A7 | Contrasts. An unconstrained `s_1` sums to `s_1(1) ≠ 0`. Zook's sum-of-univariates fold mask has rank 3 < 8 in char 2 (G02 obstruction). |
| B1 | 9,588 completeness and verifier identities hold as affine forms. |
| C1 | **real(w1) = real(w2) = S^sm exactly on the complete view, 310 cases.** GF(16) and GF(64). Two layouts (DESIGN's pad-first, and the body-first FC-7 layout of §4.4). Schedules `S = 2, 3`; `μ` up to 3 (8 columns); `μ_s = 0` stages (first, middle, last); `κ > t`; `ℓ = 2, 3`; `W2` domain containing 0. Patterns: random, all-zero (all queries at row 0), repeated, `θ = 1`, `θ ∈ {0,1}`, `γ = 0`, `ε = 0`, `λ = 0`. |
| D1–D3 | `Y` is block-triangular in exactly the DESIGN order, with full-row-rank diagonal blocks. The SM3 diagonal block is identical across patterns (60 groups). **View = `Ψ(Y_real)`** as identities (Step 2). |
| E | **13 negative controls leak in both layouts:** no fold mask (stage 0 / last stage), `κ_0 = t_0−1`, `κ_{S−1} = t−1`, one extra `W1` row, one extra `O_1` row, extra `G_a` cell (`γ ≠ 0`), unblinded `u_a`, extra `W2` cell, `c` revealed (stage 0 / stage 1), `M_0(θ)` revealed, non-`Sat` witness. **Positive:** every fold `c1` revealed (P1); extra `G_a` cell at `γ = 0` (P2); one extra row at every level when `κ_s = t_s + 1` (P3: the budget is per level). |
| F1 | **Marginal versus joint** (the small-mask analogue of PRIVACY's extra-`G1`-row control). With one extra `O_1` row, each of the 11 per-string marginals is witness-independent, but the joint law is not. The smallest leaking set is the 4 strings `{O_1, W1, sc_1, sc_2}`. Per-level or per-string reasoning cannot certify this design; the joint triangular argument is needed and suffices. |

The author's check covered the back end only, with a fixed aux message. These checks include the real front end:
R1CS zero-check with cubic suffix masks, product gadget, batching.

### 2.3 Privacy findings (none is a leak)

- **P-a.** The DESIGN §3 table lists `c` as a shift of `(c0,c2)`. It is not one; `c` enters only `c1`. This is a
  harmless over-statement.
- **P-b.** For PAD(s) the DESIGN cites `highPadHom` "for pads at an aligned high index" without its extra
  hypotheses. Those hypotheses are a **nonvanishing factor** `basis(2^r L)(x) ≠ 0`, supplied on the affine domain
  `β_d + span(β_<d)` by `affine_highPad_uniform` (needs `d ≤ N`, `k ≤ N+1`, `κ ≤ 2^r`, normalizers O1).
  - On a linear domain the factor vanishes on `span(β_<a)`, and the pad map is **not surjective** there: control
    L1b, 40/40.
  - So with high pads the affine offset becomes privacy-load-bearing at levels ≥ 1. Pad-first needs no domain
    premise (L1c).
- **P-c.** The theorem's hypothesis list should also name two structural facts: the kernel is zero on fresh pads at
  every level, and `σ2` is initially zero on `p2` and on all mask cells. Both hold in the DESIGN and in my model.

---

## 3. (2) Soundness

### 3.1 The chain after removing `G1/g1/u1/γ`-before-recursion

The chain is `C_1 (τ) … C_η`, then:
- `D_{s,j}` after each `θ_{s,j}`;
- `D_{s+1,0}` after each switch `(Q_s, ζ_s)`;
- `C_γ` after `γ`;
- `decision` after `(Q_{S−1}, S2)`.

**Stage start.** `D_{0,0} ≡ C_η`, and in general `D_{s,0}` is the **unmasked** claim
`D2 ≠ none ∧ Close(Enc v, O_s) ∧ ⟨v,k⟩ + ⟨D2,σ2⟩ = run`. This is exactly
`Σ_b [M'(b) + c'·∏b] = c'` for **every** value of the decoded (possibly malicious) mask cells.
- **Lean-checked:** `G03SMR.stage_start_mask_plus_constant`, from `foldMask_cube_sum` (SM1) and
  `cube_sum_constant`, any `CommRing` with `CharP 2`, every `μ ≥ 1`; std axioms only.
- `prod_factor_eq` shows that the product-form definition is the textbook
  `M(X) = tail + Σ_j s_j(X_j)∏_{l>j}X_l`.

**Is dropping `ε` sound? Yes.** With an unconstrained `s_1` and no `µ̃`/`ε`, a prover with a false claim commits
`s_1(1)` equal to the gap and passes the fold round for **every** `θ`. The masked claim is then not equivalent to
the unmasked one: control S2 gives 16/16 values of `θ` in 20/20 prefixes, and Lean `unconstrained_cube_sum` shows
the cube sum is `a0 + b0`. The constraint `s_1(1) = 0` is exactly what makes the stage-start claim
mask-independent. The front end's own `µ̃`/`ε` are kept, correctly.

**`W2` before the first fold challenge: is there an adaptivity gap? No.**
- The masks are fixed at round `ℓ+3`, long before any `θ`.
- `c' = ⟨D2,σ2⟩` is fixed by the prefix at every stage, because `σ2` depends only on earlier challenges.
- `u2` now comes after `γ`. The fold claims therefore use `D2 ≠ none` (fixed at `ℓ+3`) in place of v2's
  `Ok2` (which needed `u2` early).
- Control S3: if mask cells could be chosen after `θ`, a false claim passes for 16/16 `θ`, so the ordering is
  load-bearing and the DESIGN has it right.
- The front end is unaffected. The prover knows `τ, ε, α` when it chooses the fold masks, which is harmless.

**`μ_s = 0` stages.** These need the convention "no mask, no tail coin". With `μ = 0` a tail coin would sum to
`2^0·tail = tail ≠ 0`. See correction C5.

### 3.2 Per-round bounds: exhaustive checks (`scripts/sm_soundness_check.py` → `.out`: 9/9)

Setting: GF(16); novel-basis RS(8,2) at `e = 3` and RS(8,3) at `e = 2`, affine domain. Each check maximizes over
**all** prover messages and arbitrary malformed words. Decoded masks are random ("malicious").

| round | DESIGN bound | check | worst observed (bound attained?) |
|---|---|---|---|
| fold `(s,j)`, `μ = 1`; `μ = 2`, `j = 1, 2` | `(n_s+2)/\|F\|`; per prefix `max(e_CA, 2)` | S1: 300 prefixes, far / close / line-structured; all 256 `(c0,c2)` | far case ≤ exact `e_CA` (max `e_CA` 5 ≤ `n` = 8); the CA term reaches **4 > 2** (cannot be dropped); close case **2** (attained) |
| switch with padded next oracle | `(1−δ)^t + 1/\|F\|`; exact `(A/n)^t(1−1/q)+1/q` | S5: 150 prefixes; arbitrary padded `O_{s+1}`; agreement-`A` adversary | **68/128 = bound**; pad cells never change the claim |
| `γ` (moved) | `(n_{S−1}+n_2+1)/\|F\|` | S4: 240 prefixes in 6 classes (far/close pairs, `W2` far = `D2` none), adversarial `µ'` | ≤ 17 everywhere; the per-prefix max form holds; adversarial far `(G_a, F)` reaches **4** (the CA term is real) |
| terminal | `max((1−δ_{S−1})^{t}, (1−δ_2)^{t_2})` | S6: 60 prefixes; max over **all** `(u_a, u2)`; `t = 1` | **40/64 = bound** |

### 3.3 The moved `γ` round: exact hypotheses of N6 as used here

**Objects.**
- `C_a = Enc_{S−1}(F^{K_{S−1}})` (single column; the same code as `O_{S−1}`'s columns and as `G_a`).
- `C_b = Enc_2(F^{K2})`.

**Hypotheses.**
1. Both are injective linear codes with A-radius `2⌊δn⌋ < n−K+1` (unique decoding), at the **padded** `K_{S−1}`
   and the enlarged `K2 = κ2+4+2Σμ_s`.
2. **Width-1** correlated agreement: for a pair `(X,Y)` that is not jointly `δ`-close,
   `#{γ : X+γY close} ≤ e ≤ n`. This follows from ArkLib `rs_mcaError_le_of_le_relUDR` through CA ⊆ MCA (bridges
   T2(i), (iii), (iv) at width 1, plus C01). **No interleaving theorem is needed.**
3. Prefix-fixed before `γ`: `G_a, G2, µ'` (blinder string), `W2`, `O_{S−1}`, `θ_{S−1}` (hence
   `F := Σ_c eqw(θ_{S−1})_c·col_c(O_{S−1})`), `k'`, `σ2`, `run`.
4. `γ` uniform on `F`, zero included.

**Pre-claim.** `P :≡ ∃v_a v_b, Close(Enc v_a, F) ∧ Close(Enc v_b, W2) ∧ ⟨v_a,k'⟩+⟨v_b,σ2⟩ = run`. This equals
`D_{S−1,μ_{S−1}}` after the `σ2` update.

**Post-claim.** `C_γ :≡ ∃u_a u_b, Close(Enc u_a, G_a+γF) ∧ Close(Enc u_b, G2+γW2) ∧ ⟨u_a,k'⟩+⟨u_b,σ2⟩ = µ'+γ·run`.

**Conclusion.** `¬P ⇒ #{γ : C_γ} ≤ e_a + e_b + 1`, with the case-split maximum also valid:
- both pairs jointly close: ≤ 1, since the slope `⟨dec F,k'⟩+⟨dec W2,σ2⟩+run ≠ 0`;
- exactly one pair far: ≤ that pair's `e`;
- both pairs far: ≤ `min(e_a, e_b)`.

The DESIGN's row is therefore justified, given N6 itself, which remains paper plus brute force (S4 here; P4/X8a
for v2).

**Two consequences for the bridges.**
- At `γ`, the small-mask design needs **less** library input than v2: no interleaving, because both lines are
  single-column.
- A far `W1` is now charged at the **first stage-0 fold** (interleaved CA on `W1`'s lines), not at `γ`. The fold
  rounds still need the interleaved CA (T2), as before.

### 3.4 Extractor, state function, ChainLaw

- **Extractor.** `E_B` is unchanged. It decodes `Π_1 = W1` only, with no challenges or coins; AGR is as in
  SOUNDNESS §2.
- **First-round law.** Round 1 is unchanged (`W1`, `τ`), so `bad_0 = C_1` and every state is false after the first
  prover message.
- **ChainLaw re-run.** `lean/ChainLawSM.lean` is a verbatim copy of `ChainLaw.lean` with the namespace renamed; the
  diff shows only the header comment. `lake env lean` exits 0. `terminalLaw_of_chain`, `hbound_of_chain` and
  `knowledgeSound_of_claimChain` print `[propext, Classical.choice, Quot.sound]`.
- **The skeleton is protocol-agnostic.** The new chain satisfies its three hypotheses:
  - the last claim is the decision;
  - the round-1 extraction bound is unchanged;
  - every later round is a local transition. That holds for `τ…η` as before, and for the folds (S1), switches (S5),
    `γ` (S4) and terminal (S6) above.
- **Round count.** The count is `ℓ+4+Σμ_s+(S−1)+2 = ℓ+5+Σμ_s+S`, **equal** to v2's
  (Lean `G03SMR.smallmask_rounds_eq`).

**Ledger.**
`(ℓ, 1, 3^{×ℓ}, 2, 2)/|F|`, then per stage `μ_s × (n_s+2)/|F|`, then for `s < S−1` `(1−δ_s)^{t_s} + 1/|F|`, then
`(n_{S−1}+n_2+1)/|F|`, then the terminal maximum. It has exactly `rounds` entries; `sm_costs.py` asserts this.

**Soundness findings.**
- **S-a.** DESIGN §4's fold row says the sum identity holds "by SM1 applied to `M'_s`". SM1 is needed only at the
  stage start, to identify `D_{s,0}` with the unmasked claim. In every round, `h*(0)+h*(1)` is the generic
  sumcheck identity. Wording only.
- **S-b.** The DESIGN never writes `C_γ`, the padded switch claim, or the `μ_s = 0` mask convention. The SPEC must
  state them (§3.3 gives `C_γ`).

---

## 4. (3) Costs, E00 FC criteria, D-3, terminal accounting

### 4.1 Exact recomputation (`scripts/sm_costs.py` → `.out`; exact rationals; [COMP])

**Validation of the script.** My own ledger code reproduces SPEC v2 Profile E′ exactly (reads 8,119 / 10,656 /
13,092, `|Π|`, `Σκ`, `λ_q`) and B0 (66,353 / 1,049,417 / 16,778,054).

**Profile rule.** The DESIGN's rule as stated (SPEC Q4 shape):
- `m_s = 16`; rate ≤ 1/4 **including pads**; relUDR `δ = ⌊(n−K)/2⌋/n`;
- `κ_s = t_s` (fixed point); stop at `K_s ≤ 512`;
- least `λ_q ≥ 101` with `Σκ ≤ 2^-100`.

**Layouts.**
- **SM-A**: DESIGN pad-first.
- **SM-B**: exact-reshape + dense-pad, §4.4.

Both have **identical** cell counts.

| N | design | S | rounds | reads | explicit | `N_S` (pad images) | oracle cells | `Σκ` (factor 1) | `λ_q` | `Σκ` (column factor) | reads vs B0 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2^16 | full mask E′ | 2 | 31 | 8,119 | 719 | 512 | 1,083,392 | 2^-100.03 | 101 | (v2: fails at 2^24) | 8.2 |
| 2^16 | **small mask** | 2 | 31 | **5,171** | 620 | 401 (137 + 8) | 561,152 (0.518×) | 2^-100.538 | 101 | 2^-100.535 | 12.8 |
| 2^20 | full mask E′ | 3 | 40 | 10,656 | 740 | 512 | 17,336,320 | 2^-100.78 | 102 | – | 98.5 |
| 2^20 | **small mask** | 3 | 40 | **7,230** | 666 | 403 (138 + 9) | 8,949,760 (0.516×) | 2^-100.563 | 102 | 2^-100.515 | **145.1** |
| 2^24 | full mask E′ | 4 | 49 | 13,092 | 760 | 512 | 277,383,168 | 2^-100.11 | 102 | 2^-99.18 (fails) | 1281.6 |
| 2^24 | **small mask** | 4 | 49 | **9,325** | 681 | 405 (140 + 9) | 143,167,488 (0.516×) | 2^-100.947 | 103 | **2^-100.176** | **1799.3** |

**Stages `(K, n, t)` at 2^20:** `(65659, 2^19, 123)`, `(4228, 2^15, 124)`, `(403, 2^11, 138)`.

**`W2` `(K2, n2, t2)`:** `(151, 1024, 127)`, `(175, 1024, 133)`, `(168, 1024, 132)`. `κ2` is taken by the same
monotone fixed point as `g03_params`, which over-pads `W2` by ≤ 14 cells.

**Prover coins:** 4,910 / 6,972 / 9,052.

### 4.2 The DESIGN §5 illustration

- **Headline numbers confirmed:** reads ≈ 7,200 (exact 7,230), oracle ≈ 8,950,000 (exact 8,949,760).
- **Small-mask stage column mislabeled.** It prints `(65536, 2^19, 123)`: the `K` shown is `L0` **without** the
  `κ0` pads, while `n` and `t` are those of the padded `K0 = 65659`. The DESIGN's own rule ("`v^{(s+1)}` includes
  the folded pads") gives `K1 = 4228` and `K2 = 403`, not 4220 and 402.
- **Full-mask column misquotes E′.** SPEC E′ stage 0 is `(131072, 2^19, 151)`, not `(65536, 2^19, 123)`.

The same "flat" numbers 5,171 / 7,230 / 9,325 appear in SPEC v3 §13 as the DESIGN comparison row. That is an
independent confirmation.

### 4.3 E00 FC criteria and D-3 (accepted thresholds)

**FC-2 (reads).**
- **Shape.** `Q_tot = 3ℓ+3+2Σμ+Σ_s m_s t_s+1+N_S+K2+t_{S−1}+2t2`, a function of the schedule only.
- **D-3 range.** It holds for `N ≤ 2^24` under **both** MCA ledgers.
- **Beyond 2^24.** The factor-1 ledger stays feasible to 2^26 with the flat layout (2^25: 11,118 reads; 2^26:
  11,267), and 2^27 is infeasible. The column ledger stops at 2^24.
- **FC-7 layout beyond 2^24.** At 2^25–2^27 the FC-7 layout of §4.4 hits a **layout constraint**: the last level's
  body would be 32 cells, fewer than `κ ≈ 140`. It needs the pad block at an aligned `2^r ≥ κ` boundary, or a
  different last width. This is a SPEC-owner item outside the D-3 range.

**FC-3 (explicit cells).** `E_tot` = 620 / 666 / 681 ≤ 1024, and `N_S` = 401 / 403 / 405 ≤ 512.

**FC-7 (`V_pf` independent of `N`).**
- **Fails for the DESIGN's default pad-first layout.** The reshape at every switch is offset by the folded pad
  images, so the tensor shortcut breaks and the kernel must be handled densely: `V_pf ≈ Σ t_s K_s` ≈ 0.62M /
  8.76M / 140M field multiplications, which grows like `N/m0`.
- **Met by the §4.4 layout.** `V_pf ≈ Σ_s t_s(m_s + d_s + μ_s + κ_s + C_s) + (1+Σt_s)N_S + t2K2` ≈ 167K / 244K /
  320K, which grows only with `S`.

**FC-11 / D-3.**
- **Reading (A) of the terminal** (terminal = `u_a`): `N_S ≤ 512` ✓; `E_tot ≤ 1024` ✓; `Σκ ≤ 2^-100` ✓ under
  factor 1 **and** under the column factor; ≥ 32× fewer reads than B0 from 2^20 ✓ (×145.1, ×1799.3).
- **G-4 fallback improves.** The fallback no longer breaks 2^24: 0.18 bits of margin with the §4.4 layout.
  `γ` is now single-column; v2's level-0 `γ` line was what failed (2^-99.18).

**Terminal accounting (do pad/mask cells count?).**
- `u_a = v^{(S)}` has `N_S = K_{S−1}` cells. Of these, 137–140 are images of the last level's fresh pads and 8–9
  are carried images of earlier pads; the body is 256. Under reading (A) they count, and the profiles pass with
  ~100 cells of margin.
- v2's FC-11 was evidently reading (A) too: it counted `N_S`, with `u2` under `E_tot`. Otherwise v2 itself would
  have had 512+140 > 512.
- **Reading (C), `u_a + u2`, fails at the current stop rule:** 552 / 578 / 573. Meeting it needs a stop target
  near 340 (one more level, or a narrower last width).
- The choice is user-level, as DECISIONS.md said.

**FC-1 / ZK overhead (power-of-two rounding).** "1+o(1)" holds for committed **cells**. With the rate rule
applied **including** pads, the level-0 domain doubles whenever `L0` is exactly a power of two, which is the case
at `N = 2^16` and `2^20` with `p = 64`.

| level-0 oracle vs a pad-free protocol | 2^16 | 2^20 | 2^24 |
|---|---|---|---|
| small mask, rate rule including pads | ×2.00 | ×2.00 | ×1.00 |
| small mask, level-0 domain sized by the message (**SM-R**) | ×1.00 | ×1.00 | – |
| full mask E′ | ×4.00 | ×4.00 | ×2.00 |

SM-R lets the `κ0` pads push the rate a hair above 1/4. It costs +6–9% reads (5,637 / 7,678 / 9,654) and still
meets D-3. Against the user's actual comparison (full mask), the small mask is about 0.52× the oracle length at
every size.

### 4.4 The exact-reshape + dense-pad layout (sketched by the DESIGN, made precise and tested here)

**Column layout of level `s`, level 0 included:** `(body B_s | κ_s fresh pads | carried C_s)`. At level 0 this
replaces pad-first, so `W1`'s PAD also uses the aligned high block and the affine offset (§6b gives the pad-first
alternative).
- `B_s = B_{s−1}/m_s` is a power of two; the folded body is reshaped exactly, so `basis_block_factor` applies.
- Pads are the aligned high block `[B_s, B_s+κ_s)`, using `affine_highPad_uniform` with `L = 1`, `r = log2 B_s`,
  `κ_s ≤ B_s`.
- The carried region holds the folded pads and carried cells of the level below, plus the level-0 message
  overflow, chunked over the columns. Their kernel is dense: `O(κ + C)` per query point per level.
- `K_s` equals the flat layout's up to rounding of `C`, hence the identical numbers in §4.1.

**Checks (`scripts/sm_layout_check.py` → `.out`: 4/4).**
- **L1a.** The high-pad map is surjective at ≤ `κ` distinct points on the affine domain (160 trials).
- **L1b (negative).** On a linear domain, with a queried point in `span(β_<a)`, the map is not surjective (40/40).
- **L1c.** Pad-first works on both domain types.
- **L2.** The factored kernel equals the dense kernel at the terminal in 40/40 trials. The verifier keeps a scalar
  `∏_r((1+θ_r)+θ_rŴ_{a+μ−r}(x))` per query point on the body and a dense part on pads and carried cells, and
  expands only at the terminal. Setup: 3 levels, `m` = 4, 4, 2; level-0 overflow; random, zero, one and binary
  challenges.
- The full privacy check (§2.2 C1, D1–D3, E) also runs on this layout ("bodyfirst").

### 4.5 Compiled-layer implication (outside the IOP; for B00/BD-2)

In v2 the oracles `O_s` (`s ≥ 1`) were functions of the uniform `u1`, so they could be fully revealed (PRIVACY
PC1). Only `W1`, `G1`, `W2` and `G2` needed hiding leaves.

Under small masks every oracle carries witness-dependent content beyond its pad budget: `W1`, `W2`, every `O_s`,
`G_a` (whose unread cells reveal `Enc(v^{(S)})`), and `G2`.
- A Merkle path reveals sibling hashes of unread rows.
- With `κ_s = t_s`, the read rows exhaust the pad entropy, so an unsalted sibling hash `H(row(q'))` allows a
  dictionary test of the witness.
- **Every leaf of every oracle must be a hiding (salted) commitment.**

This extends E00 delta D16 ("unsalted leaves" in `rust/bizook`) from level 0 to every level and to `G_a`. The cost
is one salt per opened leaf (`Σ_s t_s + t_{S−1} + 2t2` ≈ 0.6k leaves at 2^20) plus per-leaf hashing. It is not an
IOP issue.

### 4.6 Observation for the integrator (SPEC v3; not under review here)

SPEC v3 §13 Profile SM puts the whole incoming vector, pad images included, into a power-of-two message region
`a_s`. At 2^20, for example, `65659/16 → 8192`. Whenever the pads overflow a power of two, that region doubles.

The §4.4 layout keeps the body at its exact power of two and moves the `O(κ)` images to a dense region. At the
same ledger, it gives:

| | 2^16 | 2^20 | 2^24 |
|---|---|---|---|
| reads, §4.4 | 5,171 | 7,230 | 9,325 |
| reads, v3 | 5,638 | 8,112 | 11,340 |
| levels, §4.4 / v3 | 2 / 3 | 3 / 4 | 4 / 5 |
| oracle cells, §4.4 | 561,152 | 8,949,760 | 143,167,488 |
| oracle cells, v3 | 602,112 | 9,588,736 | 153,391,104 |

The column-factor margin at 2^24 is 0.18 bits with §4.4 versus 0.07 bits with v3. The kernel is FC-7-exact
(L2). Replacing v3's LAY≥1 block with §4.4 is a recommendation, not a correction to the DESIGN.

---

## 5. What I tried that did not break the design

- Extra reads at each level, with `κ_s = t_s` and `κ_s = t_s + 1` (per-level budget confirmed).
- `G_a` reads off `Q_{S−1}`.
- Exposing `c`, `M(θ)` or `c1`. The first two leak; `c1` is harmless because it is a function of the view.
- Fewer pads at the first and at the last level.
- Removing the masks or the terminal blinder.
- Non-`Sat` witnesses.
- `μ_s = 0` stages, alone or between folded stages.
- Zero and repeated challenges everywhere.
- Two layouts.
- The per-string-marginal attack (F1): marginals are all clean while the joint law leaks, which is exactly why the
  joint argument is required.
- On the soundness side: malicious mask cells; unconstrained masks (S2); late masks (S3); far, close and
  line-structured words at every round type; padded next oracles; `W2` far.

Every result matched the DESIGN's claims and the predicted failures.

---

## 6. Corrections to DESIGN.md (exact list)

- **C1 (§1, round count).** "This is one more than SPEC v2's" is wrong. `ℓ+4+Σμ_s+(S−1)+2 = ℓ+5+Σμ_s+S`, the
  **same** as v2 (Lean `smallmask_rounds_eq`). SPEC v3 and the soundness re-check also note this.
- **C2 (§5 table).** Replace the small-mask stages with the padded values `(65659, 2^19, 123), (4228, 2^15, 124),
  (403, 2^11, 138)`, and state the exact reads 7,230, oracle 8,949,760, `Σκ = 2^-100.563` at `λ_q = 102`. Fix the
  full-mask column to E′'s `(131072, 2^19, 151), (8192, 2^15, 151), (512, 2^11, 151)`.
- **C3 (§5 "Verifier shortcut").** This is not "efficiency only, untested". The default pad-first layout **fails
  E00 FC-7**. The construction must specify the exact-reshape + dense-pad layout:
  - body-first exact reshape;
  - aligned high pads `[B_s, B_s+κ_s)` with `κ_s ≤ B_s`;
  - a carried region for pad images and level-0 overflow;
  - the factored kernel of §4.4.

  It changes no security argument, but it changes the PAD lemma at levels ≥ 1 (`affine_highPad_uniform`, `L = 1`)
  and makes the affine offset `β_{d_s}` (`d_s ≤ e−1`) and O1 privacy-load-bearing (control L1b). It also needs a
  rule for `N` where the last body would be below `κ` (`N ≥ 2^25` at `m = 16`).
- **C4 (§4, fold row).** Replace "by SM1 applied to `M'_s`" with: SM1 identifies the stage-start claim `D_{s,0}`
  with the unmasked claim; in each round, `h*(0)+h*(1)` is the generic partial-sum identity.
- **C5 (§4, statements to add).**
  - State `C_γ` and N6 with the hypotheses of §3.3.
  - State the padded switch claim (pad cells unconstrained, zero kernel).
  - For `μ_s = 0`: no mask and no tail coin; `D_{s,0}` is `⟨v,k⟩ + ⟨D2,σ2⟩ = run`.
  - The initial `σ2` is zero on `p2` and on all mask cells.
- **C6 (§3, Step-1 table).** `c` is not a shift of `(c0,c2)`; it affects only `c1`. The `W2` shift also depends on
  `w` (via `π, σ`).
- **C7 (§5, overhead).** Qualify "1+o(1)" with the power-of-two rounding of §4.3:
  - with the rate rule including pads: ×2.00 at 2^16 and 2^20, ×1.00 at 2^24;
  - with SM-R: ×1.00 at 2^16 and 2^20, at +6–9% reads;
  - the full mask: ×4 / ×4 / ×2.
- **C8 (§1, PAD(s)).** Cite `highPadHom` with its hypotheses: nonvanishing factor `basis(2^r)` on the domain,
  `κ ≤ 2^r`, normalizers. In practice that means `affine_highPad_uniform` on the affine domain.
- **C9 (§7, compiled layer).** Record as a B00 delta that **every** oracle (`W1`, `W2`, all `O_s`, `G_a`, `G2`) needs
  hiding (salted) leaves.

---

## 6a. Cross-check with `evidence/G03_recursive_soundness/SOUNDNESS_SMALLMASK.md` (`0e052af3…`, delivered during this review)

I read its §0–§2 after my own soundness work was finished. My checks are independent of it: different code, a
different Lean statement of SM1, different toy codes. **We agree on every point I can compare.**
- Verdict: no obstruction; knowledge soundness with the unchanged `E_B`, which decodes `Π_1` only.
- Per-stage `µ̃`/`ε` are dropped soundly, including for malicious mask cells; the front-end `ε` is kept.
- `W2` before the first fold challenge leaves no gap, and the ordering is load-bearing. Their SM-C′ and my S3 both
  give Pr = 1 for late masks.
- The ledger forms agree. Their per-prefix maxima are ≤ the DESIGN values, which I used.
- `γ` needs only width-1 correlated agreement.
- The round count equals v2's.

Their frozen invariants I1 Z-σ2, I4 PAD-K and I5 LAST-1 coincide with my P-c and C5. My Lean `foldMask_cube_sum`
and `stage_start_mask_plus_constant` independently prove the identity that their `sum_mask_eq_zero` and
`stage_sum` prove.

## 6b. SPEC v3 (`evidence/G03/SPEC.md`, `97799b74…` at writing): blocks that need correction

**Corrections** (each replaces text in one block):
- **FOLD row (§8.3).** "`h*(0)+h*(1)` is the true partial sum by **SM1 applied to `M'_s`**" → the generic
  partial-sum identity. SM1 is used only for `D_{s,0}` ≡ the unmasked claim (C4).
- **§0 and §12.5, ZK overhead.** "About 0.55× the reference. This is the ZK overhead `1 + o(1)`" conflates two
  things. 0.55× is the ratio to the **full-mask reference**. Against a pad-free protocol, the level-0 oracle is
  **×2.00 at `N = 2^16` and `2^20`** (×1.00 at `2^24`) under the rate-≤-1/4-including-pads rule (§4.3). State
  `1 + o(1)` only for committed cells before power-of-two rounding, or adopt the SM-R level-0 rule (C7).
- **§17 delta list / compiled-security note.** Add that every oracle (`W1`, `W2`, all `O_s`, `G_a`, `G2`) needs
  hiding (salted) leaves. This extends E00 D16 (C9).

**Recommendation** (not a correction; v3 is correct as written).
- **LAY≥1, the Q4 restatement (§2.2) and §13 Profile SM** are dominated by the §4.4 layout: −8 / −11 / −18% reads,
  one fewer level, −7% oracle, and 0.18 instead of 0.07 bits of column-factor margin at 2^24 (§4.6).
- My §4.4 numbers use **body-first at level 0 as well**. `W1`'s PAD then needs the affine offset, as v3's LAY≥1
  already does at levels ≥ 1.
- If LAY0 must stay pad-first with no domain premise (DECISIONS Q3), the level-0 message has to sit at an aligned
  block `[2^a0, 2^{a0+1})` with the pads at the prefix. That keeps both properties at a cost in `t0`: at `2^20`,
  `K0 → 2^17` gives `δ0 = 3/8` and `t0 = 151` instead of 123. I did not tabulate this variant.

**No correction needed** (they match my derivations):
- SM block (SM1–SM3, mask coefficients, `σ2` update);
- `D_{s,j}`, `D_{0,0} ≡ C_η`, and `C_γ` as stated in §8.2;
- SWITCH, GAMMA (N6′, width 1), TERM;
- rounds `ℓ+5+Σμ_s+S`;
- `μ_s = 0` stages (no mask, `σ2` unchanged);
- invariants I1/I4/I5;
- LAY≥1 PAD with the affine offset;
- the simulator `S^sm`, which matches my `sim_run` exactly.

**Not checked:** v3's §13 numbers for its own layout. Only its "flat" comparison row (5,171 / 7,230 / 9,325)
matches mine exactly.

## 7. Choices the SPEC owner (or user) must still make

1. **LAY≥1 and the verifier kernel (FC-7).** Choose the §4.4 layout (cheapest measured: 7,230 reads at 2^20, 3
   levels) or v3's power-of-two message region with a two-piece kernel (8,112 reads, 4 levels). Also fix the
   alignment rule when the last body is smaller than `κ`.
2. **Level-0 rate rule.** Include pads (the oracle doubles at 2^16/2^20 relative to pad-free) or size `n0` by the
   message (SM-R: ×1 oracle, +6–9% reads).
3. **Terminal accounting (user level).**
   - Reading (A), `u_a` only (401–405): passes.
   - Reading (B), body only (256): passes.
   - Reading (C), `u_a + u2` (552–578): fails unless the stop target moves to ~340.
4. **Sum-zero masks versus `µ̃ + ε` per stage.** The default sum-zero is sound (Lean SM1 + S1/S2); the alternative
   adds one round per stage.
5. **`μ_{S−1} ≥ 1` or not.** Both are sound and private (tested); `μ_{S−1} = 0` means a single-column last oracle.
6. **Full-mask `B[Σ]`: second admissible instance, or reference only.** v3 chose reference.
7. **Admissible `N` statement.**
   - `N ≤ 2^24`: under both MCA ledgers.
   - Up to 2^26: factor 1 only, and only after the §4.4 alignment generalization.
   - 2^27: infeasible at `m = 16`.
8. **G-4 fallback.** Record that small masks remove the v2 failure (margin 0.18 bits at 2^24 with §4.4).
9. **Compiled layer.** Require hiding leaves at every level in B00 (C9).
10. **`κ2` fixed-point convention.** Minor; it moves `u2`/`E_tot` by ≤ 14 cells.

---

## 8. Verified versus unverified

**Verified by me.**
- **Paper re-derivations:** the triangular change of variables and Step 2; SM1–SM3; the stage-start
  identification; the fold, switch, `γ` (with exact N6 hypotheses) and terminal rows; the chain and ChainLaw
  hypotheses; extractor and first-round law; the FC/D-3 accounting.
- **Lean** (`lake env lean`, exit 0, std axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`):
  - SM1 `foldMask_cube_sum` (all `μ ≥ 1`, any char-2 commutative ring);
  - `prod_factor_eq`, `cube_sum_constant`, `stage_start_mask_plus_constant`, `unconstrained_cube_sum`;
  - `smallmask_rounds_eq` (`[propext, Quot.sound]`);
  - the ChainLaw copy (3 theorems).
- **[COMP]**, not proofs:
  - privacy 49/49 (310 exact-law cases);
  - soundness 9/9 (bounds attained);
  - layout 4/4;
  - costs reproduce SPEC v2 E′ and B0 exactly.
- The author's script re-runs byte-identically. My scripts are deterministic up to printed timings (two runs
  compared).

**Not yet covered** (none of these affects the verdict; candidates for a follow-up file):
- **Cost sweeps beyond `2^24`** (`sm_costs.py` Part 5) are indicative only:
  - factor 1, flat layout: feasible to 2^26;
  - the §4.4 layout hits the `κ > B` alignment constraint at 2^25–2^27;
  - the column ledger stops at 2^24.
- **Layout variant** "pad-first LAY0 with the message at an aligned block": not tabulated.
- **v3's own §13 layout**: not re-implemented.
- **The tight per-prefix maxima ledger**: not tabulated; the DESIGN's looser values are used throughout.

**Not verified.**
- Lean proofs of SM2/SM3, L-TRI, PAD(s) instantiation, the per-round theorems, N6, the CA bridges (T2/C01), the
  front-end algebra (inherited), O1 for a concrete GF(2^128) basis.
- Exact-rational profiles for every `N ≤ 2^24` (only 2^16/2^20/2^24).
- The exact Lean statement of the §4.4 layout's kernel recursion (regression only).
- Malicious-verifier or compiled ZK.
- The Zook Nov-16 revision.
- `SOUNDNESS_SMALLMASK.md` was read only in §0–§2 (cross-check, §6a). SPEC v3 was read only in the blocks listed
  in §6b; it was not reviewed in full.

---

## 9. Files and commands (all under `evidence/G03_smallmask_review/`; sha256 in `SHA256SUMS`)

| file | content |
|---|---|
| `REVIEW.md` | this review |
| `scripts/smr_lib.py` | GF(2^e), LCH14 novel basis, affine forms, exact linear algebra |
| `scripts/sm_model.py` | independent model of `B^sm[Σ]` (front end + back end; two layouts) and of `S^sm`; exact law comparison |
| `scripts/sm_privacy_check.py` / `.out` | §2.2 (49/49) |
| `scripts/sm_soundness_check.py` / `.out` | §3.2 (9/9) |
| `scripts/sm_costs.py` / `.out` | §4.1–§4.3 (exact rationals; SPEC v2 reproduction) |
| `scripts/sm_layout_check.py` / `.out` | §4.4 (4/4) |
| `lean/SmallMaskSM1.lean` / `.out` | SM1 and companions (Lean, std axioms) |
| `lean/ChainLawSM.lean` / `.out` | verbatim ChainLaw re-run |

```
python3 -I evidence/G03_smallmask_review/scripts/sm_privacy_check.py    # ~7 s
python3 -I evidence/G03_smallmask_review/scripts/sm_soundness_check.py  # ~10 s
python3 -I evidence/G03_smallmask_review/scripts/sm_layout_check.py     # ~2 s
python3 -I evidence/G03_smallmask_review/scripts/sm_costs.py            # a few minutes (big rationals)
lake env lean evidence/G03_smallmask_review/lean/SmallMaskSM1.lean
lake env lean evidence/G03_smallmask_review/lean/ChainLawSM.lean
```
