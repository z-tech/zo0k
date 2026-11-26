# G03_privacy — joint HVZK of the recursive code-switching family `B[Σ]` through the entire transcript

Supporting research worker (evidence for the technical lead; no protocol selection), 2026-11-19.
Scope: handoff item 7.3. Written only under `evidence/G03_privacy/`. Nothing else was edited.

## 0. Verdict

**PROVED ON PAPER, for `B[Σ]` exactly as specified in SPEC v2 (sha256 `d3c0301d…`, pinned in
`evidence/G03/SHA256SUMS`), perfect (`ζ = 0`), for every schedule `Σ` and every challenge value (zeros included).**

The proof is one change of variables over the whole view (§3). It uses the named lemmas of §4. Each named lemma is
either a Lean theorem whose type and axioms were re-checked here (`Audit.lean`/`Audit.out`, std axioms only) or a
short paper proof written out in full here (L-TRI, L-OBS link A1, L-COMP, L-READ). Nothing is assumed beyond the
hypotheses H1–H9 of §2.3. Formalization work remains (§8), but it is not a mathematical gap and not an obstruction.

**No witness leak in the SPEC v2 ledger.** I could not exhibit one: every negative control in §6 needs a deviation
from the SPEC (a broken hypothesis or an extra read). I did find six precision defects in the ledger and the proof
recipe (§7). For example, the "never reveal" list is not true of the honest view, with concrete instances, though
those instances are harmless. And the SPEC's recipe "iterate `M00.prob_joint_mask` five times" does not typecheck
as stated.

Evidence classes used below: **[LEAN]** = existing Lean theorem, type and axioms re-audited here; **[PAPER]** = proved
in this file; **[COMP]** = regression on toy fields, never a proof.

---

## 1. Inputs read (sha256)

| file | sha256 |
|---|---|
| `evidence/G03/SPEC.md` (**analysed version**; equals the owner's pinned `SHA256SUMS` entry) | `d3c0301d885cd974a634d2954cc1ca85f5e2734f2f04078848d6fd07a2e2a184` |
| (earlier revisions seen this session: `64849fae…` at first read; handoff lists `0e1b594a…`. §§5, 6, 7.1, 10 are unchanged in substance; the later revision added E-pow2 level-0 slack cells, §19.1 T3 and evidence labels. Slack is covered below.) | |
| `evidence/G03/checks/g03_rcs_check.py` / `.out` (read only; **not** used by my scripts) | `467d2dfe…` / `8bc0de32…` |
| `evidence/HANDOFF_TECH_LEAD.md` | `c28591a7…` |
| `evidence/G02/PLAN.md`, `evidence/G02_review/REVIEW.md` | `487ba059…`, `d1c13c60…` |
| `Review/IOPContract.lean` | `1d8c608a…` |
| `Bizook/Capstone/Work/M00.lean`, `M06.lean` | `550e174d…`, `e35523ed…` |
| `Upstreaming/NovelBasisRank.lean`, `NovelBasisFFT.lean`, `NovelBasis.lean` | `da849187…`, `1c6a9288…`, `2e790567…` |
| `Bizook/Proofs/Mask.lean`, `Bizook/MaskTargets.lean` | `1b13219e…`, `40904888…` |
| `Bizook/Model/NovelPadPrivacy.lean`, `NovelPadQueries.lean` | `2b138d90…`, `949ab1c5…` |

---

## 2. What is proved

### 2.1 Target (contract, unchanged)
`IOPContract.IOP.ZeroKnowledge R ζ` with `R = cs.Sat` and `ζ = fun _ => 0`. Concretely: there exist a finite, nonempty
`C` and `S : Stmt → C → View` such that for every `(x,w)` with `Sat x w` and every test
`test : View → Bool`,

`prob_{(c,ρ) ← Coins × Seq Rand k} [test(π.view x w c ρ)] = prob_{s ← C} [test(S x s)]`.

Here `View = Stmt × Seq Rand k × QueryAnswers`. `QueryAnswers` holds `some (pf j p)` at every cell read by the
`Query` tree run on the honest strings, and `none` elsewhere. So the view is the statement, **all** challenges
(including every fold challenge `θ`, every `Q_s`, `ζ_s`, `S2`) and every read cell, once per distinct cell.

### 2.2 Protocol objects (SPEC references)
Coins `c = (m, p1, (ρ1,ρ2), p2, g1, g2)` (§5.1). Rounds and strings §5.2–5.3. Honest prover §6. Read list §7.1.
Simulator §10.2. `f1^{(c)} = (p1^{(c)} ‖ chunk_c(msg1))`, `msg1 = (w ‖ m ‖ tail)`, `K0 = κ0 + L0`. The tail is
zero-filled, including the E-pow2 slack cells. `f2 = (p2 ‖ ρ1, ρ2, ρ1ρ2, ρ1b+ρ2a)`. `u1 = g1 + γf1`,
`u2 = g2 + γf2`.

**The post-γ map.** Write `Post_ρ(U1, U2, k0)` for the deterministic §6 loop "post … for s = 0..S−1 …" run on
`u := U1`, `u2 := U2`, `k := k0`. Its output is the list of **all** post-γ strings: every fold string `(c0,c2)`,
every intermediate oracle `O_{s+1}` in full, the terminal `v^{(S)}`, and `U2` appended to the first one. It uses no
coin and no witness. Its only other inputs are `ρ` and the public code data.

### 2.3 Hypotheses (exactly these; nothing else is used)

| # | hypothesis | SPEC source | used in |
|---|---|---|---|
| H1 | `F` finite field, `CharP F 2` | §2.1 | L-OBS, L-ENC, L-COMP, L-DOM |
| H2 | `ℓ ≥ 1` | A-shape | L-OBS (Lean premise `0 < k`) |
| H3 | normalizers `W_j(β_j) ≠ 0` for all `j < d0` and all `j < d2` | O1 (open, producer C00/F04) | L-PAD, L-DOM |
| H4 | `κ0 ≤ 2^{d0}`, `κ2 ≤ 2^{d2}` | follows from A-domain `κ ≤ K ≤ n` | L-PAD |
| H5 | `t0 ≤ κ0`, `t2 ≤ κ2`; hence `|set Q0| ≤ κ0` and `|set S2| ≤ κ2` for **every** `ρ` | A-query | L-PAD |
| H6 | coins exactly §5.1, uniform and independent. `g1` ranges over all of `F^{m0×K0}` (pad and slack coordinates included) and `g2` over all of `F^{K2}` | §5.1, §4 Blinders | L-TRI blocks 5–6 |
| H7 | honest prover exactly §6. In particular `G1 = Enc^{m0}_0(g1)`, `G2 = Enc_2(g2)`, `µ' = ⟨g1,σ1⟩+⟨g2,σ2⟩`, and every post-γ string is a component of `Post_ρ(u1,u2,σ1)` | §4, §6 | Lemma Φ |
| H8 | read program exactly §7.1: non-adaptive; `W1`/`G1` only at rows `Q0`, `W2`/`G2` only at `S2`; no other `W`/`G` cell | §7.1 | Lemma Φ, L-READ |
| H9 | `Sat x w` | contract | L-COMP (the `µ'` cell only) |

**Not used:** `δ_s`, A-radius, A-reshape beyond well-definedness, E-pow2, `t_s, d_s, K_s, m_s` for `s ≥ 1`, any
property of the challenge distribution (the proof is pointwise in `ρ`), `0 ∉ L`, and `d ≤ e−1`. The checks run
`d = e`, so the domain is the whole field, `0` included.

---

## 3. The joint-view map and the proof (deliverable (a))

Fix `x`, `w` with `Sat x w`, and **fix the whole challenge sequence `ρ`** (all of `τ, ε, α, λ, η, γ, θ_{s,j}, Q_s, ζ_s,
S2`, any values, zeros included).

### 3.1 The core vector `Y` and its coin map
Let `𝒴_ρ := F^{3ℓ+1} × F² × (F^{m0})^{set Q0} × F^{set S2} × F^{m0×K0} × F^{K2}`. Define
`Y_{w,ρ} : Coins → 𝒴_ρ`, `Y = (t, (T,U), y1, y2, U1, U2)` by

- `t = obs(m) + ε·Δ_P(w, τ, α_{<ℓ})`. Here `obs` is the challenge-free linear map `MaskTargets.observe`. `Δ_P` is the
  vector `(0; (c^P_{j,0}, c^P_{j,2}, c^P_{j,3})_{j≤ℓ})` of compressed coefficients of the `P_τ` partial sums; it
  depends on `w` but on no coin.
- `(T,U) = (ρ1,ρ2) + λ·(a, b)`, with `a = Ãz(α)`, `b = B̃z(α)` (functions of `w`, `α`).
- `y1(q)_c = Pad_{0}(p1^{(c)})(q) + Enc_0(0^{κ0} ‖ chunk_c(w‖m))[q]` for `q ∈ set Q0`, `c < m0`. Here
  `Pad_d(p)(q) := Σ_{i<κ} p_i·basis(β,d,i)(L_d(q))`.
- `y2(x) = Pad_{2}(p2)(x) + Enc_2(0^{κ2} ‖ ρ1, ρ2, ρ1ρ2, ρ1b+ρ2a)[x]` for `x ∈ set S2`.
- `U1 = g1 + γ·f1(w, m, p1)` and `U2 = g2 + γ·f2(p2, ρ1, ρ2, a, b)`.

By L-ENC (pad-first layout plus linearity of `Enc`), `y1(q) = W1` row `q` and `y2(x) = W2[x]` for the honest
strings. `t` is the honest `T_sc` by L-OBS (A1, A2). `(T,U)` is the honest `(T,U)`. `U1, U2` are the honest
`u1, u2`.

### 3.2 Lemma Φ (every read cell is a witness-free function of `Y`) [PAPER]
Define the **partial** virtual proof `Ψ_ρ(Y)` from `x`, `ρ`, `Y` and public data only. First put
`R := Rec_α(t)` (the verifier's recursion `run_0 = t_0`, `c_{j,1} = run_{j−1}+c_{j,2}+c_{j,3}`,
`run_j = ĥ_j(α_j)`) and `(σ1, σ2, µ) := Pub(x, ρ, T, U, R)` (the §4 public formulas). Then:

| string / cells | value in `Ψ_ρ(Y)` | honest identity used |
|---|---|---|
| `Π_2[0]`, `Π_{2+j}[0..2]` | `t` | definition of `t` |
| `Π_{ℓ+4}[0,1]` | `(T,U)` | definition |
| `Π_1[q·m0+c]`, `q ∈ set Q0` | `y1(q)_c` | definition |
| `Π_{ℓ+3}[x]`, `x ∈ set S2` | `y2(x)` | definition |
| `Π_{ℓ+5}[q·m0+c]`, `q ∈ set Q0` | `Enc_0(U1^{(c)})[q] + γ·y1(q)_c` | `G1 = Enc(g1) = Enc(u1 + γf1) = Enc(u1) + γW1` (L-ENC, char 2) |
| `Π_{ℓ+5}[m0n0+x]`, `x ∈ set S2` | `Enc_2(U2)[x] + γ·y2(x)` | same, for `G2` |
| `Π_{ℓ+5}[m0n0+n2]` (`µ'`) | `⟨U1,σ1⟩ + ⟨U2,σ2⟩ + γµ` | `µ' = ⟨u1−γf1,σ1⟩+⟨u2−γf2,σ2⟩ = ⟨u,σ⟩ + γ(⟨f1,σ1⟩+⟨f2,σ2⟩)`, and `⟨f1,σ1⟩+⟨f2,σ2⟩ = µ` **(L-COMP, needs Sat)** |
| **all** post-γ strings, every level | `Post_ρ(U1, U2, σ1)` | H7 (definitional: §6 computes them from `u1, u2, σ1, ρ` only) |
| every other cell | undefined | never read (H8) |

By H8 every cell of the §7.1 read list is defined in `Ψ_ρ(Y)`. By the table, the honest strings and `Ψ_ρ(Y_{w,ρ}(c))`
agree on every such cell. By L-READ,

**`π.view x w c ρ = (x, ρ, Ans_ρ(Ψ_ρ(Y_{w,ρ}(c))))` for every coin vector `c`.** (★)

The map `Φ_ρ := Y ↦ (x, ρ, Ans_ρ(Ψ_ρ(Y)))` contains no `w` and no coin. It need not be injective.

### 3.3 Lemma L-TRI (n-block triangular uniformity) [PAPER; characteristic-free]
*Statement.* Let `C_1..C_n`, `B_1..B_n` be finite additive groups. Let `A_i : C_i →+ B_i` be **surjective** additive
maps and `s_i : C_1 × … × C_{i−1} → B_i` **arbitrary** functions. Put
`G(c) := (A_i(c_i) + s_i(c_{<i}))_{i≤n}`. Then every fibre of `G` has exactly `∏_i |ker A_i|` elements. Equivalently,
for every event `E` on `∏B_i`, `Pr_{c←U(∏C_i)}[E(G c)] = Pr_{y←U(∏B_i)}[E(y)]`.

*Proof.* `G(c) = y` iff `A_i c_i = y_i − s_i(c_{<i})` for all `i`. Fix `y`. Count the solutions coordinate by
coordinate. Once `c_{<i}` is fixed, the admissible `c_i` form a coset of `ker A_i`. The coset is nonempty because
`A_i` is surjective. Its size is `|ker A_i|`, whatever `c_{<i}` and `y` are. By induction the fibre has
`∏|ker A_i|` elements, and `|∏C_i| = |∏B_i|·∏|ker A_i|`. ∎

No field, rank or characteristic assumption enters. Challenge values enter only through the `A_i` and `s_i`, so the
lemma holds at every `ρ`, zeros included, provided each `A_i` is surjective at that `ρ`. In the linear case it is the
rank statement "block lower-triangular with full-row-rank diagonal blocks ⇒ full row rank".

*Lean route* (not yet a Lean theorem; §8 G1). Induct on `n`. Split off the last block with
`M00.prob_product` (conditioning on `c_{<n}`), apply `M00.prob_masked_surjective` with
`source := s_n(c_{<n})`, and recombine with `prob_product` and `prob_bijective` (the product swap). This is the
pattern of `M00.Generic.seedProb_adaptive_joint_mask`. `M00.prob_joint_mask` alone does **not** suffice, because its
`source` is a fixed element (§7, F2).

### 3.4 Application: `Y_{w,ρ}` is uniform on `𝒴_ρ` for every `w` and every `ρ` [PAPER]
Take the blocks in the order `(m, (ρ1,ρ2), p1, p2, g1, g2)`:

| i | coin block `C_i` | `A_i` | surjective because | shift `s_i` depends on |
|---|---|---|---|---|
| 1 | `m ∈ F^{3ℓ+1}` | `obs` | bijective (L-OBS; H1, H2) | – (`εΔ_P(w,ρ)` is constant) |
| 2 | `(ρ1,ρ2) ∈ F²` | identity | trivially | – (`λ(a,b)` constant) |
| 3 | `p1 ∈ F^{m0×κ0}` | `⊕_{c<m0} Pad_{0,set Q0}` | L-PAD per column (H3, H4, H5) | `m` (block 1) |
| 4 | `p2 ∈ F^{κ2}` | `Pad_{2,set S2}` | L-PAD (H3, H4, H5) | `(ρ1,ρ2)` (block 2) |
| 5 | `g1 ∈ F^{m0×K0}` | identity | trivially (H6) | `m, p1` (blocks 1, 3), through `γf1` |
| 6 | `g2 ∈ F^{K2}` | identity | trivially (H6) | `(ρ1,ρ2), p2` (blocks 2, 4), through `γf2` |

Block 4's shift is **nonlinear** in `(ρ1,ρ2)` (the term `ρ1ρ2`). L-TRI allows that; a global affine or rank argument
on the full coin vector would not cover it directly. By L-TRI, `Y_{w,ρ}(c)` is uniform on `𝒴_ρ` for **every**
`w` (satisfying or not) and every `ρ`. Blocks 5 and 6 are the identity on `g1`, `g2` even at `γ = 0`.

### 3.5 Theorem (perfect joint HVZK of `B[Σ]`) [PAPER]
*Simulator.* `S_B` of SPEC §10.2. Its coins are
`C := Seq Rand k × F^{3ℓ+1} × F² × F^{m0×K0} × F^{K2} × (Fin n0 → F^{m0}) × (Fin n2 → F)`, which is finite,
nonempty and independent of `ρ`. Its virtual proof agrees with `Ψ_ρ(t, T, U, f1|set Q0, f2|set S2, U1, U2)` on every
read cell; this is the same table as §3.2 with `y1 := f1|set Q0` and `y2 := f2|set S2`. So
`S_B(x; ρ, t, T, U, U1, U2, f1, f2) = Φ_ρ(t, T, U, f1|set Q0, f2|set S2, U1, U2)`.

*Proof.* For any test, `M00.prob_product` splits the real side over `ρ`:
`Pr_{c,ρ}[test(view)] = avg_ρ Pr_c[test(Φ_ρ(Y_{w,ρ}(c)))]` by (★), and this is
`avg_ρ Pr_{Y←U(𝒴_ρ)}[test(Φ_ρ Y)]` by §3.4. On the simulator side, for fixed `ρ` the restriction
`(f1, f2) ↦ (f1|set Q0, f2|set S2)` is a surjective additive map. By `M00.prob_surjective_addHom` (L-RESTRICT) it
pushes the uniform law forward to the uniform law, so `Pr_{s|ρ}[test(S_B)] = Pr_{Y←U(𝒴_ρ)}[test(Φ_ρ Y)]`. Averaging
with `prob_product` gives equality. Hence `ZeroKnowledge … (fun _ => 0)`. ∎

### 3.6 Alternative composition via M06 (exact per-stage hypotheses) [PAPER]
`M06.prob_view_run_eq` applies with the **core history**, not with the protocol's round order:

- `n = 7` stages with fixed finite types:
  - `Obs_0 = Seq Rand k` (that is, `ρ`);
  - `Obs_1 = F^{3ℓ+1}`;
  - `Obs_2 = F²`;
  - `Obs_3 = Fin n0 → Option (Fin m0 → F)` (`y1`, with `none` off `set Q0`);
  - `Obs_4 = Fin n2 → Option F`;
  - `Obs_5 = F^{m0×K0}`;
  - `Obs_6 = F^{K2}`.
- `Ω = Coins × Seq Rand k`, and `view(c,ρ) := (ρ, t, (T,U), y1, y2, U1, U2)`.
- Simulator stages:
  - `f_0` returns a uniform `ρ`;
  - `f_1`, `f_2`, `f_5`, `f_6` return a uniform coin;
  - `f_3(h, r) := r|set Q0(h_0)` with `r : Fin n0 → F^{m0}`;
  - `f_4` is the analogous restriction to `set S2(h_0)`.
- `proj(h) := (x, h_0, Ans_{h_0}(Ψ_{h_0}(h_{1..6})))`.

*Per-stage hypothesis* (that of `prob_view_run_eq`): for every `i < 7` and every prefix `h` with
`prob(view.restrict i = h) ≠ 0`, the conditional law of stage `i` is the law of `f_i h` on uniform coins.

*Why it holds on every positive-mass prefix.* Stage 0 is uniform and independent of `c`. For `i ≥ 1`, conditioning
on the prefix `(ρ, Y_{<i})` is a mixture over coin prefixes `c_{<i}` in the fibre. For each such `c_{<i}`, the block
`Y_i = A_i c_i + s_i(c_{<i})` is uniform on its codomain, because `c_i` is fresh and `A_i` is surjective (§3.4). A
mixture of identical uniform laws is uniform. The positive-mass prefixes are exactly those in which `y1` and `y2`
have support `set Q0(ρ)` and `set S2(ρ)`; every such prefix has positive mass by L-TRI. Zero-mass prefixes are
excluded by M06 itself. (★) gives `proj ∘ view = π.view`, and `proj ∘ run f` is `S_B`.

*Remark.* This route does not avoid L-TRI: its per-stage hypotheses are L-TRI's conclusion. A hybrid in the
protocol's own round order (one stage per string) is **not** directly usable. For example, the conditional law of
the `G`-string given the earlier strings is not uniform, and the post-γ strings depend on the unrevealed parts of
`u1`. Establishing those conditional laws needs the joint argument anyway.

---

## 4. Named lemmas, with sources and exact hypotheses (deliverable (b))

**L-PAD (pad-first surjectivity at ≤ κ distinct points).** [LEAN]

*Statement.* Let `F` be a field, `β : ℕ → F` and `d` such that `W_j(β_j) ≠ 0` for all `j < d`, and let `κ ≤ 2^d`. Let
`X ⊆ Fin 2^d` have `r := |X| ≤ κ` elements, with points `P_x = L_d(x)` pairwise distinct. Then
`p ↦ (Σ_{i<κ} p_i·basis(β,d,i)(P_x))_{x∈X}`, from `F^κ` to `F^r`, is surjective.

*Source.* `LinearCodes.NovelBasis.prefix_evaluation_surjective beta d κ r (hqm : r ≤ κ) (hm : κ ≤ 2^d) (h : ∀ j < d, (Wpoly beta j).eval (beta j) ≠ 0) points (hinj : Injective points)`.
Its conclusion is `Surjective (encode beta d κ r points)`, and
`encode beta k m D dom c x = Σ_{i<m} c i * (basis beta k i).eval (dom x)` is exactly the map above. It is in the
local `Upstreaming` lib (`Upstreaming/NovelBasisRank.lean`), with axioms `[propext, Classical.choice, Quot.sound]`.

*Facts that matter:*
- No `0 ∉ L` premise is needed (the docstring says "including zero").
- No alignment premise is needed beyond "pads occupy the prefix indices `0..κ−1`". This is the C2 aligned block with
  `L = 0`, which is what the SPEC's pad-first layout is.
- The raw-tuple variant `NovelPadQueries.raw_queries_source_independent` needs the **raw** tuple length `≤ κ`
  (`q ≤ p`), plus `p ≤ 2^r` (choose `r`) and factor `basis(2^r·0) = 1 ≠ 0` (`basis_zero_bits`). Under H5 both forms
  apply.
- Applied per column of `W1` with `d = d0`, `κ = κ0`, `X = set Q0`, and to `W2` with `d = d2`, `κ = κ2`,
  `X = set S2`.

**L-DOM (distinct points).** [LEAN] `LinearCodes.NovelBasis.FFT.affine_domain_injective beta d h offset`, with
`[CharP F 2]` and `h : ∀ j < d, W_j(β_j) ≠ 0`, for **any** offset. Composed with the injective enumeration of `X`,
it gives `hinj`.

**L-OBS (challenge-free bijective mask observation; A1 + A2).**
- [LEAN] `Bizook.Mask.Proofs.observation_bijective` (`[Field F] [CharP F 2]`, premise `0 < k`). `observe` takes no
  challenge.
- [PAPER] **The link A1, not in Lean.** The honest hypercube partial sums of
  `M(X) = tail + Σ_j s_j(X_{j−1})∏_{i≥j}X_i` have compressed coefficients `observe(m)` for **every** `α`.
  - *Proof.* Write `h^M_j(Y) = Σ_{b∈{0,1}^{ℓ−j}} M(α_{<j}, Y, b)`. For a term `i < j`, the suffix product sums to 1
    (only `b = 1…1` survives), giving `Y·R^M_{j−1}`. The term `i = j` gives `s_j(Y)`. A term `i > j` has
    `2^{i−j−1}` copies of `s_i(0)+s_i(1)`, so in characteristic 2 only `i = j+1` survives, with `s_{j+1}(1)`
    (`s_i(0) = 0`). The tail has `2^{ℓ−j}` copies, so it survives only at `j = ℓ`. Hence
    `h^M_j = s_j(Y) + Y·R^M_{j−1} + [j<ℓ]s_{j+1}(1) + [j=ℓ]tail`, and `Σ_b M(b) = s_1(1)`. The only
    challenge-dependent coefficient is `c_1 = m_{j,1} + R^M_{j−1}`, and that one is **not sent**. ∎
  - The existing `Mask.Proofs.compressed_round` concerns the recurrence `roundPolynomial` (`maskRound` with
    `runningMask`), not hypercube sums. A1 is the bridge between the two.
- **A2.** By linearity of hypercube sums and of `compress` in `Q = εP_τ + M`, `T_sc = obs(m) + ε·Δ_P`.
- [COMP] Checked exhaustively over GF(4) for `ℓ = 1, 2` (all `4^4` and `4^7` mask vectors, six `α` each,
  zeros and ones included) and by sampling for GF(16) `ℓ = 3` and GF(8) `ℓ = 2`.

**L-ENC.** [LEAN] `LinearCodes.NovelBasis.encode_add`. With `CharP 2`, `Enc(g) = Enc(u − γf) = Enc(u) + γEnc(f)`.

**L-COMP (completeness identities).** [PAPER; producer R07/R03]

*Statement.* For `Sat x w` and the honest prover, `Rec_α(T_sc) = Q(α) = εE(ab+c) + M(α)` and
`⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`.

*Proof.*
- `Sat` gives `res̃ ≡ 0`, so `Σ_b Q(b) = µ̃`. Then the reconstructed `c_{j,1}` are the true ones, and
  `run_ℓ = Q(α)`.
- Expand `⟨f1,σ1⟩+⟨f2,σ2⟩ = (ρ1+λa_w) + η(ρ2+λb_w) + η²(εEπ + εEλσ + λ²εEc_w + λ²M(α))`.
- Compare with `µ`, using `T = ρ1+λa`, `U = ρ2+λb`, `TU = π + λσ + λ²ab` and `c = c_w + c_pub` (char 2):
  - the first two brackets match by definition;
  - the third: `λ²R + εETU + λ²εEc_pub = λ²εE(ab+c) + λ²M(α) + εEπ + εEλσ + λ²εEab + λ²εEc_pub`, which equals
    `εEπ + εEλσ + λ²εEc_w + λ²M(α)`. ∎
- Only the `µ'` row of the table in §3.2 uses `Sat`. For a non-satisfying `w` the real law differs from `S_B`
  (control NC8).

**L-RESTRICT.** [LEAN] `M00.prob_surjective_addHom`, applied to the restriction map (additive, surjective).

**L-READ (read-cell agreement).** [PAPER; producer M07]

*Statement.* For a `Query` tree in which every path reads only cells of a fixed list `Rd`: if two proof sequences
agree on every cell of `Rd`, then `Query.run` returns the same decision and the same `QueryAnswers`.

*Proof.* Induction on the tree. At `.read j p next`, both sequences give the same answer at `(j,p) ∈ Rd`, so the same
subtree is run, and `Function.update` records the same value. ∎ Repeated reads are absorbed by `Function.update`: one
entry per cell.

**L-TRI.** §3.3 [PAPER]. **M00/M06.** [LEAN]; types in §9.

---

## 5. The specific questions (accounting)

**5.1 Accumulated openings and their correlations across levels.** Every post-γ cell at every level is a component
of the single deterministic map `Post_ρ(U1, U2, σ1)`: all fold messages, all rows of all `O_s` (`s ≥ 1`), and
`v^{(S)}`. The level-0 virtual openings `G1 + γW1` at `Q0` are `Enc_0(U1)` rows. Consequently:

- **All** cross-level correlations sit inside one function `Φ_ρ` of one uniform vector `Y`. Examples:
  - `⟨v^{(S)}, Bas(Q(q))⟩ = z_q`;
  - `O_{s+1}` rows `= Enc(reshape(fold(·)))`;
  - the kernel updates with `ζ`;
  - the `z_q` that combine `G1` and `W1` rows.
- No per-level independence or per-level uniformity is claimed or needed.
- The real and simulated views are both `Φ_ρ` of a uniform `Y`, so every correlation is reproduced exactly.

That per-stage reasoning cannot certify joint privacy is shown concretely by control NC2'' (§6). With one extra `G1`
row, every single cell and **every per-string marginal** has a witness-independent law, yet the joint law depends on
the witness. In the recorded run the smallest leaking set of strings has 6 elements:
`{W1, µ̃, sc1, sc2, G1|G2|µ', O_1}`.

**5.2 Unpadded intermediate oracles `O_s` (s ≥ 1), read freely: confirmed.** They carry no coin and are components of
`Post_ρ(U1,U2,σ1)`. Hence any read set of any `O_s`, including all of it, remains a function of `Y`, and §3.5 is
unchanged. Stronger still, the view stays simulatable if `u1` itself and every intermediate `v^{(s)}` are revealed
(`Y` already contains `U1`). Controls PC1 and PC2 confirm this.

The claim is *not* "levels ≥ 1 may read anything". It holds only because levels ≥ 1 read no `W1`, `G1`, `W2`, `G2`
cell. See 5.3.

**5.3 Pad budgets against distinct reads across levels.** The budget used is: `set Q0` covers **all** distinct rows
of `W1` **or** `G1` read **at any level**, and must have `≤ κ0` rows. Likewise `set S2` covers all distinct cells of
`W2` or `G2`, with `≤ κ2` cells.

- In `B[Σ]` the union is exactly `set Q0` (resp. `set S2`), because only the stage-0 check reads `W1`/`G1` and only
  the final `W2` check reads `W2`/`G2` (H8).
- Repeated positions are harmless. QueryAnswers keeps one entry per cell (L-READ), and L-PAD is stated for the
  distinct set.
- The budget is load-bearing:
  - NC1: two distinct rows with `κ0 = 1` leak.
  - NC3: one extra `W1` row at another level, bringing the union to 3 > `κ0` = 2, leaks.
  - PC3: extra rows at another level that keep the union `≤ κ0` are harmless.
  - NC2: an extra `G1` row with `γ ≠ 0` leaks; with `γ = 0` it does not (NC2').
- Pads at levels `≥ 1` (`κ_s = 0`) are not needed (5.2).

**5.4 Fold challenges known to the verifier.** All challenges, `θ_{s,j}`, `Q_s`, `ζ_s` and `S2` included, are part
of the view and are fixed in §3. The proof is pointwise in `ρ`, so knowledge of `θ` changes nothing. This includes
`θ ∈ {0,1}`, where a fold simply selects a half of `U1`. It also follows that the joint view is witness-independent
for **every** fixed challenge sequence, not only on average.

I make **no** claim for a verifier that chooses challenges adaptively from earlier answers; that is outside HVZK.

**5.5 The view includes every direct message.**
- Every cell of every direct message is in the §7.1 read list: `µ̃`, the `3ℓ` sumcheck cells, `T,U`, `µ'`, `u2`, every
  `(c0,c2)`, and all `N_S` terminal cells. The view therefore contains all of them, and each is a row of the §3.2
  table.
- The result therefore also holds in transcript models in which direct messages are fully visible (ArkLib style).
- **Qualification.**
  - In such a formalization, `W1`, `W2`, `G1` and `G2` must be *oracle* messages.
  - `Π_{ℓ+5}` bundles oracle data (`G1 ‖ G2`) with the direct message `µ'`, so a formalization must split it.
  - If `G1` or `G2` were a fully visible direct message, privacy fails: NC2 is the one-row case.
  - The first post-γ string bundles `u2` (direct) with `O_1` (oracle). Either treatment is safe there (5.2).
  - In the Review contract this is automatic: every string is an oracle and the view is the set of read cells.

**5.6 Zero challenges.**
- No surjectivity in §3.4 depends on a field challenge. The only `ρ`-dependence is through `|set Q0|` and `|set S2|`,
  which H5 bounds for every index tuple.
- `γ = 0` keeps blocks 5–6 the identity.
- `λ = 0`, `ε = 0` and `E = 0` change only shifts.
- Checked at all-zero challenges with all-zero index tuples (maximal repetition), all-ones, `γ = 0`, `λ = 0`, `ε = 0`,
  `E = 0`, `α = 1` and `θ ∈ {0,1}` (§6).

---

## 6. Regression evidence (deliverable (c)) — [COMP], NOT PROOF

`scripts/bsigma_model.py` is my own executable model of `B[Σ]`, written from the SPEC text (§§3–7, 10.2). It does
not import, copy or call `evidence/G03/checks`. `scripts/privacy_check.py` runs the checks; output is in
`scripts/privacy_check.out`: **140/140 PASS**, about 53 s, Python 3.13.2. The output is deterministic; a rerun is
identical apart from timings.

Command: `python3 -I evidence/G03_privacy/scripts/privacy_check.py`

| part | what it checks | method | result |
|---|---|---|---|
| A (11) | A1/A2 mask transcript; completeness identity, `G1 = Enc(u1)+γW1`, `µ'` identity; L-PAD; failure controls | A1/A2: brute force from hypercube sums, interpolating the round polynomials, against `observe` (GF(4) exhaustive). Identities: 112 Sat runs over 7 patterns. L-PAD: exhaustive or sampled sets of rows over GF(8)/GF(16), including domains that contain `0`. Controls: the message-first high-pad block vanishes at `L(x)=0` (C2); dependent `β` makes a normalizer vanish and the map not surjective (H3 is load-bearing) | all pass; `\|X\| = κ+1` never surjective (tightness) |
| B (9) | the model is the SPEC protocol | honest acceptance on 9 schedules; perturbing the last string is rejected 30/30 | pass |
| C (42) | the **two hypotheses of the paper proof**, per schedule × pattern | (C1) real view `= Φ_ρ(Y_real)` with a `Ψ_ρ` whose undefined cells raise on read. (C2) `Y_real` affine in the coins, `(T,U)−(ρ1,ρ2)` coin-free, full row rank, block-triangular with full-rank diagonal blocks `obs`/`Pad`/`Pad`/`id`/`id`. (C3) `S_B = Φ_ρ(restriction)` | all pass |
| D (58) | **exact** complete-view laws `real(w1) = real(w2) = S_B` | coset method: for fixed `ρ` and `(ρ1,ρ2)` (resp. `(T,U)`) the view is affine in the other coins, so its law is a mixture of uniform cosets; RREF images and coset multisets are compared over all `|F|²` pairs | all pass |
| E (16) | controls | negative: NC1 `t0>κ0`; NC2 extra `G1` row (C1); NC2'' marginal/joint; NC3 cross-level `W1` re-read; NC4 `g1` not covering pads; NC5 message-first pads at `0∈L`; NC6 reveal `ρ1`; NC7 reveal `M(α)` with `εE≠0`; NC8 non-Sat witness. Positive: NC2' (`γ=0`); PC1 all of `O_1, O_2` read; PC2 `u1` and every `v^{(s)}` revealed; PC3 cross-level within budget; PC5 pad-first at `0∈L`; PC7 `M(α)` at `ε=0` | all as predicted |
| F (4) | the never-reveal items determined by the honest view | §7 F1 | as predicted |

The schedules cover:
- B0 (`S=1`, `m0=1`);
- `S=1` with `μ0=1`;
- `S=2` with exact reshape;
- `S=2` with zero-padded reshape;
- `S=3` (`m0=4`, zero-padded);
- E-pow2 exact with level-0 **slack** cells;
- `S=3` with an intermediate `μ1 = 0` stage;
- GF(8) with `d = e`, so the domain is the whole field and contains `0`;
- GF(64), `S=3`.

Patterns: random (×3 for `|F| ≤ 16`), zero, ones, repeat, `γ=0`, `λ=0`, `ε=0`, `E=0`, `α=1`, `θ∈{0,1}`.

Lean audit: `Audit.lean` / `Audit.out` (`lake env lean evidence/G03_privacy/Audit.lean`, exit 0, read-only use of
existing oleans). It prints the exact types and the axioms of every cited declaration (§9).

---

## 7. Ledger findings: concrete counterexamples and qualifications (SPEC v2 §10, §19.1 T3)

**No witness leak was found.** Everything below concerns precision or recipe. None changes the verdict.

- **F1 — the "never reveal" list (§10.1) is false as a statement about the honest view.** Concrete instances, all
  [COMP] in Part F and harmless (exact laws equal, Part D):
  - (a) `α_j = 1`: `s_j(α_j) = s_j(1)` is a read cell (`µ̃` for `j=1`, `c_{j−1,0}` for `j ≥ 2`). `α_j = 0`:
    `s_j(0) = 0`.
  - (b) `ε = 0` or `E = eq(τ,α) = 0`: `M(α) = R = Rec_α(T_sc)` is computed from read cells. These events have
    probability about `(ℓ+1)/|F|`.
  - (c) `λ = 0`: `(T,U) = (ρ1,ρ2)`.
  - (d) `c_{j,1}` is always determined (`run_{j−1}+c_{j,2}+c_{j,3}`), so that item is vacuous.

  *Proposed replacement* (a precise criterion): an additional read `r` is safe iff, for every `ρ`, `r` is a function
  of `(x, ρ, Y)`, i.e. `r ∘ Y_{w,ρ}^{-1}` is well defined. Otherwise it must consume a fresh coin dimension, and §3.4
  must be redone. Controls NC6/NC7 show the listed items do leak at generic challenges when added as reads.
- **F2 — the proof recipe "iterate `M00.prob_joint_mask` five times" (§19.1 T3(c)) does not apply as stated.**
  `prob_joint_mask` has a **fixed** `source : B`, and its second block is an identity block with shift
  `shift : A → C`. In `B[Σ]` the pad block for `W1` has a source that depends on the mask block, and the `W2` source
  depends nonlinearly on `(ρ1,ρ2)`. Correct instantiations:
  - L-TRI via `prob_product` + `prob_masked_surjective` (§3.3);
  - or an ordered chain of `prob_adaptive_joint_mask`, whose `source : C → B` may depend on the identity block,
    after first applying the bijective blocks.
- **F3 — the M06 alternative must use the core history.** The core history is `Y`, with `Option`-valued stages for
  the `ρ`-dependent supports (§3.6), not the round order. Its per-stage hypotheses are L-TRI's conclusion, so M06 is
  not a shortcut.
- **F4 — the ZK proof has a soundness-side dependency.** The `µ'` cell needs L-COMP, i.e. sumcheck completeness and
  the L1–L3 identities (producers R03/R07). These belong to the M-chain's dependency list as well as to the
  completeness chain (NC8: a non-Sat witness is distinguishable).
- **F5 — O1 (normalizers) is load-bearing for privacy, not only for codes.** Both L-PAD and L-DOM require
  `W_j(β_j) ≠ 0` for `j < d0` and `j < d2` (Part A, O1 control). The Lean definitions use `inv 0 = 0`, so a failed
  normalizer silently zeroes basis polynomials.
- **F6 — [EST] provenance.** The cited `NovelBasisRank`/`NovelBasisFFT`/`NovelPadQueries` theorems are local
  `Upstreaming`/`Bizook.Model` modules, not pinned z-lean, and I found no entry for them in
  `evidence/G01/REUSE_LEDGER.txt`. Their types and axioms are re-audited in `Audit.out` (std axioms only). The
  coordinator may want them recorded in the ledger before they are labeled [EST].

**Scope qualifications (not defects).**
- (i) HVZK only. A verifier that reads one extra `G1` row (γ ≠ 0) or one extra `W1` row beyond the budget breaks
  privacy, as for B0 (NC2, NC3).
- (ii) The SPEC's alternative layout Q5 (full mask inside `Π_1`) and the small-mask variant D-2 (per-level pads,
  masked fold sumchecks) are **not** covered. D-2 adds fresh coins after γ, which changes `Y`. Q5 changes which
  string carries the mask rows: the same §3 argument is expected to go through with `G1` rows inside `Π_1`, but it
  was not re-derived here.

---

## 8. Remaining obligations (precise statements; no mathematical gap)

| id | statement | status / producer |
|---|---|---|
| G1 | **L-TRI in Lean.** For finite additive groups `C_i, B_i`, surjective `A_i : C_i →+ B_i` and arbitrary `s_i` on earlier blocks, `IOPContract.prob (fun c => E (G c)) = IOPContract.prob E` (n-fold, e.g. over `Fin n`-indexed or nested products) | paper-proved §3.3; derivable from M00; producer M05/A6 |
| G2 | **A1 link in Lean.** For `ℓ ≥ 1` and all `m`, `α`, `j`: `compress(h^M_j) = (observe m).rounds j` with `h^M_j` the hypercube sum of the multivariate `M`, and `Σ_b M(b) = (observe m).initial` | paper-proved §4; producer M01/R03 |
| G3 | **L-COMP in Lean.** `Sat ⇒ Rec_α(T_sc) = Q(α) ∧ ⟨f1,σ1⟩+⟨f2,σ2⟩ = µ` | paper §4; producers R03/R07 |
| G4 | **A5′ (definitional).** Every post-γ string of `B.prover` equals a component of `Post_ρ(u1,u2,σ1)` | definitional once G05 fixes `B.prover`; producer M05 |
| G5 | **L-READ for the contract `Query.run`,** plus the identity (★) | paper §4; producer M07 |
| G6 | **O1.** A fixed `β` with `W_j(β_j) ≠ 0` for `j < max(d0, d2)` (GF(2^128): independence ⇒ normalizers) | producer C00/F04 |
| G7 | **Generic-F lifts** (F07) and Lean data encodings of `𝒴_ρ` and the simulator coins (G05/I02) | producers F07/G05/I02 |

There is no obstruction. Every item has a complete paper argument here, or is definitional.

---

## 9. Reused theorems: exact hypotheses (from `Audit.out`; deliverable (d))

All of them depend only on `[propext, Classical.choice, Quot.sound]`; `compressed_round` uses only
`[propext, Quot.sound]`.

| declaration | hypotheses (verbatim shape) | used for |
|---|---|---|
| `Bizook.Capstone.M00.prob_bijective` | `[Fintype A] [Fintype B] (f) (Bijective f) (event)` | swaps, translations |
| `M00.prob_surjective_addHom` | `[AddGroup A] [AddGroup B] [Fintype A] [Fintype B] (f : A →+ B) (Surjective f) (event)` | L-RESTRICT |
| `M00.prob_masked_surjective` | as above plus a fixed `source : B` | L-TRI step |
| `M00.prob_joint_mask` | `f : A →+ B` surjective, **fixed** `source : B`, `shift : A → C`, `event : B × C → Bool` | not sufficient alone (F2) |
| `M00.prob_adaptive_joint_mask` | `f : C → A →+ B` with `∀u, Surjective (f u)`, `source : C → B`, `shift : A → C` | alternative chain (F2) |
| `M00.prob_product` | `[Fintype A] [Fintype B] (event : A → B → Bool)`, an average over `A` | averaging over `ρ`; L-TRI |
| `Bizook.Capstone.M06.prob_view_run_eq` | `Fintype/DecidableEq (Obs i)`, `Fintype/Nonempty (C i)`, `Fintype/Nonempty Ω`; per-stage `condProb = prob (f i h)` on prefixes with `prob ≠ 0`; any `proj`, `test` | §3.6 route |
| `M06.exists_simulator_of_stagewise` | the same, with `≤ ε i` | (`ε = 0` instance) |
| `LinearCodes.NovelBasis.prefix_evaluation_surjective` | `[Field F] (beta) (k m q) (q ≤ m) (m ≤ 2^k) (∀ j<k, W_j(β_j) ≠ 0) (points : Fin q → F) (Injective points)` | L-PAD |
| `LinearCodes.NovelBasis.FFT.affine_domain_injective` | `[Field F] [CharP F 2] (beta) (n) (∀ j<n, W_j(β_j) ≠ 0) (offset)` | L-DOM |
| `LinearCodes.NovelBasis.encode_add` | `[Field F]` | L-ENC |
| `LinearCodes.NovelBasis.basis_zero_bits` | `basis beta k 0 = 1` | factor premise at `L = 0` |
| `Bizook.Model.NovelPadQueries.raw_queries_source_independent` | `[Field F] [Fintype F]`, `q ≤ p` (raw length), `p ≤ 2^r`, `p ≤ 2^k`, normalizers, factor `basis(2^r·L)(points x) ≠ 0` | raw-tuple form of L-PAD |
| `Bizook.Model.NovelPadPrivacy.highPad_surjective` | as above, plus `Injective points` | `L = 0` instance |
| `Bizook.Mask.Proofs.observation_bijective` | `[Field F] [CharP F 2]`; target `0 < k → Bijective observe` | L-OBS |
| `Bizook.Mask.Proofs.compressed_round` | `[Field F] [CharP F 2]`; recurrence form only (see G2) | context for A1 |

---

## 10. Verified versus unverified

**Verified (by me, this session):**
- the paper proof of §3, together with L-TRI, A1, L-COMP and L-READ;
- the types and axioms of every cited Lean theorem (`Audit.out`);
- [COMP] 140/140 regression checks on an independent model:
  - exact law equality on 9 schedules × up to 10 patterns, including the zero, repeated, `γ=0`, `λ=0`, `ε=0`, `E=0`,
    `α=1` and `θ∈{0,1}` patterns, `0 ∈ L`, zero-padded reshape, E-pow2 slack, a `μ_s = 0` stage, and GF(8),
    GF(16), GF(64);
  - the structural hypotheses (Φ identity; triangular full-rank coin map);
  - negative controls showing that H3, H5, H6, H8, H9 and the pad-first layout are each load-bearing (O1 control,
    NC1–NC5, NC8), and positive controls showing that `O_s` and `u1` may be read freely (PC1, PC2).

**Not verified:**
- any new Lean statement: L-TRI, A1, L-COMP, L-READ and (★) remain formal obligations G1–G5;
- O1 for the concrete GF(2^128) `β`;
- the generic-F lifts;
- layouts Q5 and D-2;
- malicious-verifier or adaptive-challenge privacy;
- compiled (Merkle/FS) hiding;
- that `evidence/G03/checks/g03_rcs_check.py` R3/R4 compute what they claim (I did not audit that code; my checks
  are independent of it, and they agree with its reported outcomes).

## 11. Files

All under `evidence/G03_privacy/`:

| file | content |
|---|---|
| `PRIVACY.md` | this report |
| `scripts/bsigma_model.py` | the independent model of `B[Σ]`, `S_B` and `Φ` |
| `scripts/privacy_check.py` | the checks |
| `scripts/privacy_check.out` | the check output |
| `Audit.lean` | the Lean audit file |
| `Audit.out` | the audit output |

The sha256 values are in `SHA256SUMS`, written after the last edit.
