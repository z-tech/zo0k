# Small-mask zero knowledge for the recursive back end: design note and derivations

Author: session `bizook-6b`, 2026-11-19, at the coordinator's request after the user chose small masks
(E00 D-2). Scope: `evidence/G03_smallmask/` only. This is **input for the SPEC owner, not a second
specification**: it is written as a delta against `evidence/G03/SPEC.md` (sha256 `d3c0301d…`), whose
notation it uses.

## 0. Result

**There is no obstruction.** Removing the full-size blinder `G1` and replacing it with small masks
gives a construction, here called `B^sm[Σ]`, with:

- **perfect HVZK** (`ζ = 0`), by the same kind of argument as the full-mask design: one
  block-triangular change of variables over the whole view (§3);
- **the same soundness chain**, with one changed round shape and one moved round (§4);
- **zero-knowledge overhead `1 + o(1)`**: the extra committed cells are the pads, one small aux word
  and one blinder of terminal size (§5).

Evidence classes, in the SPEC's sense: everything in §2 to §4 is **[PAPER]**, written out in full
here. §6 is **[COMP]**: regression over GF(2^8), not a proof. Nothing here is **[EST]**. §7 separates
what is new mathematics from what is Lean work.

The design uses three ingredients, each standard in Zook-style protocols:

1. **Pads at every level.** Every committed oracle `O_s` carries `κ_s ≥ t_s` fresh pad coefficients
   per column, so the rows the verifier reads from it are uniform.
2. **Masked fold sumchecks with sum-zero masks.** Each stage's fold rounds are masked by a
   suffix-selector mask that sums to zero over the cube for every choice of its coins. This needs no
   extra message and no extra challenge.
3. **A blinder only at the last level.** The terminal vector has `N_S ≤ 512` cells; it is opened with
   a B0-style blinder of that size, jointly with the aux word.

## 1. The construction as a delta against SPEC v2

The front end (SPEC §4, rounds `1..ℓ+4`) is unchanged, with one addition to `W2`. After `η` the
state is the hidden claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`, with `µ` public.

**Removed.** `G1`, `g1`, `u1`, and the pre-recursion `γ` round. `W1` itself is `O_0`.

**Added.**

- *Fold-mask cells in `W2`.* For each stage `s` with `μ_s ≥ 1`, the `2μ_s` coins of the mask `M_s` (§2)
  are message cells of `W2`. So `K2 = κ2 + 4 + 2·Σ_s μ_s`. `W2` is still sent at round `ℓ+3`, before
  every fold challenge.
- *Pads on every oracle.* For `s ≥ 1`, `O_s = Enc^{m_s}_s(F^{(s)})`, where column `c` of `F^{(s)}` holds
  `chunk_c(v^{(s)})` and `κ_s` fresh uniform pad coefficients. The kernel is zero on the fresh pads.
  The folded vector `v^{(s+1)} := fold(F^{(s)}) ∈ F^{K_s}` includes the folded pads and is committed in
  full at the next level. Any fixed public placement of the pads is allowed provided **PAD(s)** holds:

  > **PAD(s).** For every column and every set of at most `κ_s` distinct domain points, the map from
  > that column's pads to its codeword values at those points is surjective.

  For the novel basis this is `prefix_evaluation_surjective` for pads at the lowest indices and the
  `highPadHom` lemma for pads at an aligned high index, both already in the repository.
- *Blinded terminal.* After the last stage's folds, the prover sends `G_a := Enc_{S−1}(g_a)`,
  `G2 := Enc_2(g2)` and `µ' := ⟨g_a, k'⟩ + ⟨g2, σ2⟩`, with `g_a ∈ F^{N_S}`, `g2 ∈ F^{K2}` uniform. The
  verifier sends `γ`. The prover sends `u_a := g_a + γ·v^{(S)}` and `u2 := g2 + γ·f2`.

**Changed.** The stage-`s` fold sumcheck runs on the masked polynomial of §2 and carries the aux
claim as a hidden constant, so `u2` is no longer sent before the folds.

**Round schedule after `η`** (stages `s = 0..S−1`):

| round | prover string | challenge |
|---|---|---|
| fold `(s, j)`, `j = 1..μ_s` | `(c0, c2)` of the masked round polynomial | `θ_{s,j} ∈ F` |
| switch `s < S−1` | `O_{s+1}` | `(Q_s, ζ_s)` |
| blinders | `G_a ‖ G2 ‖ µ'` | `γ ∈ F` |
| terminal | `u_a ‖ u2` | `(Q_{S−1}, S2)` |

Rounds: `ℓ + 4 + Σ_s μ_s + (S − 1) + 2`. This is one more than SPEC v2's `ℓ + 5 + Σ_s(μ_s + 1)`.

**Verifier.** It keeps `run` (initially `µ`), the kernel `k` (initially `σ1`) and the aux form `σ2`.

```
for s = 0..S−1:
   for j = 1..μ_s:  read (c0,c2); c1 := run + c2; run := c0 + c1·θ + c2·θ²; k := fold_θ(k)
   σ2 := (∏_j θ_{s,j})·σ2 + (coefficients of M_s(θ_s) on the M_s cells)        // §2
   k' := k_0
   if s < S−1:  for q in Q_s: z_q := Σ_c eqw(θ_s)_c · O_s_row(q)_c
                run := run + Σ_q ζ_q z_q;  k := layout(k' + Σ_q ζ_q Bas_s(Q_s(q)))
read µ', u_a, u2
accept iff  ⟨u_a, k'⟩ + ⟨u2, σ2⟩ = µ' + γ·run
       and  ∀ q ∈ Q_{S−1}:  ⟨u_a, Bas_{S−1}(q)⟩ = G_a[q] + γ·Σ_c eqw(θ_{S−1})_c · O_{S−1}_row(q)_c
       and  ∀ x ∈ S2:       ⟨u2, Bas_2(x)⟩ = G2[x] + γ·W2[x]
```

**Read list.** Front-end scalars as before; each `(c0, c2)`; rows `Q_s` of `O_s` for every
`s = 0..S−1` (rows of `W1` for `s = 0`); `µ'`, `u_a`, `u2`; cells `Q_{S−1}` of `G_a`; cells `S2` of `W2`
and of `G2`. Nothing else.

## 2. The masked fold sumcheck

Fix a stage with `μ ≥ 1` fold bits, oracle columns `F_b` and kernel columns `k_b` for `b ∈ {0,1}^μ`
(top bit first, SPEC §5.4), and the hidden constant `c := ⟨f2, σ2⟩`. Write `F_X, k_X` for the
multilinear extensions in the column index.

**Mask.** Coins `m_1`, `(m_{j,1}, m_{j,2})` for `j = 2..μ`, and `tail`: `2μ` coins. Put
`s_1(Y) := m_1·(Y² + Y)` and `s_j(Y) := m_{j,1}·Y + m_{j,2}·Y²` for `j ≥ 2`, and

    M(X) := tail + Σ_{j=1}^{μ} s_j(X_j)·∏_{l>j} X_l.

This is the SPEC's suffix-selector mask with degree 2 and the single constraint `s_1(1) = 0`.

**Stage polynomial.** `G(X) := ⟨F_X, k_X⟩ + M(X) + c·X_1⋯X_μ`. It has degree at most 2 in each
variable. The prover sends, for round `j`, the coefficients `(c0, c2)` of
`h_j(Y) := Σ_{b ∈ {0,1}^{μ−j}} G(θ_{<j}, Y, b)`.

**Lemma SM1 (sum zero).** In characteristic two, `Σ_{b ∈ {0,1}^μ} M(b) = 0` for every value of the
coins.

*Proof.* The `tail` term contributes `2^μ·tail = 0`. The `j`-th term contributes
`2^{j−1}·s_j(1)`, since the bits before `j` are free and the bits after `j` must all be 1. This is 0 for
`j ≥ 2`, and for `j = 1` it is `s_1(1) = 0`. ∎

So `Σ_b G(b) = Σ_b ⟨F_b, k_b⟩ + c`, which is exactly the stage's incoming claim. No `µ̃` message and no
`ε` challenge are needed. This matters for soundness (§4): the sum is zero for a malicious prover's
committed mask cells too, because it holds for every coin value.

**Lemma SM2 (partial sums).** For `1 ≤ j ≤ μ`,
`Σ_{b ∈ {0,1}^{μ−j}} M(θ_{<j}, Y, b) = s_j(Y) + Y·R_{j−1} + [j<μ]·s_{j+1}(1) + [j=μ]·tail`,
where `R_{j−1} := Σ_{i<j} s_i(θ_i)·∏_{i<l<j} θ_l`.

*Proof.* Term `i < j` survives only for `b = 1…1` and gives `s_i(θ_i)∏_{i<l<j}θ_l·Y`. Term `i = j` gives
`s_j(Y)`. Term `i = j+1` gives `s_{j+1}(1)`. Terms `i > j+1` have a free bit and vanish. The `tail`
term gives `2^{μ−j}·tail`. ∎

**Lemma SM3 (observation bijection).** The mask's contribution to the transmitted coefficients is

    c0 of round j:  s_{j+1}(1) = m_{j+1,1} + m_{j+1,2}   (j < μ),      tail   (j = μ);
    c2 of round j:  m_1   (j = 1),                        m_{j,2} (j ≥ 2).

The map from the `2μ` coins to these `2μ` values is linear, bijective and independent of the
challenges.

*Proof.* By SM2, `Y·R_{j−1}` and the term `c·θ_1⋯θ_{j−1}·Y` affect only the linear coefficient, which
is not sent. Reading off `c0` and `c2` gives the display. Solve in the order `m_1`, then `m_{j,2}`
for each `j ≥ 2`, then `m_{j,1}` from `s_j(1)`, then `tail`. ∎

**After the folds.** The outgoing claim is `⟨v, k'⟩ + M(θ) + c·∏_jθ_j = run`, with `v = fold(F)`. Both
`M(θ)` and `c·∏θ` are linear in `f2` with public coefficients, which is the verifier's `σ2` update.

## 3. Privacy

**Theorem (perfect joint HVZK).** Assume PAD(s) with `|set Q_s| ≤ κ_s` for every `s = 0..S−1`, the
corresponding condition `|set S2| ≤ κ2` for `W2`, and the front-end hypotheses of
`evidence/G03_privacy/PRIVACY.md` §2.3. Then for every satisfying `(x, w)` and every verifier
randomness `ρ`, the honest view of `B^sm[Σ]` has exactly the law of the simulator's output.

**Core vector.** `Y := ( T_sc, (T,U), then for s = 0..S−1: rows of O_s at set Q_s, (c0,c2)_{s,1..μ_s};
W2 cells at set S2; u_a; u2 )`.

**Step 1: `Y` is uniform for every `w`.** Order the prover's coins as

    front masks, (ρ1, ρ2), p_0, M_0, p_1, M_1, …, p_{S−1}, M_{S−1}, p2, g_a, g2,

where `p_s` are the pads of `O_s`. Each block of `Y` is an affine image of one coin block, onto its
range, with a shift that depends only on `w`, `ρ` and earlier coin blocks:

| block of `Y` | its coin block | map | shift depends on |
|---|---|---|---|
| `T_sc` | front masks | bijection (`observe`) | `w`, `ρ` |
| `(T, U)` | `(ρ1, ρ2)` | translation | `w`, `ρ` |
| rows of `O_s` at `set Q_s` | `p_s` | surjective, by PAD(s) per column | `v^{(s)}`: `w`, front masks, `p_{<s}` |
| `(c0, c2)_{s,·}` | `M_s` | bijection, by SM3 | `F^{(s)}` on non-pad cells, and `c`: `(ρ1,ρ2)`, `M_{<s}` |
| `W2` cells at `set S2` | `p2` | surjective | `(ρ1, ρ2)`, all `M_s` |
| `u_a` | `g_a` | translation | `v^{(S)}` |
| `u2` | `g2` | translation | `f2` |

Two points need checking, and both hold by construction:

- *No block's shift uses its own or a later coin block.* The round polynomials of stage `s` do not
  involve `p_s`, because the kernel is zero on the fresh pads of `O_s`; they involve `p_{<s}` through
  `v^{(s)}`. The mask coins `M_s` appear in `W2` (absorbed later by `p2`), in `u2` (absorbed by `g2`)
  and in `σ2`-weighted claims of later stages.
- *Each map is onto its range for every challenge value.* SM3 is challenge-independent, PAD(s) is a
  statement about distinct points, and the translations are trivially bijective. In particular
  `θ = 0`, `ζ = 0` and `γ = 0` need no separate treatment.

A block-triangular map with these properties sends the uniform distribution to the uniform
distribution on the range (`PRIVACY.md` L-TRI; the surjective blocks are handled by
`prob_masked_surjective`, per its finding F2).

**Step 2: every other read cell is a public function `Ψ(x, ρ, Y)`.**

- `run` at every point is computed from `µ`, the `(c0, c2)` values and the `z_q`, and the `z_q` are
  computed from read rows. `µ` is public (a function of `T, U, R`).
- `µ' = ⟨u_a, k'⟩ + ⟨u2, σ2⟩ + γ·run`, using the final claim `⟨v^{(S)}, k'⟩ + ⟨f2, σ2⟩ = run`. That claim
  holds because `(x, w)` satisfies the relation and every honest step preserves it (§2, SPEC §11). This
  is the same completeness dependency as `PRIVACY.md` F4.
- `G_a[q] = Enc(u_a)[q] + γ·(folded row q of O_{S−1})` for `q ∈ Q_{S−1}`, and
  `G2[x] = Enc_2(u2)[x] + γ·W2[x]` for `x ∈ S2`.

**Step 3.** The simulator samples `Y` uniformly from its range and outputs `(x, ρ, Ψ(x, ρ, Y))` by
running the verifier's read program on the resulting virtual proof. Averaging over `ρ` gives the
theorem. ∎

**Simulator `S^sm`** (explicit, witness-free, no rejection): sample `T_sc`, `(T,U)`, one uniform row
vector in `F^{m_s}` per distinct position of each `Q_s`, each `(c0, c2)`, the `W2` cells at `S2`, `u_a`
and `u2`; compute `run`, `σ2`, `k'` as the verifier does; set `µ'`, the `G_a` cells and the `G2` cells by
the formulas of Step 2. Cost: the verifier's work plus `O(Σ_s m_s t_s + t_{S−1}·N_S + t2·K2)`.

**What changed relative to the full-mask argument.**

- Accumulated openings are handled level by level: each level's read rows are absorbed by that
  level's own pads. This is why the order `p_0, M_0, p_1, M_1, …` matters.
- **Intermediate oracles now have a read budget.** In the full-mask design `O_s` could be read
  freely; here reading any row of `O_s` outside `Q_s` leaks (control N5). The budget is per level and
  does not accumulate: `|set Q_s| ≤ κ_s`.
- `PRIVACY.md` F5 (the normalizer condition O1 is needed for pad surjectivity) now applies to every
  level's code, not only to levels 0 and 2.

## 4. Soundness consequences

The extractor `E_B` is unchanged: it decodes `Π_1 = W1` only. The front-end rows `τ, ε, α_j, λ, η` are
unchanged. `D1 := dec(W1)`, `D2 := dec(W2)`, with `D2` now also carrying decoded mask cells `M'_s`.

**State chain after `η`.** For stage `s` and `0 ≤ j ≤ μ_s`, with `O_s^{(j)}` the `j`-fold of `O_s`:

    D_{s,j} :≡ D2 ≠ none ∧ ∃ v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)})
               ∧ Σ_{b ∈ {0,1}^{μ_s−j}} [ ⟨v_b, k^{(j)}_b⟩ + M'_s(θ_{≤j}, b) + c'·θ_1⋯θ_j·b_1⋯b_{μ_s−j} ] = run_{s,j},

that is, the partial-sum claim for the polynomial `G'` of §2 built from the decoded data. Here
`k^{(j)}` is the `j`-fold of the kernel and `c' := ⟨D2, σ2⟩` with `σ2` as at the start of the stage. `D_{0,0}` is the front end's claim `C_η`. After the last
fold the chain continues with `C_γ` and then the decision.

**Per-round bounds.**

| round | bound | argument |
|---|---|---|
| fold `(s, j)` | `(n_s + 2)/|F|` | As `G03_review_v2` §2.1. In the close case the true round polynomial of `G'` has degree at most 2 and is fixed before `θ_{s,j}`, because `O_s` and `W2` are. Its values at 0 and 1 sum to the true partial sum, by SM1 applied to `M'_s`. |
| switch `s < S−1` | `(1 − δ_s)^{t_s} + 1/|F|` | As `G03_review_v2` §2.2. The hidden term `⟨D2, σ2⟩` is fixed by the prefix and appears on both sides. Pad cells of `O_{s+1}` are unconstrained and the kernel is zero on them. |
| `γ` | `(n_{S−1} + n_2 + 1)/|F|` | The two-code lemma N6 applied to the pairs `(G_a, F_{S−1})` and `(G2, W2)`, where `F_{S−1}` is the folded word of `O_{S−1}`. It is a fixed function of strings sent before `γ`. |
| terminal | `max((1 − δ_{S−1})^{t_{S−1}}, (1 − δ_2)^{t_2})` | As the B0 terminal: `u_a` and `u2` are fixed before the queries. |

**Ledger.** `(ℓ, 1, 3^{×ℓ}, 2, 2)/|F|`, then per stage `μ_s × (n_s + 2)/|F|` and, for `s < S−1`,
`(1 − δ_s)^{t_s} + 1/|F|`; then `(n_{S−1} + n_2 + 1)/|F|`; then the terminal maximum. Compared with
SPEC v2, the only change is that the `γ` term moves to the end and uses `n_{S−1}` instead of `n_0`,
which is smaller. The fold, switch and terminal terms have the same form, with the padded `K_s`.

**Points that must not be changed.**

- *The sum-zero mask is what removes the `ε` round.* With a general mask and a sent `µ̃` but no
  `ε`, a prover with a false claim can commit a mask whose sum compensates and pass every check. SM1
  rules this out because the sum is zero for every committed value. If the SPEC owner prefers the
  front end's pattern (`µ̃`, then `ε`), that is also sound and private, at one more round per stage.
- *`W2` must be sent before the first fold challenge*, since the mask cells must be fixed before
  `θ`. It is (round `ℓ+3`).
- *`G_a, G2, µ'` after all fold challenges and before `γ`; `u_a, u2` before the queries;
  `O_{s+1}` before `(Q_s, ζ_s)`.*
- *Queries stay with replacement* (`SOUNDNESS.md` qualification 5).
- *Decoding radius.* Pads raise `K_s` to `chunk + κ_s`; A-radius and the switch margin
  `2δ_s n_s ≤ n_s − K_s` must be stated for the padded `K_s`.

The chain law of `G03_recursive_soundness/ChainLaw.lean` is about a generic chain of claims and does
not depend on which claims they are, so it should apply unchanged. I did not re-run it against this
chain.

## 5. Costs

Formulas, in field cells. `K_s` is the padded column dimension and `N_S = K_{S−1}`.

- **Oracle length:** `m0·n0 + n2 + Σ_{s=1}^{S−1} m_s n_s + n_{S−1} + n2` (the last two are `G_a`, `G2`).
- **Non-oracle messages:** `3ℓ + 3 + 2Σ_s μ_s + 1 + N_S + K2`.
- **Distinct reads:**
  `Q ≤ 3ℓ + 3 + 2Σ_s μ_s + Σ_{s=0}^{S−1} m_s t_s + 1 + N_S + K2 + t_{S−1} + 2t2`.
- **Prover coins:** `3ℓ + 3 + Σ_s (m_s κ_s + 2μ_s) + κ2 + N_S + K2`.
- **Prover work:** one level-0 encoding instead of two; otherwise as SPEC §12.3, plus `Enc(n_{S−1}, N_S)`
  for `G_a`.

**Overhead.** Relative to the same protocol without privacy, the extra committed cells are the pads
(`κ_s` per column at each level), the aux word and the two terminal blinders. With `κ_s ≈ t_s` these
total `O(Σ_s m_s t_s·(n_s/K_s) + n_{S−1} + n2)`, which is independent of `N` up to the number of
levels. So the overhead is `1 + o(1)`, against about 2 for the full mask.

**Illustration at `N = 2^20`** (`m = 16` everywhere, unique-decoding radii, per-round query target
`2^-102`; computed with floating-point logs, so indicative only):

| | full mask, SPEC Profile E′ | small mask |
|---|---|---|
| stages `(K, n, t)` | (65536, 2^19, 123), (8192, 2^15, 151), (512, 2^11, 151) | (65536, 2^19, 123), (4220, 2^15, 124), (402, 2^11, 138) |
| terminal | 512, in the clear | 402, blinded |
| reads | 10,656 | about 7,200 |
| oracle cells | 17,337,060 | about 8,950,000 |

The small-mask column does not impose exact power-of-two reshapes (see below), which is why its
levels are shorter. The exact-rational recomputation belongs to the owner of `g03_params.py`.

**Verifier shortcut (efficiency only).** SPEC's exact E-pow2 condition cannot hold at every level
once pads are added, since `chunk + κ_s` is not a power-of-two multiple. The proof-dependent work
stays independent of `N` if each level stores the folded previous *body* by exact power-of-two
reshape and treats the pad cells and their carried images as a separate small region of
`O(κ_s)` cells, on which the kernel is handled densely. That costs `O(κ)` per query point per level.
I have not specified this layout in detail or tested it; it affects no security argument.

## 6. Regression evidence [COMP]

`scripts/smallmask_check.py` (stdlib Python, deterministic, about 0.5 s; output in
`scripts/smallmask_check.out`). It implements the back end of §1 over GF(2^8) with monomial-basis
Reed–Solomon codes, treating every transmitted cell as an affine form in the prover's coins, so
equality of laws is decided by exact linear algebra.

| check | result |
|---|---|
| M1 | the fold mask sums to zero over the cube for all coins, `μ = 1..4` |
| M2 | the coin-to-`(c0,c2)` matrix is invertible and identical across challenges (`μ = 3`) |
| K1 | 147 completeness and `Ψ` identities hold as identities of affine forms |
| Z1 | the view's law is equal for two messages with the same public data: 4 schedules × 5 challenge patterns (random, all-zero, repeated positions, all-ones folds) |
| S1 | the core cells have full rank in all 20 cases, so `Y` is uniform and `view = Ψ(Y)` |
| N1–N6 | each removed protection changes the law: no fold masks, unblinded terminal, too few pads at level 0 or level 1, one extra row at level 0 or level 1 |

Limits: it tests the back end with an arbitrary fixed aux message, not the front end; the front end
is unchanged and is covered by the existing G03 checks and by the composition argument of §3. It
uses pads at low coefficients only and toy sizes. It does not test soundness.

## 7. What remains, classified

**New mathematics, done here on paper.** SM1, SM2, SM3; the triangular order of §3; the soundness
delta of §4.

**Lean work (no open mathematics).**

| obligation | natural owner |
|---|---|
| SM1–SM3 as a degree-2 instance of the mask algebra (this is G02's A9 specialized, with the extra constraint `s_1(1) = 0`) | M01 |
| PAD(s) at every level, for the chosen pad placement | C08 |
| Triangular uniformity with `2S + 5` blocks | M04/M05, via M00 as in `PRIVACY.md` §3.3 |
| "Real view `= Ψ(Y)`", including the final-claim identity | M07, with R03/R07 |
| Masked fold-round lemma (degree-2 compression with hidden constant) | R05/C05 |
| `γ` lemma with a folded virtual word | C05, same statement as N6 |

**Choices for the SPEC owner or technical lead.**

- Pad placement per level and the kernel layout for the verifier shortcut (§5).
- Sum-zero masks (default here) versus `µ̃` and `ε` per stage (§4).
- Whether the last stage folds before the blinded terminal (`μ_{S−1} ≥ 1`) or not.
- Whether to keep `B[Σ]` (full mask) as a second admissible instance of the family or only as the
  reviewed reference.

**Not covered.**

- No Lean. No exact-rational profile. No re-run of `ChainLaw.lean` against the new chain.
- HVZK only, as before.
- Compiled layer: with small masks, Merkle paths of every level's oracle reveal sibling hashes of
  unread padded rows, so the leaf-hiding question that existed for `W1` now exists at every level.
- The Zook Nov-16 revision is still unread. This design follows the outline of Zook's code switching
  (pads, small sumcheck masks, a base case at the end) but imports none of its statements.
