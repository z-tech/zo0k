# SOUNDNESS_SMALLMASK — knowledge soundness and extractor access for the small-mask family `B^sm[Σ]`

Supporting evidence worker for the technical lead, 2026-11-19, on the coordinator's request after the user chose
**small masks (E00 D-2)**. Extends `SOUNDNESS.md` (full-mask `B[Σ]`, unchanged and still valid for that variant) to
the design in `evidence/G03_smallmask/DESIGN.md`. **Selects nothing; changes no protocol; privacy not reviewed.**

Evidence classes: **[EST]** audited Lean; **[LEAN-SCRATCH]** Lean-checked here, standard axioms, not a repo module;
**[PAPER]** derived here, unreviewed; **[COMP]** brute-force regression on toy fields, **never a proof**.

| input | sha256 |
|---|---|
| `evidence/G03_smallmask/DESIGN.md` (construction analysed) | `4554fca1bcf46817dd4a529d5086b93d95f513f2d245b1bb8c2f61b9349cd21a` |
| `evidence/G03/SPEC.md` (base notation; DESIGN is a delta against it) | `d3c0301d885cd974a634d2954cc1ca85f5e2734f2f04078848d6fd07a2e2a184` |
| `SOUNDNESS.md` (this directory; full-mask analysis reused below) | see `SHA256SUMS` |

## SOUNDNESS_SMALLMASK

### 0. Verdict

**PROVED UNDER NAMED LEMMAS — no obstruction.** For every admissible schedule, `B^sm[Σ]` satisfies the exact Review
`KnowledgeSound R κ` with the **unchanged** extractor `E_B` (decodes `Π_1 = W1` only; no challenges, coins `Unit`,
no `R`), the `nativeState` of the claim chain in §2, and the ledger of §6. The named inputs are those of
`SOUNDNESS.md` §0 (HYP-CA, HYP-FE, HYP-RP, HYP-EQW, O1) plus three design invariants that must be frozen with the
design (**Z-σ2**, **PAD-K**, **LAST-1**, §7). Two of the coordinator's specific questions resolve positively and are
machine-checked or brute-forced:

* **Dropping the per-stage `µ̃`/`ε` is sound, for malicious mask cells too.** The fold mask sums to zero over the cube
  for **every** value of its coins (SM1), so the claim entering a stage does not depend on the committed mask at all
  — **[LEAN-SCRATCH]** `G03RS.SmallMask.sum_mask_eq_zero`, `stage_sum` (any field of characteristic two, any coins,
  any inner-product table, any hidden constant). [COMP SM-A exhaustive on GF(4), SM-B 789,504 (prefix, mask) pairs.]
* **`W2` before the first fold challenge leaves no adaptivity gap.** Every mask cell lives in `W2` (Review round
  `ℓ+3`); every fold round is round `≥ ℓ+5`, and the blinder round follows every fold round —
  **[LEAN-SCRATCH]** `G03RS.SmallMaskSchedule.lam_index`, `fold_index_ge`, `fold_index_lt_blind`. The ordering is
  load-bearing: if the next-round mask cell could be chosen after `θ_j`, a false prefix would reach the next claim for
  **every** `θ_j` [COMP SM-C′: 40/40].

Note on the brief's wording "removes … epsilon": DESIGN keeps the **front-end** `ε` (its ledger has the `1/|F|`
entry; the front-end mask is not sum-zero, `µ̃ = s_1(1)`). What is removed is a per-stage `µ̃`/`ε`, which the
sum-zero mask makes unnecessary. This analysis follows DESIGN.

**Updated per-round ledger** (rounds `ℓ + 4 + Σ_s μ_s + (S−1) + 2`, Lean-checked count; `A := ⌈(1−δ)n⌉ − 1`):

| round | κ (per-prefix case split, this work) | ≤ DESIGN value |
|---|---|---|
| τ, ε, α_j (×ℓ), λ, η | `ℓ, 1, 3, 2, 2` over `|F|` | same (unchanged front end) |
| fold `(s,j)` | `max(e_s(m_s/2^j), 2)/|F|` | `(n_s + 2)/|F|` |
| switch `s < S−1` | `(A_s/n_s)^{t_s}(1 − 1/|F|) + 1/|F|`, `A_s` for the **padded** `K_s` | `(1−δ_s)^{t_s} + 1/|F|` |
| blinders → `γ` | `max(e_{S−1}(1), e_2(1), 1)/|F|` | `(n_{S−1} + n_2 + 1)/|F|` |
| terminal | `max((A_{S−1}/n_{S−1})^{t_{S−1}}, (A_2/n_2)^{t_2})` | `max((1−δ_{S−1})^{t_{S−1}}, (1−δ_2)^{t_2})` |

`e_s(w)` is the correlated-agreement count of HYP-CA (`SOUNDNESS.md` §1.3, owner G03_proximity; `e_s ≤ n_s` under
the proposed ArkLib source). DESIGN's values are valid looser bounds term by term. Compared with full-mask `B[Σ]`:
the `γ` term moves to the end and uses `n_{S−1}` (small) instead of `n_0`, and it now needs CA **only at width 1**
for both pairs, so z-lean `MCA_unique_decoding_bound` (single column, `3δn < d`) or ArkLib relUDR suffice there
without the interleaving bridge T2(i); the fold rows still need interleaved CA at widths `m_s/2^j ≥ 2`.

### 1. The construction as analysed (DESIGN §1–§2)
Front end rounds `1..ℓ+4` unchanged, except `W2` (round `ℓ+3`) also carries the `2μ_s` fold-mask coins of every
stage. `G1, g1, u1` and the pre-recursion `γ` are removed; `W1 = O_0`. Per stage `s`: `μ_s` masked fold rounds (string
`(c0,c2)`, challenge `θ_{s,j}`), then for `s < S−1` a switch (string `O_{s+1}` with `κ_{s+1}` fresh pads per column,
kernel zero on them; challenge `(Q_s, ζ_s)`). Then blinders `G_a ‖ G2 ‖ µ'` (challenge `γ`), then terminal `u_a ‖ u2`
(challenge `(Q_{S−1}, S2)`). Stage polynomial `G(X) = ⟨F_X, k_X⟩ + M_s(X) + c·X_1⋯X_μ`, `c = ⟨f2, σ2⟩`,
`M_s(X) = tail + Σ_j s_j(X_j)∏_{l>j}X_l`, `s_1(Y) = m_1(Y²+Y)`, `s_j(Y) = m_{j,1}Y + m_{j,2}Y²`; the verifier keeps
`run` (initially `µ`), the folded kernel and `σ2 := (∏θ)σ2 + coeff(M_s(θ))` per stage (DESIGN §1 pseudocode).

### 2. (b) Claim chain and state function — [PAPER]; composition [LEAN-SCRATCH]
`D1 := dec^{m0}_{δ0}(W1)`, `D2 := dec_{δ2}(W2)` (now including decoded mask cells `M'_s`). For stage `s`,
`0 ≤ j ≤ μ_s`, with `O_s^{(j)}` the `j`-fold, `k^{(s,j)}` the folded kernel, `c'_s := ⟨D2, σ2^{(s)}⟩` (σ2 at the start of
stage `s`):

`D_{s,j} :≡ D2 ≠ none ∧ ∃v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ PS_{s,j}(v) = run_{s,j}`,
`PS_{s,j}(v) := Σ_{b∈{0,1}^{μ_s−j}} [⟨v_b, k^{(s,j)}_b⟩ + M'_s(θ_{s,≤j}, b) + c'_s·θ_{s,1}⋯θ_{s,j}·b_1⋯b_{μ_s−j}]`.

| after challenge | claim | strings it depends on (all before that challenge) |
|---|---|---|
| τ, ε, α_j, λ | as `SOUNDNESS.md` §3.1 (λ uses only the aux cells of `D2`) | `W1`, sumcheck strings, `W2` |
| η | `C_η :≡ D1, D2 ≠ none ∧ ⟨D1,σ1⟩ + ⟨D2,σ2⟩ = µ` **≡ `D_{0,0}`** (below) | + `(T,U)` |
| θ_{s,j} | `D_{s,j}` | `O_s` (earlier string), `W2`, fold strings |
| `(Q_s, ζ_s)` | `D_{s+1,0}` with kernel `layout(k' + Σ_q ζ_q Bas_s(Q_q))` (zero on fresh pads and reshape tail), `run' = run + Σ_q ζ_q z_q` | + `O_{s+1}` |
| γ | `C_γ :≡ ∃u_a u_2, Close_{δ_{S−1}}(Enc u_a, G_a + γF_{S−1}) ∧ Close_{δ_2}(Enc_2 u_2, G2 + γW2) ∧ ⟨u_a,k'⟩ + ⟨u_2,σ2⟩ = µ' + γ·run` | + `G_a, G2, µ'`; `F_{S−1}` = folded `O_{S−1}` (virtual) |
| terminal | `decision` | all |

**`C_η ≡ D_{0,0}`.** With **Z-σ2** (the initial `σ2` is zero on the mask cells and pads of `W2`), `c'_0 = ⟨D2,σ2⟩`;
by SM1 the mask term of `PS_{0,0}` vanishes and the selector term sums to `c'_0`
(**[LEAN-SCRATCH]** `stage_sum`); with uniqueness, `∃v Close(Enc v, W1)` ⇔ `D1 ≠ none`, `v = D1`. So there is **no
transition** between `η` and stage 0: the claim after `η` is the stage-0 entry claim, and the `η` row is the
unchanged front-end row (degree-2 polynomial `e1 + ηe2 + η²e3`, HYP-FE I4/I5).

**State and laws.** `nativeState(chainBad C)` with `Valid :⇔ Sat(x, E_B Π)`: `empty`, the first-round law
(`afterProver x 0 = false` for every statement and every `Π_1`), `proverMoves` and `full` hold exactly as in
`SOUNDNESS.md` §3.2 — `full` because the last claim is the decision (**[LEAN-SCRATCH]**
`G03RS.terminalLaw_of_chain`), and the contract follows from the round-1 extraction bound plus **local** transitions
(`G03RS.knowledgeSound_of_claimChain`). These lemmas are schedule-independent; `ChainLaw.lean` was re-run unchanged
(`COMMANDS.txt`). The schedule-specific facts are in `SmallMaskSchedule.lean` (round count, ordering).

**Far / malformed objects.** `W1` far ⇒ `D_{0,0}` false, first charged at a fold (CA); `W2` far ⇒ every `D_{s,j}`
false and the chain is first charged at `γ` (`(G2,W2)` not jointly close ⇒ CA); far `O_s^{(j)}` ⇒ fold CA; far
`O_{s+1}` ⇒ the switch's bad event is empty; arbitrary pads, reshape tail and mask cells are absorbed below.

### 3. (a) Extractor
**Unchanged:** `E_B x Π () := wpart(dec^{m0}_{δ0}(Π_1))` (0 on `none`), reading only `Π_1 = W1`; the needed property
is still AGR, proved in `SOUNDNESS.md` §2 from ArkLib `BerlekampWelch.decoder_eq_some` and the local novel-basis
lemmas, with the same qualifications (explicit degree check for exact equality; ArkLib decoder noncomputable). `W1`'s
layout (pad-first `κ0` pads per column, message `w ‖ masks ‖ tail`) is unchanged by DESIGN, so `wpart` is unchanged.
That `W1` is now also `O_0` (folded and spot-checked directly) does not touch `E_B`. Round 1 still pays for
extraction: `¬Sat(x, E_B Π_1) ∧ C_1`, `≤ ℓ/|F|`.

### 4. (c)–(d) Transitions after `η` — [PAPER]

**4.1 Masked fold round `(s,j)`.** Prover string `(c0,c2)`, challenge `θ`; sent `h(Y) = c0 + (run+c2)Y + c2Y²`.
*Prefix-fixed objects:* `O := O_s^{(j−1)}` (from `O_s`, an earlier string, and `θ_{s,<j}`), kernel, `M'_s` and `c'_s`
(from `W2`, round `ℓ+3`, and earlier challenges), `run` (earlier strings), `(c0,c2)` (current string).
**Theorem F^sm.** If `¬D_{s,j−1}`, then `#{θ : D_{s,j}} ≤ max(e_s(m_s/2^j), 2)`.
*Proof.* `D2 = none`: claim false. `O` far: `D_{s,j}` needs `fold_θ O` close ⇒ CA-bad for `(lo, lo+hi)` (HYP-CA).
`O` close to `v`: by F1 (`SOUNDNESS.md` §4) `dec(fold_θ O) = fold_θ v` for every `θ`, so `D_{s,j}(θ) ⇔ h*(θ) = h(θ)` with
`h*(Y) := PS` with `Y` in place of `θ_{s,j}`:
`h*(Y) = Σ_b ⟨fold_Y v, fold_Y k⟩_b + [s_j(Y) + Y·R'_{j−1} + [j<μ]s_{j+1}(1) + [j=μ]tail] + c'·θ_{<j}·Y`
(DESIGN SM2 applied to the decoded coins), a polynomial of **degree ≤ 2** whose coefficients are prefix-fixed, and
`h*(0) + h*(1) = PS_{s,j−1}(v) ≠ run = h(0) + h(1)`. So `h* ≠ h`, at most 2 roots (I01
`FiberConditioning.card_fiber_le_natDegree`). ∎ The mask enters `h*` but cannot help: its coins were fixed before
`θ_{s,1}`; and SM1 (all coins) is what makes `PS_{s,0}` mask-free at stage entry. [COMP SM-C: exact maximum over all
256 messages for `μ ∈ {1,2,3}` at every round `j`, arbitrary mask cells, `c' ≠ 0`, zero challenges; the root term 2
is attained on 43/43 close prefixes and the CA term on 32/33 far prefixes; 0 violations.]

**4.2 Switch `s → s+1` with fresh pads.** Prover string `O_{s+1}`; challenge `(Q,ζ)` with replacement. If
`dec(O_{s+1}) = V` (prefix-fixed, uniqueness at the **padded** `K_{s+1}`), let `v'` be the `K_s` body cells. The
kernel layout is zero on fresh pads and the reshape tail, and the next mask sums to zero (SM1), so
`D_{s+1,0} ⇔ a + Σ_q ζ_q r_q = 0`, `a := ⟨v',k'⟩ + c'_{s+1} + run`, `r_q := Enc_s(v')[Q_q] + F_s[Q_q]`, with `F_s` the
folded stage-`s` word and `c'_{s+1} = ⟨D2, σ2^{(s+1)}⟩` prefix-fixed. Theorem SW of `SOUNDNESS.md` §5.1 applies
verbatim (the hidden constant sits inside `a`; pads and tail never meet a nonzero kernel entry): exact value
`[a=0]·p + (1−p)/|F| ≤ (A_s/n_s)^{t_s}(1−1/|F|) + 1/|F|`. [COMP SM-D: exact max over all 4,096 `v'` with exhaustive
`(Q,ζ)`, and 60 real `O_{s+1}` with random pads, tail and errors through decode + layout; 0 violations.]

**4.3 Blinders → `γ` (N6 with a folded virtual word).**
**Lemma N6′ (exact hypotheses).** Let `C_a = Enc_a(F^{K_a}) ⊆ F^{n_a}` and `C_b = Enc_b(F^{K_b}) ⊆ F^{n_b}` be linear
codes with injective encoders, radii `δ_a, δ_b ∈ ℚ` with unique decoding (`2⌊δn⌋ < n − K + 1`; [EST]
`InterleavedDistance.novelBasis_unique_decoding` at width 1 for the novel-basis RS codes, O1); HYP-CA for each code
at **width 1** with counts `e_a, e_b`. Fix words `G_a, F ∈ F^{n_a}`, `G2, W2 ∈ F^{n_b}`, vectors `k' ∈ F^{K_a}`,
`σ2 ∈ F^{K_b}`, scalars `µ', run` (all prefix-fixed; `F` may be any fixed word, here the fold of `O_{S−1}` by
`θ_{S−1,·}`). Assume **¬D**: there are no `v, v2` with `Close_{δ_a}(Enc_a v, F)`, `Close_{δ_b}(Enc_b v2, W2)` and
`⟨v,k'⟩ + ⟨v2,σ2⟩ = run`. Then
`#{γ ∈ F : C_γ} ≤ max(e_a·[(G_a,F) not jointly close], e_b·[(G2,W2) not jointly close], [both jointly close])`
`≤ max(e_a, e_b, 1)`, and `≤ min(e_a, e_b)` if neither pair is jointly close.
*Proof.* Both jointly close: `F`, `W2` decode to `v`, `D2`; `¬D` gives `⟨v,k'⟩ + ⟨D2,σ2⟩ ≠ run`; uniqueness gives
`dec(G_a + γF) = g_a' + γv`, `dec(G2 + γW2) = g2' + γD2`, so `C_γ` is a root of a degree-1 polynomial with nonzero
slope. A pair not jointly close: `C_γ` forces its combination close ⇒ CA-bad. ∎
`¬D_{S−1,μ}` is exactly `¬D` (with uniqueness), so the round bound is `max(e_{S−1}(1), e_2(1), 1)/|F|`. It needs
`F_{S−1}` single-column (**LAST-1**: the last stage is fully folded, `m_{S−1} = 2^{μ_{S−1}}`, which the schedule
guarantees). For `S = 1, μ_0 = 0` this is B0's γ round with `G1 ↦ G_a`. [COMP SM-E: 120 prefixes in all four classes,
exact max over the adaptive `µ'`; the bound is attained in classes JJ, NJ, JN.]

**4.4 Blinded terminal.** Prover string `u_a ‖ u2` (fixed before the queries). If the linear check fails, reject.
Otherwise `(u_a,u2)` satisfies the aggregate, so by `¬C_γ` they are not both close: `Enc u_a` agrees with
`G_a + γF_{S−1}` on `≤ A_{S−1}` rows or `Enc_2 u2` with `G2 + γW2` on `≤ A_2` rows; which one is prefix-determined.
Hence `Pr ≤ max((A_{S−1}/n_{S−1})^{t_{S−1}}, (A_2/n_2)^{t_2})` (I01 `card_queries_le` on one coordinate). No uniqueness
needed. [COMP SM-F: exact optimum over all `(u_a,u2)`; bound attained.]

**4.5 Repeated positions, zero challenges, sampling.** As `SOUNDNESS.md` §5.2: with replacement only; repeats and
`θ = 0`, `ζ = 0`, `γ = 0` are counted roots. `θ_{s,j} = 0` multiplies the carried constant `c'` by 0 in later claims;
that is a point evaluation of the stage polynomial and is covered by the root count, not an extra loss.

### 5. Composition (e)
`knowledgeSound_of_claimChain` (§2) with `D = wpart ∘ dec` realised by `E_B`, the chain above and the ledger of §0:
round 1 is the only place `R` enters (`¬Sat ⇒ res̃ ≠ 0 ⇒ ℓ/|F|`); every other round is one of the local statements
above or an unchanged front-end row. Soundness corollary: `Pr[accept ∧ ¬Sat(x, E_B Π)] ≤ Σκ`. [COMP SM-G: complete
post-η chain for `S = 1, μ_0 = 1` (masked fold with malicious mask cells → blinders/γ → terminal), greedy-optimal,
far-line and random provers; 848 state-false nodes meet their round bounds, the terminal law holds on all 65,536
leaves, `Pr[accept] ≤` the sum of observed per-round maxima.]

### 6. Source map (deltas from `SOUNDNESS.md` §9)
| step | source | fit |
|---|---|---|
| SM1, stage-entry claim mask-free | **new**, `G03RS.SmallMask.sum_mask_eq_zero`, `stage_sum` (Mathlib `Fintype.prod_sum`, `CharTwo.two_eq_zero`) | [LEAN-SCRATCH]; for M01/R05 |
| masked fold degree ≤ 2, `h*(0)+h*(1)` identity | DESIGN SM2 (paper) + F1/F2 | **new** (R05/C05) |
| fold CA | HYP-CA at widths `m_s/2^j` | G03_proximity (interleaved bridge still needed for widths ≥ 2) |
| switch with pads | Theorem SW (`SOUNDNESS.md`) + layout-zero-on-pads | [PAPER]; PAD-K for uniqueness |
| γ at the end | **N6′** above; HYP-CA at width 1 (z-lean `MCA_unique_decoding_bound` with `3δn < d`, or ArkLib relUDR) | **new** (C05); no interleaving needed |
| terminal | I01 `FiberConditioning.card_queries_le` | applies (one coordinate of a product) |
| schedule facts | **new** `G03RS.SmallMaskSchedule.*` | [LEAN-SCRATCH]; for G05/I02 |
| ToyProblem round games, `certifiedGammaError` | — | not used |

### 7. Design invariants to freeze (not obstructions; each is needed by a step above)
1. **Z-σ2.** The initial `σ2` (front-end batching) is zero on every mask cell and pad of `W2`. Otherwise mask cells
   would enter `C_η` and the `η` row would need re-derivation (they would still be prefix-fixed, but I4 changes).
2. **Mask shape.** `s_1(Y) = m_1(Y² + Y)` exactly (the constraint `s_1(1) = 0` is load-bearing: a general `s_1` sums to
   `s_1(1)`, Lean negative control `sum_mask_general_ne`, COMP SM-A). The verifier's `σ2` update must evaluate
   `M_s(θ)` with this parameterization.
3. **Ordering.** `W2` (all mask cells) before every fold challenge; `O_{s+1}` before `(Q_s,ζ_s)`; `G_a, G2, µ'` after
   every fold challenge and before `γ`; `u_a, u2` before the queries. Lean-checked for the schedule list
   (`fold_index_ge`, `fold_index_lt_blind`); necessity of the first shown by COMP SM-C′.
4. **PAD-K.** A-radius `2δ_s n_s ≤ n_s − K_s` with the **padded** `K_s = chunk + κ_s` at every level (and with the
   larger `K2 = κ2 + 4 + 2Σμ_s`), since uniqueness of `dec(O_{s+1})`, `dec(W2)` and the `A_s` counts use them. The
   kernel layout must be zero on fresh pads.
5. **LAST-1.** The last stage is fully folded, so `F_{S−1}` and `G_a` are single-column (N6′ at width 1).
6. Queries with replacement (I01).

### 8. Verified vs unverified
**Machine-checked:** `SmallMask.lean` (SM1 for every coin value in every characteristic-two commutative ring; cube
sum of the selector; stage-sum identity; negative control) and `SmallMaskSchedule.lean` (round count
`ℓ + 4 + Σμ_s + (S−1) + 2`; `λ`/`W2` at round `ℓ+3`; every fold round `≥ ℓ+5`; blinder after every fold): `lake env lean`
exit 0, axioms within `[propext, Classical.choice, Quot.sound]` (`SmallMask.out`, `SmallMaskSchedule.out`).
`ChainLaw.lean` re-run unchanged (generic). **[COMP]** `scripts/rs_smallmask.py`: 8/8, deterministic (identical
sha256 on two runs). **Not proofs.**
**Paper only (here):** `C_η ≡ D_{0,0}`, Theorem F^sm, the switch-with-pads reduction, N6′ and its proof, the terminal
bound, composition. **Not done:** HYP-CA and bridges; HYP-FE; HYP-RP/HYP-EQW for the new verifier; Lean proofs of
F^sm/SW/N6′/terminal; privacy (separate reviewer); profile numerics with padded `K_s` (DESIGN §5 figures are
floating-point and indicative only).

Files added: `SOUNDNESS_SMALLMASK.md`, `SmallMask.lean/.out`, `SmallMaskSchedule.lean/.out`,
`scripts/rs_smallmask.py/.out`. `SOUNDNESS.md` and all earlier files are unchanged.
