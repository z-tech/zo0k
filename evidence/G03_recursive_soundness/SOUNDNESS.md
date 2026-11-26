# G03_recursive_soundness — round-by-round knowledge soundness and extractor access for `B[Σ]`

Supporting evidence worker for the technical lead, 2026-11-19. **This file selects nothing and changes no protocol.**
It derives, for the SPEC v2 family `B[Σ]` exactly as written, the Review-contract knowledge-soundness argument against
malformed and adaptive provers, and says precisely which steps are proved here (on paper, or Lean-checked scratch),
which rest on named lemmas owned elsewhere, and which are only regression-tested.

Evidence classes as in the handoff: **[EST]** audited Lean; **[LEAN-SCRATCH]** Lean-checked here, standard axioms, not a
repo module; **[PAPER]** derived here, unreviewed; **[COMP]** brute-force regression on toy fields, **never a proof**.

## Inputs read (sha256)

| object | path | sha256 |
|---|---|---|
| SPEC v2 analysed | `evidence/G03/SPEC.md` (snapshot `snapshots/SPEC.md.d3c0301d`) | `d3c0301d885cd974a634d2954cc1ca85f5e2734f2f04078848d6fd07a2e2a184` |
| | (at session start the file was `64849fae…0d0ee`; the later edit relabelled evidence classes and added §0.1/§19 without changing §5–§8; the handoff table still lists `0e1b594a…`) | |
| contract | `Review/IOPContract.lean` | `1d8c608a…9b6402` |
| G04 skeleton | `evidence/G04_prep/NativeRoute.lean` / `DOSSIER.md` | `7ccfc81c…f65466` / `799ce8db…3173` |
| I01 | `Bizook/Capstone/Work/I01.lean` | `afff69c5…211d05ea` |
| B0 ledger | `evidence/G03_soundness/ANALYSIS.md` | `be93f869…fe10` |
| reuse ledger | `evidence/G01/REUSE_LEDGER.txt` | `d63dc6b0…fb30` |
| RCS checks | `evidence/G03/checks/g03_rcs_check.py` / `.out` (R5, R6) | `467d2dfe…c5aa` / `8bc0de32…dde2` |
| handoff | `evidence/HANDOFF_TECH_LEAD.md` | `c28591a7…ed6a45a3` |
| ArkLib BW | `.lake/packages/Arklib/ArkLib/Data/CodingTheory/BerlekampWelch/{BerlekampWelch,Sorries}.lean` @ 51a35e41 | `e60e958d…884a` / `75cae272…644d` |
| local decoding | `Upstreaming/InterleavedDistance.lean` | `23114711…45a3` |

Full hashes of everything produced here: `SHA256SUMS`. Commands: `COMMANDS.txt`.

---

## 0. Verdict

**PROVED UNDER NAMED LEMMAS.** For every admissible schedule `Σ`, `B[Σ]` satisfies the exact Review
`KnowledgeSound R κ` with

* the named extractor `E_B x Π () := wpart(dec^{m0}_{δ0}(Π_1))` (`0` on `none`), coins `Unit`, reading only `Π_1`,
  no challenge, no `R`;
* the state `nativeState` of the claim chain of §3 (false before the first challenge for every statement);
* the per-round errors of §8,

provided the following named inputs hold (none is assumed true here; each has a producer):

| name | statement (precise in §1.3) | owner / status |
|---|---|---|
| **HYP-CA(s,w)** | correlated agreement for the affine line on `C_s^{⋈w}` at radius `δ_s`: at most `e_s(w)` bad θ, with `e_s(w) ≤ n_s` | **G03_proximity** (proposed source ArkLib `rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq`, bridges T2(i)–(iv) open) |
| **HYP-FE** | the B0 front-end algebra: MLE-nonzero (R02), `Σ_b Q' = ε·res̃'(τ) + s'_1(1)` (A1/R03), compressed-cubic reconstruction I7 (R05), λ-elimination I5 and batching I4 (R07/R08) | inherited (G02 review, G03_soundness), [REV]/[PAPER] |
| **HYP-RP** | the Review `Query` verifier's bit equals the §7.2 `ok` on arbitrary strings | P01 / I03 |
| **HYP-EQW** | `z_q` (eqw-weighted row of `O_s`) equals row `Q_q` of the μ_s-times folded word `F_s` | algebra, P01/R05 (one induction) |
| **O1** | `W_j(β_j) ≠ 0` for the chosen β (needed by every [EST] novel-basis lemma) | C00/F04 |

Everything else — extractor agreement (§2), the state function and its three laws (§3), the fold, switch, terminal and
γ transitions against adaptive messages (§4–§6), and the composition into the contract (§7) — is **proved here on
paper**, and the generic composition step is **Lean-checked** (`ChainLaw.lean`, std axioms only). No obstruction was
found. Four qualifications (§10) matter for freezing: the ArkLib BW decoder is noncomputable; the γ and fold `κ` are
only as good as HYP-CA's interleaved bridge; sampling must stay **with replacement**; E_B needs an explicit degree check.

**Explicit error ledger** (per Review round; all rational; `A := ⌈(1−δ)n⌉ − 1`, so `A/n < 1−δ`):

| round | κ (this work, per-prefix case split) | ≤ SPEC §8.5 value |
|---|---|---|
| τ | `ℓ/|F|` | same |
| ε | `1/|F|` | same |
| α_j (×ℓ) | `3/|F|` | same |
| λ, η | `2/|F|` each | same |
| γ | `max(e_0(m0), e_2(1), 1)/|F|` | `(1+n0+n2)/|F|` |
| fold `(s,j)` | `max(e_s(m_s/2^j), 2)/|F|` | `(n_s+2)/|F|` |
| switch `s<S−1` | `(A_s/n_s)^{t_s}(1−1/|F|) + 1/|F|` | `(1−δ_s)^{t_s} + 1/|F|` |
| terminal | `max((A_{S−1}/n_{S−1})^{t_{S−1}}, (A_2/n_2)^{t_2})` | `max((1−δ_{S−1})^{t_{S−1}}, (1−δ_2)^{t_2})` |

The SPEC's values are valid (looser) upper bounds of these; either column satisfies the contract. Under HYP-CA with
`e_s ≤ n_s` the left column is at most the right column term by term.

---

## 1. Setting

### 1.1 Objects (SPEC §3–§7)
`Close^m_δ(c, y) :⇔ ∃T, |T| ≥ n(1−δ), rows of c and y agree on T`; `dec^m_δ(y)` = the unique `V` with
`Close^m_δ(Enc^m V, y)`, else `none`. A-radius `2δ_s n_s ≤ n_s − K_s` gives `2⌊δn⌋ < d = n − K + 1`, hence uniqueness
at every width (**[EST]** `LinearCodes.InterleavedDistance.novelBasis_unique_decoding`, hyps `0<K`, `K ≤ 2^k`,
`K ≤ n`, O1, injective points; `distance a + distance b < n − K + 1 → a = b`; no column factor).
`e := ⌊δn⌋`, `need := n − e = ⌈n(1−δ)⌉`, `A := need − 1`: a word is close iff its best agreement is `≥ need`, so
**not close ⇔ every codeword agrees on `≤ A < (1−δ)n` rows**.

### 1.2 What the contract quantifies (and why it matters here)
`KnowledgeSound` (Review §3): `∃ C E state, ∀ x n P₁ P₂, Pr[¬R(x, E(glue)) ∧ state_{n+1} | ¬state^{AP}_n] ≤ κ_{n+1}`.
`P₁` outputs the prefix **including the earlier challenges `ρ_1..ρ_n`, chosen adversarially** (any finite law), and
`P₂` writes all later strings after seeing `ρ_{n+1}`. Consequences used throughout:
* every bound below is **worst case over the prefix** — no argument may use randomness of an earlier challenge
  (e.g. "γ ≠ 0 w.h.p.", "the queries `Q_s` are distinct", "the kernel is generic"). None does;
* later strings enter the event only through `E`; `E_B` reads `Π_1` only, so `E_B(glue …) = E_B(Π_1)` for every
  `n ≥ 0` (**[LEAN-SCRATCH, G04]** `glue_apply_lt`).

### 1.3 Named hypothesis HYP-CA(s, w) (imported; not derived here)
For `u_0, u_1 ∈ (F^w)^{n_s}` **not jointly** `δ_s`-close (i.e. the `2w`-wide word `[u_0|u_1]` is far from `C_s^{⋈2w}`):
`#{θ ∈ F : Close^w_{δ_s}(·, u_0 + θu_1)} ≤ e_s(w)`. This is *correlated agreement* (CA). It is implied by any MCA
bound for the same line: if `[u_0|u_1]` is far, every `T` on which the combination is a codeword restriction has some
`u_j` that is not, so the CA-bad set is inside the MCA-bad set. Hence ArkLib `mcaError(AffineLineGenerator, C, δ) ≤ ε`
yields `e_s(w) ≤ ε·|F|` once bridge T2(i) (event and closeness conventions, sup over pairs) is shown. Proposed:
`e_s(w) ≤ n_s` from `ProximityGap.rs_mcaError_le_of_le_relUDR` (hyps `0 < δ`, `δ ≤ relUDR(RS)`, `SampleableType F`)
and `ProximityGap.mcaError_interleaved_eq` (hyp `0 < t`). For `w = 1` z-lean `LinearCodes.MCA_unique_decoding_bound`
(ℓ = 2, hyp `3δn < d`, stricter than A-radius) gives `e ≤ max(nδ,1)+1 ≤ n`. **Owner: G03_proximity.**

---

## 2. (a) Extractor `E_B` and the decoder property it needs  — [PAPER], decoder theorems [EST]

### 2.1 The property actually needed
**(AGR)** `∀ Π V, dec^{m0}_{δ0}(Π_1) = some V → E_B(x, Π, ()) = wpart(V)`.

Only this direction enters the proof: `Valid :⇔ Sat(x, E_B …)`, and the round-1 bound is needed only under `¬Valid`
(§7). When `dec(Π_1) = none`, every front-end claim is false (each has a `D1 ≠ none` conjunct) and `E_B`'s output is
irrelevant; if it happens to satisfy `R`, the event `¬R ∧ …` is only smaller. The SPEC's stronger equality
`E_B = wpart ∘ dec` (with `0` on `none`) is **not needed for soundness**; it is a B01/C07 cleanliness property.

### 2.2 Sufficient decoder condition, and proof of AGR
Per column `c`, run `Dec_col(y_c, e)` with **any radius `e` such that `⌊δ0 n0⌋ ≤ e` and `2e < n0 − K0 + 1`**.
Required of `Dec_col`: **(DC) completeness** — if `p` has `deg p < K0` and `dist(p(L_0), y) ≤ e` then `Dec_col(y) = p`.

*Proof of AGR.* Let `dec(Π_1) = some V` with agreement set `T`, `|T| ≥ n0(1−δ0)`. For each column,
`dist(Enc V_c, y_c) ≤ n0 − |T| ≤ ⌊δ0 n0⌋ ≤ e` (integers). `Enc V_c = p_c(L_0)` with
`p_c = Σ_i V_{c,i} X_i`, `deg p_c < K0` (**[EST]** `NovelBasis.message_natDegree_lt`, hyps `0<K`, `K ≤ 2^k`, O1). `L_0`
is injective (**[EST]** `FFT.affine_domain_injective`). By (DC), `Dec_col(y_c) = p_c`. The rows of `T` satisfy every
column, so a common-agreement check `≥ n0(1−δ0)` (if present) passes. `NovelCoefficients(p_c) = V_c` by
**[EST]** `FFT.message_polynomial_injective` (hyps `K ≤ 2^k`, O1). So `E_B = wpart(V)`. ∎

(DC) is **[EST]** for ArkLib's decoder: `BerlekampWelch.decoder_eq_some` (51a35e41; audited here, `SourceAudit.out`,
axioms `[propext, Classical.choice, Quot.sound]`) with hypotheses `2e < n − k + 1`, `k ≤ n`, `Injective ωs`,
`p.natDegree < k`, `Δ₀(f, p∘ωs) ≤ e`. Under A-radius, `e = ⌊δ0 n0⌋` meets `2e ≤ 2δ0 n0 ≤ n0 − K0 < n0 − K0 + 1`.
**Applies as is.**

### 2.3 Full equality (SPEC §8.1 as written)
Add to `E_B` an **explicit check `deg f_c < K0`** and the common-agreement check `≥ n0(1−δ0)`. Then a non-default
output gives polynomials of degree `< K0`, which are novel-basis messages (**[EST]**
`NovelBasisRank.prefix_span_degreeLT`, `K ≤ 2^k`), agreeing with `Π_1` on a common set of size `≥ n0(1−δ0)`; so
`Close^{m0}` holds and by uniqueness the output is `wpart(dec Π_1)`. ∎
*Why the explicit degree check:* ArkLib exports `hammingDist_le_of_decoder_eq_some` (distance only) but **no lemma that
`decoder = some p → p.natDegree < k`** (true algebraically via `natDegree_solutionToQ/E`, not stated). The SPEC's
"deg `f_c < K0` or FAIL" is correct if implemented as a check.

### 2.4 Access, inputs, and what is *not* used
`E_B` uses `Π_1` only (cells `x·m0 + c`), no statement data beyond types, no coins (`C = Unit`), no challenge, no `R`,
no other string. Intermediate oracles `O_s`, `W2`, `G1`, `G2` are decoded **only inside analysis claims**.
`dec` (Classical) appears only in claims. ToyProblem's `chooseRelaxedWitness` / `gamma_round_game_bound` are not used.

### 2.5 Computability caveat (policy, not soundness)
ArkLib's `BerlekampWelch.decoder` is `noncomputable`: its `linsolve` is `if h : ∃ x, A x = b then some (Classical.choose h)`
(`Sorries.lean`; no `sorry` despite the file name). The SPEC lists `Classical.choose` as "not acceptable as the
efficient extractor". ArkLib's correctness proofs use `linsolve` only through `linsolve_some`/`linsolve_none`
(checked by reading `Existence.lean`, `BerlekampWelch.lean`), so a Gaussian-elimination solver with the same two
properties would carry the proof — but ArkLib does not parametrize the solver: **adapter = restate `decoder` over a
solver argument and replay `decoder_eq_some` (new, mechanical)**. Coordinator decision: accept the noncomputable
decoder as the Lean definition (paper algorithm = BW/Gao) or require the adapter.

### 2.6 Regression [COMP] (`scripts/rs_checks.py`, X1)
Independent BW (own Gaussian elimination) + common check + novel-basis conversion vs brute-force `dec`:
**exhaustive** over all 65,536 two-column words for GF(4) codes `(n,K,δ) = (4,1,3/8), (4,2,1/4)`, all 4,096 words of
GF(8) `(4,2,1/4)`; 9,060 sampled/adversarial words (per-column-close-but-interleaved-far, boundary `e`, `e+1`,
one-column errors) over GF(8)/GF(16), `m ∈ {2,4}`, `K ∈ {2,3}`: **equal on every word; AGR holds without the common
check** (the no-check variant "extracts" on 3–55% of the `dec = none` words, depending on the code — harmless by §2.1,
but it breaks exact equality). Negative control: radius `e = 1 <
⌊δn⌋ = 2` misses 200/376 decodable words (the radius window is load-bearing); `e = 3 = ⌊(n−K)/2⌋ > ⌊δn⌋` stays exact.

---

## 3. (b) The state function across all rounds  — [PAPER]; composition [LEAN-SCRATCH]

### 3.1 Claim chain (one claim after every challenge; each a total function of the prefix, arbitrary strings)
`D1 := dec^{m0}_0(Π_1)`, `D2 := dec_2(W2)`; `O_0 := G1 + γW1` (rows), `Y2 := G2 + γW2`;
`O_s^{(j)}` = `O_s` folded by `θ_{s,1..j}`; `k^{(s,j)}`, `run_{s,j}` = the verifier's kernel and running value (§7.2,
computed from the strings, not only from read cells); `Ok2 :≡ Close_{δ2}(Enc_2 u2, Y2)` (u2 in the first post-γ string).

| after challenge | claim `C` (prefix-determined) | strings it depends on |
|---|---|---|
| τ | `D1 ≠ none ∧ res̃_{x,wpart D1}(τ) = 0` | Π_1 |
| ε | `D1 ≠ none ∧ ε·res̃'(τ) + s'_1(1) = µ̃` | Π_1, Π_2 |
| α_j | `D1 ≠ none ∧ Σ_{b} Q'(α_{≤j}, b) = run_j` | Π_1..Π_{2+j} |
| λ | `D1, D2 ≠ none ∧ Φ'(λ) = 0` | + W2 |
| η | `D1, D2 ≠ none ∧ ⟨D1,σ1⟩ + ⟨D2,σ2⟩ = µ` | + (T,U) |
| γ | `C_γ :≡ ∃v1 v2, Close(Enc v1, O_0) ∧ Close(Enc_2 v2, Y2) ∧ ⟨v1,σ1⟩+⟨v2,σ2⟩ = µ'+γµ` | + G1, G2, µ' |
| θ_{s,j} | `D_{s,j} :≡ Ok2 ∧ ∃v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ Σ_b⟨v_b, k^{(s,j)}_b⟩ = run_{s,j}` | O_s (an earlier string), fold msgs, u2 |
| (Q_s, ζ_s), `s<S−1` | `D_{s+1,0}` with `O_{s+1}`, `k̂ = reshape(k' + Σζ_q Bas_s(Q_q))`, `run' = run + Σζ_q z_q` | + O_{s+1} |
| terminal | `C_k :≡ decision(x, Π, ρ)` | all |

"∃v" is enough; uniqueness (§1.1) makes `v` the decoding but is not part of the claim.

### 3.2 State and the three laws
Bad events `bad_0 := C_1`, `bad_j := ¬C_j ∧ C_{j+1}`; state
`afterVerifier x i := [0<i] ∧ (Sat(x, E_B Π) ∨ ∃j<i, bad_j)`, `afterProver x i := [0<i] ∧ (same on the i-prefix)`
(G04 `nativeState`).
* **empty / first-round law:** `[0<i]` makes `afterVerifier x 0` and `afterProver x 0` false for **every** statement and
  every `Π_1` — consistent with the contract-wide fact `afterProver_zero_eq_false` **[LEAN-SCRATCH, G04]**. Round 1
  therefore pays for extraction: its event is `¬Sat(x, E_B Π_1) ∧ C_1`.
* **proverMoves:** `Sat(x, E_B Π)` depends on `Π_1` only, and `bad_j` for `j < i` on the `(j+1)`-prefix; appending
  `Π_{i+1}` changes neither (**[LEAN-SCRATCH, G04]** inside `nativeState`).
* **full:** needs `TerminalLaw`: `decision = true → Valid ∨ ∃j, bad_j`. **For any claim chain whose last claim is the
  decision this is automatic** (take the first index `i` with `C_i` true: `i = 1` gives `bad_0`, else
  `bad_{i−1} = ¬C_{i−1} ∧ C_i`). No protocol fact (no S05 content) is needed.
  **[LEAN-SCRATCH, new]** `G03RS.terminalLaw_of_chain` in `ChainLaw.lean`.

### 3.3 Reduction to local transitions **[LEAN-SCRATCH, new]**
`G03RS.hbound_of_chain` / `G03RS.knowledgeSound_of_claimChain`: the contract `KnowledgeSound R κ` follows from
1. `C_k = decision`;
2. **round 1:** `¬R(x, D(Π_1)) → Pr_{ρ_1}[C_1] ≤ κ_1`;
3. **every later round, every prefix:** `C_n(prefix) = false → Pr_{ρ_{n+1}}[C_{n+1}] ≤ κ_{n+1}` —
   no `¬Valid`, no "no earlier bad event" hypothesis;
4. `0 ≤ κ`.
Extractor `fun x Π _ => D x (Π 0)`, coins `Unit`. Proof: G04 F3 (copied verbatim) + the two lemmas; axioms
`[propext, Classical.choice, Quot.sound]` (`ChainLaw.out`). So SPEC §8.4's precondition "¬Valid, no earlier bad event"
is only needed at round 1; every other row is a **local** statement about one round.

### 3.4 Far and malformed oracles
* `Π_1` far: `D1 = none` ⇒ all front-end claims false; the chain is first charged at γ (W1 far ⇒ `(G1,W1)` not jointly
  close ⇒ CA, §6).
* `O_0` far, or any `O_s^{(j)}` far: `D_{s,j}` false; a later fold that becomes close is a CA event (§4); a switch or
  terminal that "repairs" it is a spot-check event (§5) — in both lemmas "far" and "close with a false kernel claim"
  are handled by the same case split, without assuming any honest structure.
* `O_{s+1}` far: `D_{s+1,0}` is false for **every** `(Q_s, ζ_s)` (the switch round's bad event is empty), and the next
  fold round starts from a far word.
* malicious reshape tail: the cells of `dec(O_{s+1})` beyond index `K_s` meet only zero kernel entries (§5.1).
* `Ok2` false: every post-γ claim is false; only the terminal can make the chain true, through `S2` (§5.3).

### 3.5 Link γ → post-γ **[PAPER]**
For every first post-γ string (any `u2`): `D_{0,0} ⇒ C_γ` (take `v1 := v`, `v2 := u2`; char 2:
`Σ⟨v,σ1⟩ = µ'+γµ+⟨u2,σ2⟩ ⇔ ⟨v,σ1⟩ + ⟨u2,σ2⟩ = µ'+γµ`). No uniqueness used. So the first post-γ round is charged as
`¬D_{0,0} ∧ C_next` and §4/§5 apply with `run_{0,0} = µ'+γµ+⟨u2,σ2⟩`. [COMP X8b: 136 prefixes with `D_{0,0}`, 0 violations.]

---

## 4. (c) Fold round `(s, j)`  — [PAPER]

Prover string: `(c0, c2)` (plus `u2` if first post-γ string). Challenge `θ ∈ F` (zero allowed).
Let `O := O_s^{(j−1)}` (width `w' = m_s/2^{j−1}`), `lo`/`hi` its first/second `w'/2` columns,
`fold_θ(O) = lo + θ(lo + hi)`, `k := k^{(s,j−1)}`, `run := run_{s,j−1}`, sent `h(θ) := c0 + (run+c2)θ + c2θ²`.

**Prefix-fixedness.** `O` is fixed by `O_s` (string of switch `s−1`, or `G1, W1` and γ for `s = 0`) and
`θ_{s,<j}` — all before θ; `k` by the front-end challenges, earlier `Q, ζ, θ`; `run` by earlier strings and
challenges; `(c0, c2)` by the current string. Strings after θ are written by `P₂` and occur in no claim up to
`D_{s,j}`, and not in `E_B`. So every polynomial below has **coefficients fixed before θ**.

**Lemma F1 (decoding commutes with folding).** If `dec(O) = v` then `dec(fold_θ O) = fold_θ(v)` for **every** θ.
*Proof.* Rows of `O` and `Enc(v)` agree on `T`; folding is row-wise and `Enc` is linear per column, so
`fold_θ O` agrees with `Enc(fold_θ v)` on the same `T`; uniqueness at width `w'/2`. ∎ [COMP X2a: 3,840 pairs, 0 violations]

**Lemma F2 (sumcheck identity).** `h*(θ) := Σ_{i<w'/2} ⟨fold_θ(v)_i, fold_θ(k)_i⟩` has degree ≤ 2 (product of two
affine-in-θ vectors) and `h*(0) + h*(1) = Σ_b ⟨v_b, k_b⟩`; the sent `h` satisfies `h(0)+h(1) = run` for **every**
`(c0, c2)` (the verifier sets `c1 := run + c2`). ∎

**Theorem F.** For every prefix with `¬D_{s,j−1}`:
`#{θ : D_{s,j}} ≤ max(e_s(w'/2), 2)`, hence `Pr_θ ≤ max(e_s(w'/2), 2)/|F| ≤ (n_s + 2)/|F|`.
*Proof* (case split on the prefix, which determines the case):
* `¬Ok2`: `D_{s,j}` false.
* `O` far (`dec(O) = none` ⇔ `[lo|hi]` far ⇔ `[lo|lo+hi]` far, an invertible column map preserving row-wise code
  membership): `D_{s,j}` requires `fold_θ O` close ⇒ θ is CA-bad for `(u_0,u_1) = (lo, lo+hi)` ⇒ `≤ e_s(w'/2)` θ (HYP-CA).
* `dec(O) = v`, `Σ⟨v_b,k_b⟩ ≠ run`: by F1, `D_{s,j}(θ) ⇔ h*(θ) = h(θ)`; by F2, `h*(0)+h*(1) ≠ h(0)+h(1)`, so
  `h* − h` is a nonzero polynomial of degree ≤ 2 with prefix-fixed coefficients ⇒ `≤ 2` roots
  (**[EST]** I01 `FiberConditioning.card_fiber_le_natDegree`, `embed = id`; or Mathlib `Polynomial.card_roots'`). ∎

The SPEC's `(n_s+2)/|F|` is the sum of the two cases; the max is enough because the case is prefix-determined.
Both terms are attained [COMP X3: exact maximum over **all** 256 messages `(c0,c2)` per prefix — the root term 2 is
attained on 40/40 close prefixes; on far line-structured prefixes the adversary attains the full CA count (> 2) on 39,
so the CA term cannot be dropped]. R5 in `g03_rcs_check` is consistent.

---

## 5. (d) Query rounds

### 5.1 Switch `s → s+1` (`s < S−1`) — [PAPER]
Prover string: `O_{s+1}` (width `m_{s+1}`, unpadded). Challenge `(Q, ζ) ∈ (Fin n_s)^{t_s} × F^{t_s}`, uniform
product, **with replacement**, zero allowed. Before it: `F := O_s^{(μ_s)}` (single column), `k' := k^{(s,μ_s)}`,
`run := run_{s,μ_s}`, all prefix-fixed; `¬D_{s,μ_s}` assumed.

*Reshape identity.* If `dec(O_{s+1}) = V` (prefix-fixed), let `v' := flat(V)[0..K_s)`. The kernel
`reshape(k̂ ‖ 0)` vanishes beyond `K_s`, so `Σ_b⟨V_b, reshape(k̂)_b⟩ = ⟨v', k̂⟩` **whatever the tail cells of `V`**.
With `z_q = F[Q_q]` (HYP-EQW) and `⟨v', Bas_s(x)⟩ = Enc_s(v')[x]`:
`D_{s+1,0} ⇔ a + Σ_q ζ_q r_q = 0`, with `a := ⟨v',k'⟩ + run` (prefix-fixed) and `r_q := Enc_s(v')[Q_q] + F[Q_q]`.

**Theorem SW.** For every prefix with `¬D_{s,μ_s}` and every `O_{s+1}`:
`Pr_{Q,ζ}[D_{s+1,0}] = [a = 0]·p + (1 − p)/|F| ≤ (A_s/n_s)^{t_s}(1 − 1/|F|) + 1/|F|`, where
`p := Pr_Q[∀q, r_q = 0] = (|agree(Enc_s v', F)|/n_s)^{t_s}` (0 if `O_{s+1}` is far).
*Proof.* Fix `Q`. If some `r_q ≠ 0`, the affine form in `ζ ∈ F^{t_s}` is nonzero (the coefficient of `ζ_q` is `r_q`;
repeated positions only repeat equal coefficients), so exactly `|F|^{t_s−1}` roots. If all `r_q = 0`, the event is
`a = 0`. Now `a = 0` forces `¬Close_{δ_s}(Enc_s v', F)`: if `F` were close to `Enc_s v'`, uniqueness makes `v' = dec(F)`,
and `¬D_{s,μ_s}` with `Ok2` gives `⟨dec F, k'⟩ ≠ run`, i.e. `a ≠ 0` (if `¬Ok2` both claims are false). So `a = 0` ⇒
agreement `≤ A_s` ⇒ `p ≤ (A_s/n_s)^{t_s}` (independent uniform positions; **[EST]** I01
`FiberConditioning.card_queries_le`, `B = agreement set`, `b = A_s`, `ι = Fin t_s`). ∎
Only uniqueness is used (not the "margin" `2δn ≤ dist`); the bound is **strict** `< (1−δ_s)` per query.
[COMP X4a: exact max over **all** 4,096 next-level messages, exhaustive `(Q,ζ)`, `t = 1`: the closed form above
equals the brute-force count for every message (so the analysis is exact, not just an upper bound); the refined bound
`83/128 = (5/8)(15/16)+1/16` is attained in X7 (greedy prover, far `O_0`); X4b: 63 adversarial `O_{s+1}` through the real
decode + zero-padded reshape path with a nonzero tail, `t = 2`, all 16,384 `(Q, ζ)` incl. repeats, 0 violations.]

### 5.2 Repeated positions, zero challenges, sampling law
* With replacement, `Pr[all t queries in a set of size a] = (a/n)^t` exactly; repeats are counted and only make
  reads cheaper. `ζ_q = ζ_{q'}` on a repeated position cancels that pair in `k̂` — this is inside the root count above,
  not an extra loss.
* `ζ = 0`, `θ = 0`, `γ = 0` are ordinary counted roots.
* **Without replacement is not covered**: I01's lemma is stated for product coins `ι → R₀` ("Sampling without
  replacement is a different coin space and is not covered"). The numbers would be smaller (X6 table:
  `C(a,t)/C(n,t) ≤ (a/n)^t`), but a new lemma would be needed. The SPEC samples with replacement; keep it.

### 5.3 Terminal round — [PAPER]
Prover string: `v^{(S)}` (and `u2` if first post-γ string). Challenge `(Q, S2) ∈ (Fin n_{S−1})^{t_{S−1}} × (Fin n_2)^{t_2}`.
**Theorem T.** For every prefix with `¬D_{S−1,μ}` and every `v^{(S)}`:
`Pr[accept] ≤ (A_{S−1}/n_{S−1})^{t_{S−1}}` if `Ok2`, and `≤ (A_2/n_2)^{t_2}` if `¬Ok2`; hence `≤ max(…)`.
*Proof.* `Ok2` and `v^{(S)}` are prefix-fixed (u2 lies in an earlier or the current string). By HYP-RP, accept implies the
§7.2 checks. `¬Ok2`: every `S2` position must lie in `agree(Enc_2 u2, Y2)`, of size `≤ A_2`. `Ok2`: if
`⟨v^{(S)}, k'⟩ ≠ run` reject; otherwise `v^{(S)} ≠ dec(F)` or `F` is far (else `D` held), so `Enc v^{(S)}` agrees with
`F` on `≤ A` rows (uniqueness) and every `Q` position must lie there. Marginal of a product: one coordinate only. ∎
[COMP X5: exact max over all 4,096 terminal vectors for `(t,t2) ∈ {(1,1),(2,1),(2,2),(3,2)}`, product formula
cross-checked by brute force over `(Q,S2)` 66 times; bounds attained (`5/8`, `25/64`).]

---

## 6. γ round (bridge from the front end) — [PAPER], depends on HYP-CA for two codes

Prover string `G1 ‖ G2 ‖ µ'`; challenge `γ ∈ F`. Assume `¬C_η` (prefix).
**Theorem G.** `#{γ : C_γ} ≤ max(e_0(m0), e_2(1), 1)`; in case both pairs far, `≤ min(e_0, e_2)`.
*Proof* (case split on the prefix: are `[G1|W1]`, `[G2|W2]` jointly close?).
* both jointly close: `W_i` close, so `D1, D2 ≠ none` and `¬C_η` gives `⟨D1,σ1⟩+⟨D2,σ2⟩ ≠ µ`; by uniqueness
  `dec(O_0) = g1' + γD1`, `dec(Y2) = g2' + γD2`, so `C_γ` is a root of a degree-1 polynomial with nonzero slope: `≤ 1`.
* pair `i` not jointly close: `C_γ` needs `G_i + γW_i` close ⇒ CA-bad ⇒ `≤ e_i`. ∎
The SPEC's `(1+n0+n2)/|F|` (MCA_0 ∪ MCA_2 ∪ Root, analyst's N6) is a valid looser bound. [COMP X8a: 160 prefixes in all
four classes, exact max over the adaptive `µ'`; the CA term is attained with an adversarial slope `µ`; 0 violations.]
Note: no list-size term arises (unique decoding), so ArkLib `certifiedGammaError` (whose `Λ.toNat` maps `⊤ ↦ 0`) is
neither needed nor used.

---

## 7. (e) Composition: the extracted witness and the contract — [PAPER] + [LEAN-SCRATCH]

Instantiate `knowledgeSound_of_claimChain` (§3.3) with `D := wpart ∘ dec^{m0}_0` realised by `E_B` (AGR), the chain of
§3.1 (`C_k := decision`), and κ of §0:
* **round 1 (the "hit" on the R1CS relation):** `¬Sat(x, E_B Π_1)`. If `D1 = none`, `C_1` is false. Else
  `E_B = wpart(D1) = w'` (AGR) and `¬Sat(x, w')` ⇔ the residual vector is nonzero (F03 `sat_iff_residualMLE_eq_zero`
  **[EST]**, generic lift F07) ⇒ `res̃_{x,w'}` is a nonzero multilinear polynomial of total degree `≤ ℓ` (HYP-FE, R02)
  ⇒ `Pr_τ[C_1] ≤ ℓ/|F|` (**[EST]** Mathlib `MvPolynomial.schwartz_zippel_totalDegree`, `S = univ`). This is the only
  place `R` appears; it is where AGR is load-bearing (with a mismatched decoder, `¬Valid` and `C_1 ≡ true` could
  coexist and round 1 would have error 1).
* **ε … η:** local transitions with prefix-fixed nonzero polynomials of degree 1, 3, 2, 2 (HYP-FE; each `¬C_n` gives
  `D_i = none` ⇒ `C_{n+1}` false, or the nonzero coefficient: `res̃'(τ) ≠ 0`; `ĥ ≠ h*` via I7; `Δ = Q'(α)+R ≠ 0` via I5;
  `(e1,e2,e3) ≠ 0` via I4 since `e1 = e2 = 0` forces `(T,U) = (T*,U*)` and `e3 = Φ'(λ) ≠ 0`). Root counts: I01
  `card_fiber_le_natDegree`. None uses `¬Valid` or an earlier bad event.
* **γ, folds, switches, terminal:** Theorems G, F, SW, T.
* `C_k = decision` by definition; `TerminalLaw` automatic.

Result: `KnowledgeSound R κ` with `E_B`, `C = Unit`, `nativeState(chainBad C)`. Soundness corollary (sum over rounds):
`Pr[accept ∧ ¬Sat(x, E_B Π)] ≤ Σ_r κ_r` for every malicious prover. [COMP X7: a complete post-γ mini-chain
(fold → switch with padded reshape → fold → terminal, GF(16)) played by greedy-optimal, random-malformed and far-line
adaptive provers; 79,584 state-false nodes each meet their round bound exactly computed over the fresh challenge;
all 1,048,576 leaves satisfy the terminal law; `Pr[accept] ≤ Σ` of observed per-round maxima.]

---

## 8. Error ledger (explicit; exact rationals; κ ≥ 0; independent of x)

Rounds in order `τ, ε, α_1..α_ℓ, λ, η, γ`, then for each stage `s = 0..S−1`: `μ_s` fold rounds, then switch (`s<S−1`) or
terminal (`s = S−1`):

```
κ = ( ℓ, 1, 3,…,3, 2, 2, max(e_0(m0), e_2(1), 1) ) / |F|
    ‖ for s: ( max(e_s(m_s/2), 2), …, max(e_s(1), 2) ) / |F|                       (μ_s entries, widths m_s/2^j)
    ‖ for s < S−1: (A_s/n_s)^{t_s}·(1 − 1/|F|) + 1/|F|
    ‖ terminal: max( (A_{S−1}/n_{S−1})^{t_{S−1}}, (A_2/n_2)^{t_2} ),       A := ⌈(1−δ)n⌉ − 1
```
Under HYP-CA with `e_s ≤ n_s`: `κ_γ ≤ max(n0,n2)/|F|`, `κ_fold ≤ n_s/|F|` (`n_s ≥ 2`). The SPEC §8.5 ledger
(`(1+n0+n2)/|F|`, `(n_s+2)/|F|`, `(1−δ)^t + 1/|F|`, `max((1−δ)^t, …)`) dominates term by term and is equally valid; the
tightening changes `Σκ` by about `(n_2 + 1 + 2Σμ_s)/|F|` and changes no §13 verdict. SPEC §0's "front end `(4ℓ+6)/|F|`"
reads as `4ℓ+5` plus γ's `+1` (§8.5 per round is `ℓ+1+3ℓ+2+2 = 4ℓ+5`); the per-round list is what the contract uses.

---

## 9. Source-theorem map (each bound → exact source, hypotheses, fit)

| step | source (exact) | hypotheses | applies as is? |
|---|---|---|---|
| composition | G04 `knowledgeSound_of_firstMessage_badEvents` (scratch); **new** `G03RS.terminalLaw_of_chain`, `hbound_of_chain`, `knowledgeSound_of_claimChain` (scratch) → I01 `knowledgeSound_of_fiber` **[EST]** | `0 < rounds`, `0 ≤ κ`, Fintype/Nonempty `Rand` | yes (Lean-checked); scratch must become an I05/G06 module |
| E_B reads Π_1 only under adaptive continuations | G04 `glue_apply_lt` (scratch) | — | yes |
| AGR | ArkLib `BerlekampWelch.decoder_eq_some` | `2e < n−k+1`, `k ≤ n`, injective points, `deg p < k`, `Δ₀ ≤ e`, `NeZero n` | yes for the noncomputable decoder; computable version = **adapter (new)** |
| AGR (code side) | local `NovelBasis.message_natDegree_lt`, `FFT.message_polynomial_injective`, `FFT.affine_domain_injective`, `NovelBasisRank.prefix_span_degreeLT` | `0<K ≤ 2^k`, O1 | yes, given O1 |
| uniqueness (all rounds) | local `InterleavedDistance.novelBasis_unique_decoding` / `unique_decoding` | `K ≤ 2^k`, `K ≤ n`, O1, injective points, `dist_a + dist_b < n−K+1` | yes (A-radius ⇒ `2⌊δn⌋ < n−K+1`) |
| τ | Mathlib `MvPolynomial.schwartz_zippel_totalDegree`; F03 `sat_iff_residualMLE_eq_zero` | `p ≠ 0`; MLE-nonzero (R02, **new**) | yes + R02 |
| ε, α, λ, η, fold root, γ root | I01 `FiberConditioning.card_fiber_le_natDegree` (or Mathlib `Polynomial.card_roots'`) | nonzero, degree bound, prefix-fixed | yes (inside F3's per-prefix `prob`) |
| fold / γ proximity | **HYP-CA** ← ArkLib `rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq` (or z-lean `MCA_unique_decoding_bound` for width 1 only, `3δn < d`) | see §1.3 | **no — G03_proximity bridges** (CA ⊆ MCA shown here) |
| fold commutation (F1), sumcheck identity (F2) | — | — | **new**, elementary |
| switch: query part | I01 `FiberConditioning.card_queries_le` | `|B_i| ≤ b` fixed before queries; product coins | yes, on the `Q` coordinate |
| switch: ζ part, mixed product | Mathlib `schwartz_zippel_totalDegree` (total degree 1) or a direct `|F|^{t−1}` count | nonzero affine form | **new small counting lemma** (fiber over `Q`, then over `ζ`) |
| terminal | I01 `FiberConditioning.card_queries_le` on one coordinate of `(Q, S2)` | as above | yes + trivial marginal adapter (**new**) |
| I01 `condProb_triple_queries_le` | (KS-level lemma for a pure query challenge) | challenge must be `ι → R₀` | **not directly**: our challenges are products; use the fiber core inside F3 |
| ToyProblem `gamma_round_game_bound`, `spotcheck_round_game_bound`, `certifiedGammaError` | — | event contains `chooseRelaxedWitness` (challenge-dependent relation) / `Λ.toNat` | **not used** (inadmissible / unnecessary) |
| Binius `BinaryBasefold/Soundness/*` (inspected) | FRI-style fiber folds over domain cosets | — | not applicable (column fold of interleaved words differs) |

---

## 10. Qualifications and discrepancies (for the lead; none blocks)

1. **Decoder computability (policy).** §2.5: ArkLib's BW decoder uses `Classical.choose` inside `linsolve`. Either accept
   it as the Lean definition of `E_B`'s per-column decoder or require the solver-parametrized adapter.
2. **Degree check.** E_B must check `deg f_c < K0` explicitly (ArkLib does not export the degree bound). AGR does not need
   it; exact equality does.
3. **Common-agreement check** is not needed for KS (AGR); it is needed for the SPEC's exact equality. Radius: any
   `e ∈ [⌊δ0n0⌋, (n0−K0)/2]` works; `e < ⌊δ0n0⌋` breaks AGR (X1d).
4. **HYP-CA is the only external probabilistic input of the recursion.** If T2(i) fails for interleaved widths, z-lean
   covers only width-1 lines (the last fold of each stage, W2's line) and at the stricter radius `3δn < d`.
5. **Sampling law.** Keep queries with replacement (I01). A switch to without replacement needs a new lemma.
6. **SPEC wording.** §8.4's header precondition "¬Valid, no earlier bad event" is only needed at round 1 (§3.3);
   §8.4 switch row "agreement ≤ (1−δ)n (margin 2δn ≤ dist)": uniqueness alone gives the strict `≤ A < (1−δ)n`; the
   fold and γ rows may use max instead of sum; "∃ v (unique)" needs no uniqueness clause; §0's `(4ℓ+6)` vs §8.5's
   `4ℓ+5` (+1 at γ). None changes a frozen formula's validity.
7. **HYP-EQW / HYP-RP** are definitional-algebra obligations (P01/I03/R05), stated explicitly because Theorems SW and T
   consume them.

---

## 11. Verified vs unverified

**Verified (machine):**
* `ChainLaw.lean` (copy of G04 F3 + three new lemmas): `lake env lean` exit 0, axioms `[propext, Classical.choice,
  Quot.sound]` for `terminalLaw_of_chain`, `hbound_of_chain`, `knowledgeSound_of_claimChain`.
* `SourceAudit.lean`: exact types and axioms of ArkLib `BerlekampWelch.decoder_eq_some`,
  `not_exists_of_decoder_eq_none`, `hammingDist_le_of_decoder_eq_some` (new to the ledger), `decoder`/`linsolve`
  bodies, `rs_mcaError_le_of_le_relUDR`, `mcaError_interleaved_eq`, local `InterleavedDistance.*`, `NovelBasis.*`,
  I01 lemmas; all standard axioms only.
* `scripts/rs_checks.py`: 17/17 [COMP] checks, deterministic (two runs, identical sha256). **Not proofs.**

**Proved on paper here (unreviewed):** AGR and exact equality (§2), the chain and laws (§3), F1, F2, Theorem F,
Theorem SW, Theorem T, Theorem G, link §3.5, composition §7, the ledger §8.

**Not verified / not done here:** HYP-CA and its bridges (G03_proximity); HYP-FE algebraic identities (inherited);
HYP-RP, HYP-EQW; O1 for a concrete β; any Lean proof of Theorems F/SW/T/G; the computable-decoder adapter; privacy
(G03_privacy); compiled security; Profile numerics (V04).

## 12. Files
`SOUNDNESS.md` (this), `ChainLaw.lean/.out`, `SourceAudit.lean/.out`, `scripts/rs_lib.py`, `scripts/rs_checks.py/.out`,
`snapshots/SPEC.md.d3c0301d`, `COMMANDS.txt`, `SHA256SUMS`. Nothing outside `evidence/G03_recursive_soundness/` was
written.
