# G03_proximity — proximity and consistency bounds for recursive code switching (unique decoding)

Supporting evidence for the technical lead, 2026-11-19. Scope: E00 **U-E3** (fold / code-switch rounds with batched
consistency checks) and **U-E4** (interleaved proximity-error factor). Out of scope: privacy (`evidence/G03_privacy/`),
extractor access (`evidence/G03_recursive_soundness/`). Nothing here selects or changes the protocol. Labels:
**ESTABLISHED** = library theorem, type and axioms audited at the pins; **LEAN-SCRATCH** = proved in a scratch file
under this directory (std axioms, not a repo module, not integrated); **NEW-PROVABLE** = paper proof below plus
brute-force regression (regression is NOT proof); **OBSTRUCTION** = the cited route fails for a stated reason.

## 0. Inputs (sha256)

| input | sha256 | note |
|---|---|---|
| `evidence/G03/SPEC.md` (v2, PROPOSED) at analysis time | `93d05350…6fa44e070` → `snapshots/SPEC.v2.snapshot.md` | the handoff quoted `0e1b594a…`; the file changed three times during this task (`64849fae…` at start) |
| `evidence/G03/SPEC.md` latest seen | `d3c0301d…e2a184` → `snapshots/SPEC.v2.latest.md` | §8.4/§8.5 rows are identical to the analysis snapshot (diffed). Profile E′ and §19.1 T1/T2 were added. |
| `evidence/G03/checks/g03_params.py` (latest) | `22d4fcc4…e162d` → `snapshots/g03_params_latest.py` | stage builder only; every ledger is recomputed here |
| `evidence/G03/checks/g03_rcs_check.py` R5/R6 (read) | `0a777245…1909` (snapshot) | live file is now `467d2dfe…` |
| `evidence/E00/E00.md` / `e00_costs.py` | `cc0a7194…4e0364` / `43bc2ecf…8dd6` | read-only import of `cs_budgeted` in `prox_ledger.py` |
| pins | ArkLib `51a35e41`, z-lean `d6202f1f`, Lean 4.35.0 | `.lake/packages/{Arklib,sumcheck}` |

All hashes are in `snapshots/SHA256SUMS`.

## 1. Bottom line

1. **U-E4 is resolved by a theorem, and the factor is 1.** ArkLib proves that affine-line MCA is *invariant* under
   row-wise interleaving: `ProximityGap.mcaError_interleaved_eq` (`0 < t` only). It specializes
   `CoreDefinitions.mcaError_moduleInterleavedCode_eq_of_card_le`, which holds for **any** generator whose seed space has
   `|S| ≤ |F|`. For larger seed spaces (affine space, tensor) the factor is at most `(q^s−1)/(q^{s−1}(q−1)) < q/(q−1)`.
   The source is [Jo26], ePrint 2026/891. Neither the interleaving degree nor the fold width enters the per-round MCA
   term. The fold width `m_s = 2^{μ_s}` only sets the number `μ_s` of line rounds.
2. **The SPEC v2 (§8.5, Profiles E/E′) and E00 (§4.3, Part C) ledgers already use factor 1, so they are consistent with
   that theorem.** The generic union bound (Zook Lemma 3.15, Flock Lemma 9: factor = number of columns) is valid but
   loose. Under it, SPEC Profile E′ fails the `2^-100` budget at N = 2^24: Σκ = 2^-99.18, and no query target
   `λ_q ≤ 114` fixes it. E00's profiles fail at 2^16 and 2^24. So the factor-1 theorem is **load-bearing** for the
   proposed GF(2^128) corollary.
3. **U-E3, fold round: the far case is ESTABLISHED end to end in scratch Lean.** This is the only round that needs
   proximity. Write `NotJointlyClose(lo, lo+hi)` for a word pair that is not jointly close. Then
   `Pr_θ[line word δ-close to RS^{⋈t}] ≤ n/|F|` for every `t ≥ 1`, at the SPEC radius `2δn ≤ n−K`.
   - It is composed from the audited theorems, with the relUDR bridge and the ENNReal→ℚ `seedProb` bridge through I00.
   - It is instantiated at `GaloisField 2 128` (`lean/FoldFarCase.lean`, std axioms).
   - Remaining inputs are the two small adapters in §2.1 and the code identification C01.
4. **U-E3, switch round with ζ-batched consistency: no proximity-gap theorem is needed.** The exact bad-pair count is
   `[c0=0]·|A|^t·q^t + (n^t−|A|^t)·q^{t−1}`. Hence `Pr ≤ (A*/n)^t + (1−(A*/n)^t)/|F| ≤ (1−δ)^t + 1/|F|`, where
   `A* = ⌈(1−δ)n⌉−1`. The bound is attained. It needs only unique decoding of the *next* oracle, uniform `Q` with
   replacement, and uniform `ζ ∈ F^t` independent of `Q`. Status: NEW-PROVABLE; brute force matches the exact formula on
   196 prefixes × 16,384 `(Q,ζ)` pairs.
5. **Per-prefix case splits tighten the SPEC rows to a max:**
   - fold: `max(ε_mca, 2/|F|)`;
   - γ: `max(ε_mca,0, ε_mca,2, 1/|F|)`;
   - the SPEC's sums are valid but loose.

   The effect on Σκ is ≤ 0.09 bits, and it saves 147 reads at N = 2^24 for Profile E. It is not decision-relevant.
6. **Routes ruled out or dominated:**
   - z-lean route Z has no interleaving theorem, and its radius `3δn < d` is not met by the relUDR profiles. Retuned
     to that radius it costs ×1.6 reads.
   - z-lean l-ary `rs_MCA_list_decoding_bound` carries an `n²` factor, about 2^-72 per round at n = 2^19.
   - ArkLib ToyProblem round game uses `chooseRelaxedWitness` and is single-code.
   - BCH+25 Thm 1.3 is CA with proximity loss.
   - BCH+25 Cor 1.4 / Flock Thm 7 are not formalized as MCA, and their range stops below relUDR.
   - Powers batching `ζ^{q−1}`, which shares the constant slot with the kernel claim, is **unsound** (P5).

## 2. U-E3 — exact bad events, error terms, hypotheses, sources

Setting (SPEC §3, §5, §8.2):
- `C_s = RS[L_s, K_s]` is a novel-basis RS code on an F₂-affine domain `L_s`, with `|L_s| = n_s = 2^{d_s}`,
  `d_s ≤ e−1`, over a finite field `F` with `CharP F 2` and `|F| = q`.
- Radius `δ_s` with `0 < δ_s` and `2δ_s n_s ≤ n_s − K_s` (A-radius = relUDR).
- `Close^m_δ(c, y) :⇔ ∃T, |T| ≥ n(1−δ), ∀x∈T: c[x] = y[x]` (row-wise).
- Claims: `D_{s,j} :≡ Ok2 ∧ ∃v, Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ Σ_b⟨v_b, k^{(s,j)}_b⟩ = run_{s,j}`.
- Bad event of a round: `¬(claim before) ∧ (claim after)`. Every object except the fresh challenge is fixed (prefix);
  I01 `knowledgeSound_of_fiber` lifts a per-prefix bound κ.
- Challenges: `θ, γ ∈ F`, `ζ ∈ F^t`, `Q ∈ (Fin n)^t` (with replacement), all uniform, **zero included**.

### 2.1 Fold round `(s, j)` — challenge `θ ∈ F`

- **Bad event.** `E_fold := ¬D_{s,j−1} ∧ D_{s,j}(θ)`.
  - Here `O^{(j)} = lo + θ·(lo+hi)`, where `lo` / `hi` are the first / second `m'/2` columns of `O^{(j−1)}` and
    `m' = m_s/2^{j−1}`.
  - The prover's message `(c0,c2)` defines `ĥ(θ) = c0 + (run+c2)θ + c2θ²`.
- **Bound (per prefix).** `κ_fold = max(ε_mca(C_s^{⋈m'/2}, δ_s), 2/q)`.
  - Interleaving factor 1 (§3) gives `ε_mca(C_s^{⋈m'/2}, δ_s) = ε_mca(C_s, δ_s) ≤ n_s/q`.
  - So `κ_fold ≤ max(n_s, 2)/q`. SPEC §8.4 uses `(n_s+2)/q`, which is valid.
- **Proof.** The case is fixed by the prefix.
  - *(far)* `O^{(j−1)}` is not δ_s-close to `C_s^{⋈m'}`. Then `(lo, lo+hi)` is not jointly close (adapter A1 below),
    and `D_{s,j}(θ)` forces the line word to be close. So `E_fold ⊆ IsMCA(Line, C^{⋈m'/2}, θ, (lo, lo+hi), δ)`.
  - *(close)* `O^{(j−1)}` decodes to `v` on the agreement set `T`. Then `O^{(j)}` agrees with `Enc(fold_θ v)` on the
    same `T`, so by uniqueness `dec O^{(j)} = fold_θ v` for every θ.
    - `¬D_{s,j−1}` gives `Σ⟨v,k⟩ ≠ run = ĥ(0)+ĥ(1)`.
    - The true round polynomial `h*(θ) = Σ_i⟨fold_θ v, fold_θ k⟩_i` has degree ≤ 2 and `h*(0)+h*(1) = Σ⟨v,k⟩`.
    - So `ĥ − h* ≠ 0` has degree ≤ 2, and `E_fold ⊆ {θ : ĥ(θ) = h*(θ)}`, which has at most 2 points.
- **Hypotheses.**
  - (H1) A-radius at `C_s` (uniqueness, and the ArkLib premise `0 < δ ≤ relUDR`).
  - (H2) `θ` uniform on `F`, drawn after `(c0,c2)`.
  - (H3) The SPEC fold convention `fold_θ(cols)[i] = cols[i] + θ(cols[i]+cols[i+m/2])`. In char 2 this is the line
    `(1, θ)` on `(lo, lo+hi)`.
  - Nothing else: no characteristic, field-size or rate condition beyond (H1).
  - It holds for RS and novel-basis RS over any finite char-2 `F`, including GF(2^128), once C01 identifies the code.
- **Existing theorems (types verbatim in `lean/ProximityAudit.out`):**
  - `ProximityGap.rs_mcaError_le_of_le_relUDR : 0 < δ → δ ≤ relUDR(RS.code domain deg) → mcaError (AffineLineGenerator F) (RS.code domain deg) δ ≤ (|ι|/|F| : ℝ≥0)`
    - Context: `[Fintype ι] [Field F] [Fintype F] [SampleableType F] [DecidableEq F]`, `domain : ι ↪ F`. This is
      BCIKS20 in the UDR.
  - `ProximityGap.mcaError_interleaved_le` / `_eq (C : ModuleCode ι F A) (t) (δ) : 0 < t → mcaError Line (C ^⋈ Fin t) δ ≤ / = mcaError Line C δ`.
  - `CoreDefinitions.IsMCA` (event: `∃T, |T| ≥ n(1−δ) ∧ combo|T ∈ C|T ∧ ∃j, U_j|T ∉ C|T`), `mcaError` (sup over
    families of `Pr{x ←$ᵗ S}`), `not_isMCA_iff_forall_exists_codewords`.
  - `Code.projectedCodeSubmod_moduleInterleavedCode_iff`: interleaved projected membership iff every constituent word
    projects. This confirms the row-wise semantics that the SPEC's `Close^m` needs.
- **LEAN-SCRATCH composition** (`lean/FoldFarCase.lean`, exit 0, std axioms):
  - `isMCA_of_notJointlyClose_of_lineClose` (pointwise far⇒IsMCA, any module code).
  - `prob_lineClose_le_mcaError` (via `prEvent_mono` + `le_iSup`).
  - `prob_lineClose_interleavedRS_le` (t-interleaved RS, ≤ n/|F|).
  - `le_relUDR_of_two_mul_le` (SPEC radius `2δn ≤ n−K` ⇒ `δ ≤ relUDR`, via `ReedSolomon.dist_eq`; needs
    `[Inhabited ι] [NeZero K]`, `K ≤ n`).
  - `seedProb_lineClose_interleavedRS_le` (rational: `seedProb ≤ (n:ℚ)/|F|` via I00 `prEvent_le_coe_iff_seedProb_le`).
  - `gf128_seedProb_lineClose_le`: `F = Bizook.Capstone.Field128`, `domain : Fin 2^d ↪ Field128`, bound
    `(2^d)/(2^128)`, with no `SampleableType` in the statement (instance from `ofFintype` inside the proof).
  - This discharges SPEC §19.1 T2 bridges **(i)** (the event; the sup), **(iii)** (rational transfer) and **(iv)**
    (relUDR) for the far-case event.
- **NEW-PROVABLE pieces (small):**
  - (A1) `O^{(j−1)}` not close to `C^{⋈m'}` ⇒ `NotJointlyClose(C^{⋈m'/2}, (lo, lo+hi))`. If both project on `T` then
    `hi = lo + (lo+hi)` does (subspace), so `[lo|hi]` projects. Plus the column reindexing `Fin m' ≅ Fin 2 × Fin (m'/2)`.
  - (A2) SPEC `∃v, Close^m(Enc v, y)` ⇔ `∃T, projectedWord y T ∈ projectedCodeSubmod (C^⋈) T` (unfold
    `mem_projectedCodeSubmod_iff` + C01 image), and the δ cast `ℚ≥0 → ℝ≥0`.
  - (A3) The close case: `dec(fold O) = fold(dec O)` (shared agreement set + `InterleavedDistance.novelBasis_unique_decoding`)
    and the degree-2 compressed round lemma (SPEC O5/R05; root count from I01 `condProb_triple_fresh_field_polynomial_le`
    or Mathlib `Polynomial.card_roots'`).
  - Regression P2: 600 families, interleaved halves of width 2, GF(16), RS[8,2], e = 3. There are 0 violations of
    inclusion, decode-commutation or count. The worst count is 1 (far, bound 8) and 2 (close, bound 2; attained).
- **Inadmissible sources.** ArkLib `ToyProblem.Spec.gamma_round_game_bound` uses `chooseRelaxedWitness`, whose
  relation depends on challenges: not a Review extractor. It is also single-code. Zook Thm 9.10 uses OOD + list
  decoding.

### 2.2 Switch round `s → s+1` — challenge `(Q_s, ζ_s) ∈ (Fin n_s)^{t} × F^{t}`

- **Bad event.** `E_sw := ¬D_{s,μ_s} ∧ D_{s+1,0}(Q, ζ)`, where `F_s := O_s^{(μ_s)}` (one column).
  - Write `w := flat(dec^{m_{s+1}} O_{s+1})[0..K_s)`.
  - Write `r_q := Enc_s(w)[Q_q] + F_s[Q_q]` and `c0 := ⟨w, k'⟩ + run`.
  - Then `D_{s+1,0} ⇔ (O_{s+1} decodable) ∧ c0 + Σ_q ζ_q r_q = 0`. The kernel is zero on any reshape tail.
- **Exact count (per prefix).** Let `A := {x : Enc_s(w)[x] = F_s[x]}`. Then
  `#bad = [c0 = 0]·|A|^t·q^t + (n^t − |A|^t)·q^{t−1}`.
  - If `Q ⊆ A`, every `r_q = 0`: all `ζ` are bad iff `c0 = 0`.
  - Otherwise the affine form is nonzero-linear and has exactly `q^{t−1}` roots, repeated positions included.
- **Bound.**
  - If `Enc_s(w)` is δ_s-close to `F_s`, then `w = dec(F_s)` by uniqueness, and `¬D` forces `c0 ≠ 0`. So
    `Pr = (1−(|A|/n)^t)/q ≤ 1/q`.
  - Otherwise `|A| ≤ A* := ⌈(1−δ_s)n_s⌉ − 1`.
  - Hence `κ_sw = (A*/n_s)^{t_s} + (1 − (A*/n_s)^{t_s})/q ≤ (1−δ_s)^{t_s} + 1/q`. This is SPEC §8.4/E00 §4.3.
  - It is **attained**: P3 hits it in 50 prefixes (far `F` with `|A| = A*` and a true kernel claim for `w`).
- **Hypotheses.**
  - Unique decoding of `O_{s+1}` at `δ_{s+1}` on the `m_{s+1}`-interleaved code (`2δ_{s+1}n_{s+1} < d_{s+1}`). With list
    decoding, a union over the list multiplies the term.
  - `O_{s+1}` is fixed before `(Q, ζ)`.
  - `Q` is uniform with replacement and independent of `ζ`, which is uniform on `F^t`.
  - **No MCA and no code-distance property of `C_s` is used.** The radius `δ_s` enters only through `A*`. The bound
    holds for any linear `C_s`.
- **Sources.**
  - The query factor is I01 `condProb_triple_queries_le` (independent spot-check queries; type in I01).
  - The joint `(Q, ζ)` count is **NEW-PROVABLE**: a product-space counting lemma, plus the affine-form fiber count
    `q^{t−1}` (kernel of a nonzero functional), plus I00 `prEvent_uniformSample_pair_eq_ofReal_prob` for the product
    draw.
  - ArkLib `ToyProblem.spotcheck_round_game_bound` has the same `(1−δ)^t` shape for a different state (pattern only).
- **Batching variants (P5, exhaustive over GF(16)):**
  - independent `ζ ∈ F^t`: `1/q` (exact worst case);
  - one seed with powers `ζ_q = ζ^q`, `q = 1..t`: `≤ t/q` (attained);
  - **powers `ζ^{q−1}` that share the constant slot with the kernel claim: OBSTRUCTION.** With `c0 = r_1 ≠ 0` and the
    other `r_q = 0`, every ζ passes, so `Pr = 1`. The kernel claim must keep its own coefficient.

### 2.3 γ round (two codes, one aggregate; interleaved `C_0^{⋈m0}`) — challenge `γ ∈ F`

- **Bad event.** `E_γ := ¬C_η ∧ C_γ(γ)` (SPEC §8.2).
- **N6′ (interleaved, max form).** Per prefix,
  `#{γ : E_γ} ≤ cap`, where `cap` = `min(#MCA_0, #MCA_2)` (far/far), `#MCA_0` (far/close), `#MCA_2` (close/far),
  `1` (close/close).
  - Hence `κ_γ = max(ε_mca(C_0^{⋈m0}, δ_0), ε_mca(C_2, δ_2), 1/q) ≤ max(n_0, n_2)/q`.
  - SPEC: `(1+n_0+n_2)/q`, which is valid.
- **Proof.** The case is "is `[G1|W1]` jointly close?" and "is `[G2|W2]`?", both fixed by the prefix.
  - A far pair puts every `γ` with a close line word into its MCA set (§2.1 lemma).
  - If both pairs are close, decoding commutes with the line, so `v_i = dec G_i + γ·dec W_i`.
    - `dec W1 = D1` and `dec W2 = D2` by uniqueness.
    - `¬C_η` makes the degree-1 polynomial in γ nonzero, so there is at most 1 root.
- **Status.** NEW-PROVABLE. The far cases are the LEAN-SCRATCH lemma applied per pair. Regression P4: 394 prefixes,
  0 violations; every case reaches count 1. In 373 prefixes the SPEC sum is strictly above the max.

### 2.4 Terminal (`v^{(S)}` in the clear)

- `E_T := ¬D_{S−1,μ} ∧ accept`.
- Per prefix: if `Ok2` is false, the `S2` spot check gives `(A2*/n2)^{t2}`.
  - Otherwise, if `Enc(v^{(S)})` is δ-close to `F_{S−1}`, then `⟨v,k'⟩ ≠ run` and the verifier always rejects.
  - Otherwise `(A*/n)^t`.
- Hence `κ_T = max((A*_{S−1}/n)^{t}, (A2*/n2)^{t2})`. SPEC uses `max` with `(1−δ)^t`; E00 uses the sum (valid).
- Status: NEW-PROVABLE as a direct case split, with I01 `condProb_triple_queries_le` per case.

## 3. U-E4 — interleaved proximity-error factor

| generator (seed space) | factor `mcaError(C^{⋈s})/mcaError(C)` | source (ESTABLISHED unless noted) |
|---|---|---|
| affine line (`F`) — **SPEC fold and γ rounds** | **= 1** for every `s ≥ 1` | `ProximityGap.mcaError_interleaved_eq` |
| any `G` with `|S| ≤ |F|` (e.g. univariate powers, one-shot `l`-ary) | = 1 | `CoreDefinitions.mcaError_moduleInterleavedCode_eq_of_card_le` (`ENat.card S ≤ ENat.card F`, `Nonempty κ`) |
| any `G`, any `S` (affine space `F^ℓ`, tensor `F^μ`) | ≤ `(q^s−1)/(q^{s−1}(q−1)) < q/(q−1)` | `CoreDefinitions.mcaError_moduleInterleavedCode_le_fieldWeighted` |
| union bound (Zook Lemma 3.15; Flock Lemma 9 `2^{ℓ−1}`; Flock sumcheck round `2^{ℓ−i}·ε`) | `s` (valid, loose) | paper |

**Fold width.**
- With the SPEC's sequential binary folds, round `j` of stage `s` is one line on `C_s^{⋈m_s/2^j}`, contributing
  `ε_mca(C_s, δ_s) ≤ n_s/q`.
- A stage contributes `μ_s·n_s/q`, where `μ_s = log₂ m_s`. Under the union convention it would be
  `(m_s−1)·n_s/q` (summing `m_s/2^j`).
- One-shot alternatives:
  - tensor fold: errors add, `LinearTransformations.isMCAGenerator_tensorGenerator_tight` (ESTABLISHED);
  - affine space: `×(1−1/q)^{-1}`, `AffineMCAMain.isMCAGenerator_affineSpaceGenerator_of_affineLineGenerator`;
  - RS CA bounds `caError_powers_le` (`m·n/q`) and `caError_affineSpace_le` (`n/q`) at relUDR via
    `errorBound_eq_n_div_q_of_le_relUDR`.

  None of these is better for this construction.
- z-lean `rs_MCA_list_decoding_bound` (radius `γ(l+2) < (n−k+1)/n`, error `n²(max(nγ,1)+1)·l/q`) is unusable at
  `n = 2^19` over GF(2^128).

**Consistency of the ledgers:**
- SPEC §8.4/§8.5: `(n_s+2)/q` per fold, `(1+n_0+n_2)/q` at γ.
- E00 §4.3 / `cs_route`: `(2+M_i)/q`, line `(M_0+n_2+2)/q`.
- Rust DESIGN: "row-wise without column factor".

All three are **consistent with factor 1**. The table needs two notes:
- E00 indexes the fold code as `C_i^{≡2^{k_i−h+1}}`, the pre-fold width. The line actually lives on the post-fold
  width `2^{k_i−h}`. This is immaterial under factor 1.
- SPEC §8.5 says the `n_s/q` term is "valid for both library routes". For Profiles E/E′ that is true only for route U.
  Route Z needs `3δn < d`, which the relUDR radii violate, and z-lean has no interleaving theorem.

**Discrepancy if a column factor were used** (`scripts/prox_ledger.out`; same stage parameters; Σκ in log₂):

| profile, N | SPEC/E00 as published (factor 1) | case-split max (§2) | column-union (factor = #columns) | MCA terms C/A |
|---|---|---|---|---|
| SPEC E′, 2^16 | −100.0318 | −100.1188 | −100.0270 | ×6.05 |
| SPEC E′, 2^20 | −100.7782 | −100.8356 | −100.6545 | ×6.07 |
| SPEC E′, 2^24 | −100.1073 | −100.1431 | **−99.1814 (fails 2^-100; no λ_q ≤ 114 fixes it)** | ×6.08 |
| SPEC E (superseded), 2^20 | −100.6376 | −100.6918 | −100.5250 | ×6.07 |
| SPEC E (superseded), 2^24 | −101.0139 | −101.0787 (re-opt: λ_q 102, reads 10,613 vs 10,760) | **−99.5879 (fails)** | ×6.08 |
| E00 Part C, 2^16 / 2^20 / 2^24 | −100.0004 / −100.3247 / −100.8342 | – | **−99.9957 (fails)** / −100.2333 / **−99.5184 (fails)** | – |

At m0 = 16 the γ term rises from `n_0/q` to `16·n_0/q` (+4 bits). The folds go from `4·n/q` to `15·n/q` per stage
(+1.9 bits).
- SPEC §13 claims that "N > 2^24 needs wider m0" because the fold term is `n0/|F|`. That claim **depends on factor 1**.
- Under the union convention `m0·n0 ≈ 4N` is independent of `m0`, so widening would not help.

## 4. Sample spaces and conversions (I00)

- **Seeds.** ArkLib `Pr{x ←$ᵗ S}` with `S = F` for `AffineLineGenerator F`; uniformity is a `SampleableType` class
  field. z-lean `seedProb` counts over `Fintype S` with denominator `|S|`.
  - Both **include 0**. `γ = 0` (line word `= G1`) and `θ = 0` are ordinary counted seeds, so the SPEC's full-field
    challenges match the libraries with no correction.
  - If a challenge were drawn from `F^×`, the count `#bad ≤ n` gives `n/(q−1)` by renormalization (one-line lemma,
    not in either library). For `ζ ∈ (F^×)^t` the bound becomes `1/(q−1)`.
  - Queries are drawn with replacement (`ι → R₀` in I01). Without replacement the bound is never worse, but no lemma
    covers it.
- **Conversion chain (LEAN-SCRATCH).**
  `Pr ≤ ((n/|F| : ℝ≥0) : ℝ≥0∞)` →(I00 `prEvent_le_coe_iff_seedProb_le`)→ `((seedProb p : ℚ) : ℝ) ≤ n/|F|`
  →(`exact_mod_cast`)→ `seedProb p ≤ (n:ℚ)/|F|`.
  - Then I00 `seedProb_eq_prob` / `prob_le_of_seedProb_le` gives the contract `prob`, and I01 lifts to `condProb`.
  - `SampleableType F` comes from VCVio `ofFintype` (local instance); the final rational statement does not mention
    it. `DecidableEq F` is classical.
  - `GaloisField 2 128` uses the `Fintype` instance in `Bizook/Capstone/Field.lean`, `field128_fintype_card`.
- **Radius.**
  - ArkLib `δ : ℝ≥0` with a non-strict `|T| ≥ n(1−δ)`, which matches SPEC `Close`.
  - `relUDR = ((‖C‖₀−1)/2)/n` uses truncated `ℝ≥0` subtraction, handled by `le_relUDR_of_two_mul_le`.
  - The SPEC's `δ ∈ ℚ` needs a cast `ℚ≥0 → ℝ≥0` (adapter A2).

## 5. Summary table

| # | bound needed | source theorem | hypotheses (RS / novel-basis RS over finite char-2 F incl. GF(2^128)?) | status |
|---|---|---|---|---|
| 1 | `ε_mca(C^{⋈t}) = ε_mca(C)` (line) | ArkLib `ProximityGap.mcaError_interleaved_eq` ← `CoreDefinitions.mcaError_moduleInterleavedCode_eq_of_card_le` [Jo26 Cor 4.5] | `0 < t`; any `ModuleCode`; `[Fintype F][SampleableType F]` — hold | **ESTABLISHED** (types + std axioms, `ProximityAudit.out`) |
| 2 | `ε_mca(RS, δ) ≤ n/|F|` | ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR` (BCIKS20 UDR) | `0<δ≤relUDR`; `domain : ι ↪ F`; no char/size condition — hold given C01 | **ESTABLISHED** |
| 3 | far pair ⇒ `Pr_θ[line close] ≤ n/|F|` on `RS^{⋈t}`; rational; GF(2^128) | 1+2 + `IsMCA`/`le_iSup` + I00 | as 1, 2; `[Inhabited ι] [NeZero K]`, `K ≤ n`, `2δn ≤ n−K` | **LEAN-SCRATCH** (`FoldFarCase.lean`, std axioms) |
| 4 | fold round `κ ≤ max(n_s,2)/q` | 3 + A1–A3 | A-radius; θ after `(c0,c2)` | **NEW-PROVABLE** (sketch §2.1; P2 regression) |
| 5 | switch round `κ ≤ (A*/n)^t + (1−(A*/n)^t)/q` | I01 `condProb_triple_queries_le` + affine-form count (new) | unique decoding of `O_{s+1}`; `Q` with replacement, `ζ ∈ F^t` independent; no MCA | **NEW-PROVABLE** (exact count; P3, tight) |
| 6 | γ round `κ ≤ max(n0,n2,1)/q` (N6′ interleaved) | 3 per pair + root bound | A-radius for `C0^{⋈m0}`, `C2`; γ after `G1,G2,µ'` | **NEW-PROVABLE** (P4) |
| 7 | terminal `max((A*/n)^t, (A2*/n2)^{t2})` | I01 `condProb_triple_queries_le` | as 5 | **NEW-PROVABLE** |
| 8 | ENNReal→ℚ, relUDR bridge (SPEC T2 iii, iv) | I00 `prEvent_le_coe_iff_seedProb_le`; ArkLib `ReedSolomon.dist_eq` | – | **LEAN-SCRATCH** |
| 9 | `Close^m` ↔ projected membership; ℚ δ cast; C01 code image (T2 i rest, ii) | `mem_projectedCodeSubmod_iff`, `projectedCodeSubmod_moduleInterleavedCode_iff`; C01 | – | NEW-PROVABLE (A2) / C01 open |
| 10 | z-lean route Z for interleaved levels | `LinearCodes.MCA_unique_decoding_bound` (BCGM25 Thm 6.1) | `3δn<d` (not met by E/E′); no z-lean interleaving theorem | **OBSTRUCTION** at the pins; retuned it costs ×1.6 reads |
| 11 | z-lean l-ary powers | `LinearCodes.rs_MCA_list_decoding_bound` | `γ(l+2) < (n−k+1)/n`; error `n²·…/q` | **OBSTRUCTION** (≈2^-72 per round at n=2^19) |
| 12 | ToyProblem round game | `ToyProblem.Spec.gamma_round_game_bound` | `chooseRelaxedWitness`; single code | **OBSTRUCTION** (inadmissible extractor) |
| 13 | sharper UDR line bound `(δn+1)/q` | BCH+25 Cor 1.4 / Flock Thm 7; ArkLib has only `CodingTheory.rs_epsCa_le_in_unique_decoding_range` (Thm 1.3, CA, needs `δ_fld < δ_int`) | range `[δ_min/3, δ_min/2 − 3/(δ_min n)]` excludes relUDR | not available as equal-radius MCA; gain ≤ 0.25 bits (variant D) |
| 14 | powers batching sharing the constant slot | – | – | **OBSTRUCTION** (unsound, P5) |

## 6. Verified versus unverified

**Verified.**
- *Lean* (`lake env lean`, exit 0, 0 `sorryAx`):
  - `lean/ProximityAudit.lean`: 26 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`.
    - ArkLib: the IsMCA / mcaError definitions; interleaving (3 forms); `rs_mcaError_le_of_le_relUDR`;
      `mcaError_le/eq_epsCa_of_two_mul_lt_dist`; `rs_epsCa_le_of_le_relUDR`; powers, affine-space, errorBound and
      tensor-tight bounds; BCHKS25 Thm 1.3; DG25 interleaved lines; RS dist/UDR.
    - z-lean Z6/Z7.
  - `lean/FoldFarCase.lean`: 6 theorems and 2 definitions; the 3 composed theorems print std axioms.
  - Note: the ArkLib `EpsCa.lean` docstring calls BCHKS25 Thm 1.3 an "external admit". At `51a35e41` it is proved, with
    std axioms. The docstring is stale.
- *Computation* (not proof), `scripts/prox_bruteforce.out`, 8/8 checks:
  - P1: the interleaving transfer (exists `l` with `Bad(U) ⊆ Bad(l·U)`).
    - The interleaved sup equals the base sup, exhaustively over GF(4) `t = 2`, and sampled over GF(4)/GF(8).
    - `n/q` is attained on GF(8), n = 4.
  - P2: the fold inclusion.
  - P3: the exact switch formula (tight).
  - P4: N6′.
  - P5: batching variants.
- *Ledger* (`scripts/prox_ledger.out`): variant A reproduces `g03_params` exactly for Profiles E and E′, and E00 Part C
  reproduces E00's published sums.
- *Papers* (public pages):
  - Jo26 ePrint 2026/891 abstract: factor-free for `|Ω| ≤ q`, geometric `< q/(q−1)` otherwise.
  - Flock App. C.3 (arXiv 2607.27491v1): Thm 7 from BCH+25 Cor 1.4, `a = γn+1`; Lemma 9 union factor `2^{ℓ−1}`;
    sumcheck `L·2/|F| + 2^{ℓ−i}ε`; batching `L_max/|F|`; spot check `(1−γ)^t`.
  - BCGM25 / BCH+25 abstracts only.

**Unverified.**
- No Lean proof exists for rows 4–7, 9 of §5. They are paper sketches plus toy-field regression.
- C01 (novel-basis image = `ReedSolomon.code L K`) is not done.
- The BCGM25 / BCH+25 / Zook theorem statements were not re-read in full text. The Zook Lemma 3.15 text is the pinned
  Feb-25 extract.
- The Flock statements come from a tool summary of the HTML, not a verbatim reading.
- No compiled-security (Merkle / Fiat–Shamir / QROM) claim is made.

## 7. Files and commands (repo root)

```
lake env lean evidence/G03_proximity/lean/ProximityAudit.lean   # -> lean/ProximityAudit.out (exit 0)
lake env lean evidence/G03_proximity/lean/FoldFarCase.lean      # -> lean/FoldFarCase.out    (exit 0)
python3 -I evidence/G03_proximity/scripts/prox_bruteforce.py    # -> scripts/prox_bruteforce.out (8/8)
python3 -I evidence/G03_proximity/scripts/prox_ledger.py        # -> scripts/prox_ledger.out
```

Nothing outside `evidence/G03_proximity/` was written. SPEC, E00, tasks.json, Lean sources, lakefile and manifest were
only read.
