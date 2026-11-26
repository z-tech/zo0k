# E00: efficiency requirements and the role of B0

Gate E00 ("Freeze efficiency requirements and classify B0"). Research worker report, 2026-11-19.
Track: main design gate. The coordinator's refinement of the same day applies throughout:
- **B01** discharges the complexity analysis as a reviewed **paper** proof.
- **E01–E04** are an **optional** Lean operation-count track.

Written only under `evidence/E00/`. No `.lean` file, `tasks.json`, lakefile, manifest, Rust source or `.lake/packages`
file was edited. Nothing was written to `evidence/G03*`.

**Status: needs-resolution.** The deliverable is complete. Gate closure needs coordinator ratification of the decisions
in §11 (D-1…D-5) and an independent review. One finding blocks G03 as currently drafted; see §7.1.

Companion files (stdlib Python, deterministic; `python3 -I evidence/E00/e00_costs.py`):
- `e00_costs.py`, which computes the cost tables;
- `e00_costs.out`, its output.

Both are **paper calculations**, not Lean proofs and not measurements.

---

## 0. Bottom line

1. **Efficiency target (FC-2, FC-3, FC-7).** The intended construction must have:
   - field-cell reads, explicit (full-read) cells and proof-dependent verifier work with **no term proportional to the
     witness length `q`**;
   - a **bounded terminal** `T ≤ T_max`;
   - proof length, prover work, extractor and simulator that are **quasi-linear** in the instance.

   Total online verifier work stays **linear in the public index** (`n_x + nnz` plus `O(q)` to fold the public
   linear form). No holographic preprocessing is in scope, so **no unqualified sublinear-verification claim** is
   allowed (§3.3, FC-7).
2. **B0 classification: base case and reference baseline, not a justified final construction** (§6).
   - In the cost family of §4, B0 is exactly the degenerate point "no folding, no code switch, terminal = the whole
     masked witness vector" (`k_0 = 0`, `r = 0`, `T = K1`). `e00_costs.out` Part U shows the formulas coincide.
   - B0 meets the proof-length, round, prover, extractor and simulator criteria.
   - B0 **fails** FC-2, FC-3, FC-7 and FC-11: `Q_tot = q + 2t_1 + 2t_2 + κ_1 + κ_2 + 6k + 9`.
   - At equal conventions it reads 10× (N = 2^16), 122× (2^20) and 1562× (2^24) more field cells than the recursive
     route.
3. **The recursive/code-switching route ("CS-route", §4)** has three parts:
   - B0's front end, unchanged;
   - a **full-mask level-0** interleaved commitment, the mechanism `rust/bizook` uses;
   - `r` levels of degree-2 fold sumchecks with code switching, and a clear terminal of `T = ℓ_r` cells.

   The schedule is given mathematically: per-level reduction `ℓ_{i+1} = ⌈ℓ_i / 2^{k_{i+1}}⌉`, terminal size, number
   of levels, and per-level error `k_i(2 + M_i)/|F| + 1/|F| + (1−δ_i)^{t_i}`.
   - It is characteristic-free: no small masks inside the folds.
   - It reuses all of B0's ZK and extraction design.
4. **The benchmarked backend is not succinct either.** `rust/bizook` has a fixed two-level schedule (fold 2^3, then
   2^4) and sends a clear terminal of `⌈(L0+P0)/16⌉ ≈ n/128` cells: 650 cells at the credential size.
   - The theorem must therefore let `r` grow with `N` (Part S).
   - The Rust instance is the `r = 1` member of the family.
5. **G03's current draft fails this gate.** `evidence/G03/SPEC.md` (snapshot sha256 `ebbca64c…`) freezes B0 as the
   construction, reads `u1` in full, and declares succinctness out of scope (§8.3, §16 O8).
   - Under SCOPE_UPDATE and this gate, it may close only after it reclassifies B0 (§7) and specifies the CS levels,
     or after an explicit E00 amendment.
6. **Delta list.** 23 differences separate the mathematical construction from `rust/bizook` (§8).
   - The largest is the relation itself: the Rust crate proves a masked **vector-opening** statement (linear form,
     product triples, GF(2^16) membership), not square R1CS.
   - No existing measurement covers B0, the R1CS front end, or a CS-route instance with other parameters.

---

## 1. Inputs read (sha256 at read time; G03 files are concurrent snapshots)

| Input | sha256 (prefix) |
|---|---|
| `Bizook/Scaffold/SCOPE_UPDATE.txt` (refined version) | `a8c6fc26…` |
| `Bizook/Scaffold/CONTINUE_BROADENED_PROMPT.txt` | `4d2f5808…` |
| `Bizook/Scaffold/tasks.json` (E00–E04, B00–B02, G03, G05, G06, V*, H* cards) | `e6386b24…` |
| `evidence/G02/PLAN.md` (B0) | `487ba059…` |
| `evidence/G02_review/REVIEW.md` (C1–C10) | `d1c13c60…` |
| `evidence/G03/SPEC.md` (read-only snapshot, 20:00) | `ebbca64c…` |
| `evidence/G03_soundness/params.out` (snapshot) | `a273112f…` |
| `evidence/G04_prep/DOSSIER.md` | `799ce8db…` |
| `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Review/R1CS.lean` | `1d8c608a…`, `207dedc4…`, `3599be44…` |
| `Bizook/Capstone/GenericTargets.lean` | `d2963614…` |
| `Bizook/Schedule.lean`, `Bizook/PROTOCOL_AUDIT.txt` (old ZK01 kernel) | `eb1a98cb…`, `37210ff7…` |
| `rust/bizook/{DESIGN.md, src/protocol.rs, src/code.rs, src/merkle.rs, Cargo.toml}` | `837a82e2…`, `33f1a710…`, `2066f6dc…`, `5d59898a…`, `d5fa9f9e…` |
| `rust/bizook/results/bench-20261118.txt` | `7e3725be…` |
| Zook extract `evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt` | `eec84767…` |
| VCVio `OracleComp/QueryTracking/MeasuredProgram.lean` (pin `fc54dd3d`) | `65447006…` |
| ArkLib `OracleReduction/Security/Resources.lean` (pin `51a35e41`) | `da9de35a…` |
| `Upstreaming/NovelBasisFFT.lean` | `1c6a9288…` |
| `evidence/E00/e00_costs.py` / `.out` | `43bc2ecf…` / `916668f3…` |

Also read: `Bizook/{CAPSTONE_PLAN,OBLIGATIONS}.txt` (both superseded scope; used for history only), `rust/README.md`,
`rust/comparisons/RESULTS.md`, and the Zook Feb-25 Thms 1, 2 and 4, Cor 3, Thms 7.1, 9.10, 10.2, 11.3 and Def 10.1
(L206–L330, L1218–L1330, L2467, L3520–L3860, L3631–L3643, L3962–L4015).
- Zook's formal 9.10, 10.2 and 11.3 carry `char(F) ≠ 2` in their ZK clauses (G02 §2.2). They are used here **only as
  a cost template**, never as an imported ZK theorem.
- `evidence/G03/` had no `SPEC.md` when I started; it appeared during this task and was read read-only.

---

## 2. Notation and parameters

| Symbol | Meaning |
|---|---|
| `F` | finite field, `CharP F 2`, `\|F\| = 2^e`. The corollary is `Field128 = GaloisField 2 128`. |
| `cs` | square R1CS (`Review/R1CS.lean`): `A, B, C` indexed by `Fin p ⊕ Fin q`. It is a fixed parameter of the model (`GenericTargets.Candidate`), not part of the statement. |
| `p = n_x`, `q = n_w` | public / private variables; the statement is `x : Fin p → F` |
| `N = p + q` | variables, which equals the number of constraints (square) |
| `k = ⌈log2 N⌉ ≥ 1`, `m = 2^k` | row variables / padded rows (G03's `ℓ`) |
| `nnz` | `nnz(A) + nnz(B) + nnz(C)`, the number of stored nonzero entries of the sparse index (§3.4) |
| `s_0 = q + 3k + 1` | W1 message cells: witness, suffix masks `m_{j,e}`, tail (B0/G03 layout) |
| `C_i = RS[L_i, ℓ_i]` | novel-basis Reed–Solomon code on an affine `F_2`-subspace `L_i`, `\|L_i\| = M_i = 2^{d_i}`, `d_i ≤ e−1` |
| `ρ_i, dist_i` | rate `ℓ_i / M_i`; minimum distance `M_i − ℓ_i + 1` |
| `δ_i` | unique-decoding radius, `2δ_i M_i < dist_i` (G04-D4; the G03 family `3δn < d` or ArkLib relUDR) |
| `t_i` | spot-check positions at level `i`, sampled with replacement |
| `κ_0` | pad coefficients per level-0 witness column; ZK needs `κ_0 ≥` the distinct level-0 positions read (C1) |
| `r ≥ 0`, `k_0..k_r`, `c_i = 2^{k_i}` | number of code switches, fold exponents, interleaving widths |
| `K = Σ_{i=0}^{r} k_i` | total fold rounds |
| `T = ℓ_r` | terminal length: cells of the final folded vector, sent in the clear |
| `ω ∈ {0,1}` | level-0 full mask: `ω = 1` commits a uniform mask matrix beside W |
| `K2 = κ_2 + 4`, `n2`, `t2` | the B0 gadget oracle W2 (aux `ρ1, ρ2, π, σ`) |
| `λ` | knowledge budget exponent: `Σ_r κ_r ≤ 2^{−λ}` (BoundsValid sum convention). The privacy target is 0, as in B0. |

---

## 3. Cost measures, evidence levels, and what "efficient" means here

### 3.1 Measures

| ID | Measure | Definition |
|---|---|---|
| M1 | proof length `L_tot` | `Σ_r len r`: all field cells the honest prover writes, oracle or not |
| M2 | field-cell reads `Q_tot` | `Σ_r q_r`, with `q_r` the distinct positions of string `r` read on some path. It must agree with `bounds.queries` and `QueryComplexity`. Repeats count once, rows of interleaved oracles cost their width, and rejection paths are included. |
| M3 | explicit cells `E_tot` | cells of strings that are read in full ("non-oracle messages" in paper terms). `E_tot ⊆ Q_tot`. |
| M4 | rounds `R_tot` | `model.protocol.rounds` |
| M5 | prover work `T_P` | charge vector (§9) of the honest prover on all rounds, including coin sampling |
| M6 | verifier setup `V_set(cs, params)` | depends only on the index and parameters; done once |
| M7 | verifier online `V_on = V_in + V_pf` | `V_in`: reading `x`, accessing the index, building challenge-dependent public linear forms. `V_pf`: work that touches proof cells or is driven by them. |
| M8 | extractor `T_E` | the named `E` (G04-D2, G03 §9.1) realized by an explicit algorithm |
| M9 | simulator `T_S` | the named simulator (M03, G03 §11.2) |
| M10 | randomness | prover coin cells; verifier challenge sizes |

After a BCS-style compilation, "communication" is about `16·Q_tot` bytes plus Merkle data. That byte count is
benchmark-level (B02), not an IOP measure.

### 3.2 Evidence levels (refined scope)

| Level | Meaning | Applies to |
|---|---|---|
| **[L] Lean, mandatory** | model data or main-track Lean theorems | M1 and M4: `len`, `rounds` (definitional data, G05/G06). M2: V01 `QueryBound`. Error ledger and budgets: V02–V04. GF128 profile numbers: V04 (`norm_num`). |
| **[P] paper, required (B01)** | explicit algorithms plus reviewed derivations, labeled as paper proofs | M3 derivation (also follows from V01 per string), M5–M10, primitive-cost justification for GF128 |
| **[O] optional (E01–E04)** | Lean operation counts | any [P] item. E00 recommends which ones to machine-check (§5.3). |
| **[B] benchmark delivery (B00/B02)** | correspondence, not proof | compiled bytes, timings, delta resolution (§8) |

### 3.3 Fixed principles (unchanged from the scope update)

- Executability is not efficiency, and query bounds are not runtime bounds. FC-5…FC-10 are proved about **charged
  algorithms** (§9), not inferred from `QueryBound`.
- **No unqualified sublinear verification.** Statements must read "proof-dependent verifier work is `X`; total online
  work is `V_in + X` with `V_in = Θ(n_x + nnz + q)` for an unstructured index and no preprocessing."
  - Sublinear *total* online work needs holography (index commitments with a ZK sparse-polynomial argument) or
    structured matrices.
  - Neither is in scope; see U-E1.
- The security contract is unchanged. Cost statements are separate theorems or papers about the **same** algorithms
  that the security proofs use (FC-0).
- **Worst case.** Every bound below is worst-case over all coins, challenges and arbitrary (malformed) proof strings.
  - All algorithms are deterministic functions of finite uniform coins; there is no rejection sampling and no expected
    running time.
  - The extractor is straight-line (no rewinding), so its cost **does not depend on the prover's success
    probability**.

### 3.4 Public-matrix representation (needed by every cost statement)

`Zook.R1CS` stores `Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) F`, which is a function. Evaluating it densely costs `N²`
entry evaluations, and that cost is **not acceptable** in any bound.

G05 must therefore freeze a **sparse index** `idx`: lists of `(row, col, val)` triples per matrix, with `nnz` entries
and a denotation lemma `idx.denote = cs`. Costs (unit charges, §9):
- `M·z` costs `nnz_M` multiplications and `nnz_M` additions.
- Row combinations `r_M(α) = Mᵀ·eq(α,·)` cost the same, by the transposition principle; Zook Def 10.1 (L3631–3643)
  gives `b(sl_M, b) = O(b + |M|)`.
- The `eq(α,·)` table costs `m` multiplications.

Whether `idx` is supplied as model data (setup cost 0) or built from `cs` (setup `O(N²)`, excluded from online bounds)
is decision D-5.

---

## 4. The intended efficient construction: CS-route template (cost-relevant mathematics)

E00 fixes requirements, not the protocol; G03 specifies the protocol. The template below is the **credible algorithmic
route** that meets E00. G03 may choose another family, but it must then supply the same formulas.

### 4.1 Shape

**Front end: rounds 1…k+4, B0 verbatim (G03 §0/§5).**
- W1 commit, then `τ`.
- `µ̃`, then `ε`.
- `k` compressed cubic suffix-masked rounds, then `α_j`.
- W2 (gadget aux), then `λ`.
- `(T, U)`, then `η`.

Output: a public batched linear claim `⟨σ1, f1⟩ + ⟨σ2, f2⟩ = µ` on the committed messages `f1` (in W1) and `f2` (in
W2). This front end is unchanged from B0.

The single difference is in **round 1**: W1 is a `C_0^{≡c_0}` codeword.
- The `s_0` message cells are split into `c_0` columns; each column carries `κ_0` pad-first pads (G03 C2 layout),
  giving `ℓ_0 = ⌈s_0/c_0⌉ + κ_0` coefficients per column.
- With `ω = 1`, `Π_1` also holds a uniform mask codeword `R = C_0^{≡c_0}(ρ_mask)` with `ρ_mask ∈ F^{c_0 × ℓ_0}`
  (pad positions included).

**Mask line, round k+5.**
- The prover sends **one aggregate** `a = ⟨σ1, ρ_mask⟩ + ⟨g2, σ2⟩` and the W2 blinder `G2`, then the verifier sends
  `λ'`.
- The virtual level-0 matrix is `U_0 = ρ_mask + λ'·F1`.
- W2 keeps a B0-style mini terminal: `u2 = g2 + λ' f2` (`K2` cells), plus reads of `W2` and `G2` at `S2`.
- The aggregate must never be split into its W1 and W2 parts (B0 single-`µ'` rule, G03 §5.5).

**Level `i = 0..r`: fold.**
- `k_i` compressed degree-2 sumcheck rounds over the column-index bits of the claim `⟨K_i, U_i⟩ = µ_i`.
- Each round sends `(c0, c2)`; the verifier reconstructs `c1 = running + c2` (char 2), then sends `γ_{i,h} ∈ F`.
- Result: `⟨K_i·eq(γ_i), v_{i+1}⟩ = µ_i'` with `v_{i+1} = U_i·eq(γ_i) ∈ F^{ℓ_i}`.

**Code switch (`i < r`).**
- The prover commits `v_{i+1}` as a `C_{i+1}^{≡c_{i+1}}` codeword. Column-major, with `ℓ_{i+1} = ⌈ℓ_i/c_{i+1}⌉`
  (§4.5: powers of two).
- Challenge: `t_i` row indices of `L_i` and batching coefficients `ζ_i ∈ F^{t_i}`.
- The verifier reads the `t_i` rows of level `i` (width `w_0 = (1+ω)c_0`, else `w_i = c_i`) and forms
  `y_q = Σ_c eq(γ_i)_c U_i[x_q, c]`.
- The claim becomes `K_{i+1} = K_i·eq(γ_i) + Σ_q ζ_{i,q} b^{(i)}(x_q)` and `µ_{i+1} = µ_i' + Σ_q ζ_{i,q} y_q`.
  Here `b^{(i)}(x)` is the novel-basis evaluation vector, so `⟨b^{(i)}(x_q), v_{i+1}⟩ = Enc_{C_i}(v_{i+1})(x_q)`.
- This is how Rust batches its code-switch checks (`zeta`, `accumulate_points`). Zook's alternative is an
  OOD/zero-evader instead of `ζ` (Thm 9.10); see U-E3.

**Terminal (`i = r`).**
- The prover sends `v_{r+1} ∈ F^{ℓ_r}` in the clear (`T = ℓ_r` cells) and `u2`.
- Challenge: `t_r` row indices and `S2`.
- Decision:
  - `⟨K_r·eq(γ_r), v_{r+1}⟩ = µ_r'`;
  - `y_q = ⟨b^{(r)}(x_q), v_{r+1}⟩` for each level-`r` query;
  - W2 checks as in B0.
- The read program is non-adaptive (C9).

**Why ZK is cheap here.** This is the Rust DESIGN ZK items 1–4, recast; it must be re-proved as a G03/M-series
obligation.
- `U_0` is uniform over `F^{c_0×ℓ_0}` for every witness, because `ρ_mask` covers every coefficient including pads.
- Everything after `λ'` (fold messages, level commitments, terminal) is a deterministic function of `U_0`, the
  challenges and public data. The aggregate is `a = ⟨σ1,U_0⟩ + ⟨σ2,u2⟩ − λ'µ`.
- Level-0 rows reveal `F1`'s columns at ≤ `t_0` distinct points. These are uniform by the pads (C1 read-union,
  `κ_0 ≥ t_0`). The `R` rows are determined: `R = U_0 − λ'F1`.
- Hence **no pads above level 0 and no masks inside fold sumchecks**, so nothing depends on characteristic.
- The leakage ledger is B0's ledger with `g1 ↦ ρ_mask`, `γ ↦ λ'`, `u1 ↦ U_0` (never sent), `µ' ↦ a`.

### 4.2 Recursive schedule (mathematical)

- **Per-level reduction.** Level `i` holds an `ℓ_i × c_i` matrix, with `S_i := c_i ℓ_i` cells. Folding gives a vector
  of length `ℓ_i`, recommitted as `ℓ_{i+1} × c_{i+1}`. So `S_{i+1} = ℓ_i` up to ceiling padding, a factor
  `c_i = 2^{k_i}` shrink per level.
- **Terminal size.** `T = ℓ_r = S_0 / Π_{i=0}^{r} c_i = S_0 / 2^K` (up to ceilings), where `S_0 = c_0 ℓ_0 = s_0 + c_0κ_0`.
- **Number of levels** for a target `T ≤ T_max` with uniform fold `k`: `r + 1 = ⌈(log2 S_0 − log2 T_max)/k⌉`. Then
  `K = Σ k_i ≈ log2(S_0/T)`.
- **Bottoming out.** In the full-mask design no level `i ≥ 1` needs pads, so `T` may be as small as desired. With
  per-level ZK encodings (small-mask design, U-E2), `ℓ_i ≥ κ_i ≥ t_i` forces `T ≳ t`.
- **Admissibility over GF(2^128).** Unique decoding with `t_i ≤ M_i`, `d_i ≤ 127`, and the error budget below. In
  practice the per-challenge MCA term `M_0/|F|` caps the per-column length: `M_0 ≲ 2^{24}` for `λ = 100`.
  Larger `N` is absorbed by more columns `c_0`, which costs row width.

### 4.3 Per-level error (unique decoding; exact rationals in V02/V03)

| Round | Term | Source to check (not verified here) |
|---|---|---|
| front: `τ, ε, α_1..α_k, λ, η` | `k/\|F\|, 1/\|F\|, 3/\|F\| each, 2/\|F\|, 2/\|F\|` | G03 §9.5 (unchanged) |
| mask line `λ'` (level 0) | `ε_mca(C_0^{≡c_0}, δ_0) + 1/\|F\|` (aggregate fixed first), plus the W2 blinder terms | ArkLib `rs_mcaError_le_of_le_relUDR` (`M/\|F\|`); z-lean `MCA_unique_decoding_bound` |
| each fold round `γ_{i,h}` | `2/\|F\| + ε_mca(C_i^{≡2^{k_i−h+1}}, δ_i)`, with `ε_mca ≤ M_i/\|F\|` | as above; interleaving factor: U-E4 |
| code switch `i < r`: `(Q_i, ζ_i)` | `1/\|F\| + (1−δ_i)^{t_i}` (with replacement) | ζ batching: a nonzero vector against a uniform `ζ`. Spot check: G03 §9.4 shape. |
| terminal | `(1−δ_r)^{t_r} + (1−δ_2)^{t_2}` | G03 §9.4 |

Per level: `ε_i = k_i·(2 + M_i)/|F| + 1/|F| + (1−δ_i)^{t_i}`, plus the level-0 line term. The total must be
`≤ 2^{−λ}`. With `r+2` query rounds, each round's query target is about `λ + log2(r+2)` bits (Part C: `2^{−101}…2^{−103}`).

The RBR state for code-switch levels (unique decoding, ζ-batched consistency) **is not established anywhere**. Rust
gives a sketch, and Zook Thm 9.10 uses OOD and list decoding with `char ≠ 2` only in its ZK clause. This is a
G03/G04 soundness obligation (U-E3). It does not affect cost.

### 4.4 Cost formulas (CS-route; B0 is `k_0 = 0, r = 0, ω = 1, T = K1`)

Let `w_0 = (1+ω)c_0` and `w_i = c_i` for `i ≥ 1`.

- **Proof length:**
  `L_tot = (1+ω)c_0M_0 + Σ_{i=1}^{r} c_iM_i + 2n2 + K2 + T + 2K + 3k + 4`.
- **Reads (exact distinct maximum, non-adaptive):**
  `Q_tot = 3k + 4 + Σ_{i=0}^{r} (2k_i + t_i·w_i) + T + 2t2 + K2`.
- **Explicit cells:**
  `E_tot = 3k + 4 + 2K + T + K2`.
- **Rounds:**
  `R_tot = (k+4) + 1 + K + r + 1 = k + K + r + 6`.

B0 at its degenerate point: `Q = q + κ1 + κ2 + 2t1 + 2t2 + 6k + 9` (= G03's `n_w + 6t + 6k + 9`) and `R = k + 6`.
`e00_costs.out` Part U checks the identity at three sizes, and Part B regresses B0 against the G03 Profile M rows
(proof cells 17 830 535 and reads 1 050 247 at `(2^20, 2^20)`).

**Prover** (unit charges as in §9; `E(M, ℓ) = (M/2)·⌈log2 ℓ⌉` multiplications per LCH14 encoding):

```
T_P ≤ c1·(nnz + m)                               (Az, Bz, Cz; eq(τ); r_M(α))
    + c2·m                                       (cubic suffix-masked zero-check, O(m) by halving)
    + (1+ω)·c_0·E(M_0, ℓ_0)                      (level-0 encodings)
    + Σ_{i=1}^{r} c_i·E(M_i, ℓ_i)                (code-switch encodings)
    + Σ_{i=1}^{r} min(t_{i−1}·ℓ_{i−1}, E(M_{i−1}, ℓ_{i−1}))   (code-switch kernels; transposed encode)
    + c3·S_0                                     (aggregate, U_0, fold sumchecks: Σ_i S_i ≤ 2S_0)
    + 2·E(n2, K2) + c4·(S_0 + c_0κ_0 + K2 + 3k)  (W2/G2; coin sampling)
```

This is quasi-linear: `O(nnz + (S_0/ρ_0)·log S_0)`.

**Verifier setup:** `V_set ≤ c·nnz` for building CSR/CSC from `idx`, plus `O(e²)` for the basis constants
`W_j(β_j)^{-1}`, `j < e`. Encoding tables are not needed by the verifier.

**Verifier online:**

```
V_in ≤ n_x + (m + 2·nnz)                  eq(α) table, three transposed sparse products
     + c·(q + k)                          σ1 assembly, public parts ⟨r_M^pub, x⟩, E = eq(τ,α)
     + c·S_0                              folding the public part of the level-0 kernel through all K rounds
V_pf ≤ c·[ Σ_{i=0}^{r} t_i·(w_i + d_i + k_{i+1})    rows, What_j(x_q), tensor scalars
         + (1 + Σ_i t_i)·T                          terminal basis vectors and dot products
         + k + K + t2·K2 ]                          sumcheck reconstruction; W2 mini terminal
```

### 4.5 What makes `V_pf` sublinear (a design requirement for G03)

The novel basis is a tensor basis: `b_i(x) = Π_{j ∈ bits(i)} Ŵ_j(x)`.
- If `ℓ_{i+1}` is a **power of two** and `v_{i+1}` is laid out **column-major** (column index = high bits), then
  `Σ_c eq(γ)_c b_{c·ℓ_{i+1}+j}(x) = [Π_h ((1+γ_h) + γ_h Ŵ_{log ℓ_{i+1}+h}(x))]·b_j(x)`.
- So each code-switch vector folds to a scalar (cost `O(k_{i+1} + d_i)`) times a length-`ℓ_{i+1}` basis vector.
- Carried to the terminal, this costs `O(T)` per query point.

Without power-of-two column lengths the factorization fails. That is the case in Rust (`m0 = 10390`, `L1 = 650`;
delta D8), where Rust's verifier instead pays `(D0/2)·log2 m0` for `accumulate_points`, which is linear in `n`.

### 4.6 Extractor and simulator (algorithms; costs for B01)

**Extractor `E_CS(x, Π, ())`** projects the witness block from `Dec_0` applied to the W columns of `Π_1`. It extends
G04-D2 and G03 §9.1 from one column to `c_0` columns. `Dec_0` is the **interleaved unique decoder**:
1. Decode each of the `c_0` W columns with an explicit RS unique decoder `D_RS` at radius `δ_0`.
2. Re-encode the results and compute the set `D` of rows where any column disagrees.
3. Output the messages (pads stripped, chunks concatenated, witness projected) iff `|D| ≤ δ_0 M_0`. Otherwise output
   the default `0`.

This agrees **exactly** with the analysis decoder `dec_0` (`some v` iff `Close_0(Enc v, y)`, G03 §4.3 lifted to rows):
- If `y` is interleaved-close to `Enc v`, every column is close, `D_RS` returns `v`'s columns, and `|D| ≤ δ_0 M_0`.
- Conversely, a passing check certifies closeness, and uniqueness gives `v`.

Cost: `T_E ≤ c_0·T_dec(M_0) + c_0·E(M_0, ℓ_0) + c_0M_0 + q`.
- **Must:** `T_dec` is an explicit polynomial. Berlekamp–Welch by Gaussian elimination is `O(M_0³)` field operations,
  inversions included.
- **Should:** `O(M_0²)` (Berlekamp–Massey/Gao with schoolbook arithmetic) or quasi-linear (fast arithmetic in the
  novel basis; availability unverified, U-E5).

Reading all of `Π_1` costs `(1+ω)c_0M_0` cell reads. The extractor is deterministic, uses no coins, never sees
challenges, never consults `R`, and its cost is independent of success probability.

For B0, set `c_0 = 1`. Note that `M_0^3` is astronomically large concretely (`2^69` at `M_0 = 2^23`). That is
acceptable for the **meaning** of knowledge soundness (polynomial and explicit), but B01 must state it honestly.

**Simulator `S_CS(x; ρ, Y)`** follows the G03 §11.2 pattern. Its coins are:
- `Y = (T_sc ∈ F^{3k+1}, (T,U) ∈ F², U_0 ∈ F^{c_0×ℓ_0}, u2 ∈ F^{K2})`;
- random functions `f_W : L_0 → F^{c_0}` and `f_2 : L_2 → F`.

It computes:
1. the public data (`V_in` cost);
2. `a`;
3. the honest post-`λ'` computation on `U_0`: folds, level codewords at the queried rows, terminal;
4. level-0 `R` rows as `Enc(U_0)(x_q) − λ' f_W(x_q)`;
5. `G2[s]`.

It then runs **the same** Query program on the virtual proof.

Cost: `T_S ≤ V_in + T_P,post-λ' + min(t_0·S_0, c_0·E(M_0,ℓ_0)) + (accessed coin cells)`, which is quasi-linear. It
uses no witness, no relation oracle and no rejection loops; coins are finite (G02 A7).

Paper accounting may charge only the accessed entries of the random functions (lazy sampling equivalence), or the full
tables (`c_0M_0 + n2`, still linear). B01 must say which.

---

## 5. Acceptance criteria

### 5.1 Formal-core and paper criteria

"Meets E00" means every row below holds for **every admissible parameter tuple** of the frozen family. Constants
`c, c1…` must be **explicit numbers** in B01, and no hidden super-linear term may appear.

| ID | Requirement (inequality) | Level | B0 | CS-route |
|---|---|---|---|---|
| **FC-0** | Algorithm identity. The cost analysis is about `model.protocol.prover`, `model.protocol.verifier`, the named extractor (I04/S06) and the named simulator (M03/M08), or algorithms proved equal to them. B01 gives a name-to-pseudocode map. | P (O) | – | – |
| **FC-1** | `L_tot` equals the §4.4 formula (data), and `L_tot ≤ (1+ω)·S_0/ρ_0 + 2·S_0/(c_0·ρ_min) + O(n2 + K2 + T + K + k)`, i.e. linear with leading constant `(1+ω)/ρ_0`. | L (data) + P | meets (`≈ (2/ρ+1)q`) | meets |
| **FC-2** | `Q_tot` is proved as an exact `QueryBound` (V01) equal to the §4.4 formula, and **contains no term proportional to `q`, `N` or `nnz`**. Equivalently, `Q_tot ≤ 3k + 4 + 2K + Σ_i t_i w_i + T_max + 2t2 + K2` with every summand independent of `q` apart from `k, K ≤ log2` terms. | **L** | **fails** (`q` term) | meets |
| **FC-3** | Explicit cells `E_tot ≤ 3k + 4 + 2K + T + K2` with `T ≤ T_max` (a profile constant). For every admissible `N` the family contains a schedule with `T ≤ T_max`, so `r` is allowed to grow with `N`. | L (via V01) + P | **fails** (`T = K1 ≥ q`) | meets |
| **FC-4** | `R_tot = k + K + r + 6`. Since `K ≤ ⌈log2 S_0⌉`, this is `≤ 2k + r + 8` whenever `S_0 ≤ 4N`, i.e. `O(log N)`. | L (data) | meets (`k+6`) | meets (Part C: 31, 40, 49) |
| **FC-5** | `T_P` is bounded by the §4.4 form: leading term `(1+ω)c_0·E(M_0, ℓ_0)` (exact butterfly count), all other terms linear in `nnz, m, S_0` with explicit constants. Excluded: dense `N²` matrix access, `t·S_0` point evaluations at level 0, any enumeration. | P | meets | meets |
| **FC-6** | `V_set ≤ c·nnz + O(e²)`, depending only on `(idx, params)`. | P | meets | meets |
| **FC-7** | `V_on = V_in + V_pf` with `V_in ≤ n_x + m + 2nnz + c(q + k + S_0)` (stated as input and index reading, **not** called sublinear) and `V_pf` bounded by the §4.4 form, **independent of `q`, `N`, `nnz`** apart from logarithmic factors. | P | **fails** (`V_pf ≥ q`: `⟨u1,σ1⟩` and `t·K1` or `n1 log K1` for `Enc1(u1)[S1]`) | meets with §4.5 layout. Rust as implemented: no (D8, D15). |
| **FC-8** | Index representation per §3.4: sparse `idx`, denotation lemma, `nnz`-costed access. Online bounds never charge dense evaluation. | P (G05 data) | – | – |
| **FC-9** | The extractor is the §4.6 explicit algorithm (or another explicit decoder). (i) Exact agreement with the analysis decoder on **all** words. (ii) `T_E ≤ c_0·T_dec(M_0) + O(c_0 E(M_0,ℓ_0) + q)` with `T_dec` an explicit polynomial (must: `≤ c·M_0³`). (iii) No search over `F^q`, lists, challenge spaces or `R`; `Classical.choose` is allowed in the analysis only. (iv) Straight-line and deterministic, with a worst-case bound independent of success probability. | P (O, recommended) | meets (`c_0 = 1`) | meets |
| **FC-10** | The simulator is the §4.6 explicit algorithm. Witness-free, finite coins, no rejection loops. `T_S ≤ V_in + T_P,post + O(c_0 E(M_0,ℓ_0)) + (coin cells)`, quasi-linear. The output is produced by running the actual Query program on the virtual proof. | P | meets | meets |
| **FC-11** | **GF128 nonvacuity.** For `N ∈ {2^16, 2^20, 2^24}` (`n_x = 64`) there are admissible profiles with: `Σκ ≤ 2^{−100}` exactly (V03/V04); `T ≤ 512`; `E_tot ≤ 1024`; and for `N ≥ 2^20`, `Q_tot(CS) ≤ Q_tot(B0)/32` at the same radius family and `λ`. The primitive costs of §9 are justified for `F = Field128` and the frozen codes. | L (numbers) + P (primitives) | **fails** | meets (Part C: ratios 10.0, 121.9, 1561.6; `T` = 264, 257, 257; `Σκ ≤ 2^{−100}`) |
| **FC-12** | Randomness. Prover coins `= S_0 (ρ_mask) + c_0κ_0 (pads) + (3k+1) (suffix masks) + 2 (ρ1, ρ2) + κ2 + K2 (p2, g2)` cells (FM design). Verifier challenges as in §4.1. Challenge types finite and nonempty. Any choice of `F` versus `F^×` is reflected in the ledger. | L (data) + P | meets | meets |

Notes:
- FC-2 assumes fixed column widths `c_i`. Over GF(2^128) the unique-decoding MCA term caps the per-column block
  length at some `M_0^max` (about `2^{23}` for `λ = 100`; U-E7). Beyond that, `c_0` must grow like
  `S_0/(ρ_0 M_0^max)`, and `t_0·w_0` becomes proportional to `N` with coefficient about `2t_0/(ρ_0 M_0^max)` (about
  `2^{−12}`). This is an inherent fixed-field limit, not a design choice. G03 must state it as the admissible `N`
  range of the succinct profiles rather than hide it.
- FC-11's thresholds (`T_max = 512`, `E_tot ≤ 1024`, ratio ≥ 32, budget `2^{−100}`) are **E00 proposals** (D-3). Any
  change is an E00 amendment, not a G03-local edit.
- The ratio criterion is deliberately relative: it stays meaningful under G03's stricter `3δn < d` radius, where every
  `t` grows to about 200–256 for both constructions.
- At `N = 2^16` the ratio is only 10, so FC-11 imposes the ratio only for `N ≥ 2^20`.

### 5.2 Benchmark-delivery criteria (not part of `Model.Capstone`; B00/B02)

| ID | Requirement |
|---|---|
| BD-1 | Every delta in §8 has an owner and a resolution: adapt Rust, or **withhold** the measurement. |
| BD-2 | Parameter tables keep four columns separate: ideal-IOP error (V04); compiled claims (Merkle/FS/QROM losses, the hiding of the actual commitment, the compiler's hypotheses checked); field-cell costs (FC-1…FC-4); measured bytes and time. |
| BD-3 | A compiled-size formula from the IOP counts is checked against the implementation's `proof_len`. Example for Rust: `4 + 16·(explicit cells) + Σ_i t_i·(16w_i + 32(d_i − 7)) + 32·(roots + 2^7 cap nodes per tree)`; Part R reproduces 151 876 bytes. |
| BD-4 | The theorem and implementation revisions are pinned. Reference-vector agreement (transcript, encodings, decisions) is tested on sample instances. **No claim** of Rust machine-code verification. |
| BD-5 | Security conventions are matched: the Rust per-round 110-bit target versus the theorem's `Σκ ≤ 2^{−λ}`. Measured numbers are reported only at the achieved, matched convention. |
| BD-6 | No existing timing or byte count (`rust/bizook` bench, `comparisons/`, complete-credential numbers) is attached to B0, to the R1CS front end, or to any CS-route instance, unless the correspondence for that exact instance is established. |

### 5.3 Which cost criteria E00 would like machine-checked later (optional E01–E04, priority order)

1. **MC-1 (high value, low effort): FC-9(i), extractor agreement.** A computable `Dec_0` with `Dec_0 = dec_0`, and
   `E_named = projW ∘ Dec_0 ∘ (·0)`. This makes G04's "no search" policy (DOSSIER F5) kernel-checkable. The cost bound
   can stay on paper.
2. **MC-2: FC-7's split.** The instrumented verifier's proof-dependent charge is `≤` the `V_pf` formula, with no
   `q`-dependence. This is the claim most likely to be misstated in prose.
3. **MC-3: FC-5 prover quasi-linearity and FC-10 simulator cost.** Lowest priority.

FC-1, FC-2, FC-4, FC-11 (numbers) and FC-12 (data) are **already mandatory Lean** through the model data and V01/V04.
No optional task is needed for them.

---

## 6. B0 classification

**Verdict: base case + reference baseline. NOT a justified final construction under E00.**

| Role | Holds? | Why |
|---|---|---|
| **Base case** | **Yes** | B0 is the CS family at `(k_0 = 0, r = 0, ω = 1, T = K1)` (Part U: formulas identical). The correspondence is `g1 ↔ ρ_mask`, `γ ↔ λ'`, `µ' ↔ a`, `u1 ↔` terminal, `S1` checks ↔ terminal consistency. Its front end (rounds 1…k+4) is reused **verbatim**. So are the obligations A1–A8, R03–R08, M01/M04, the product gadget and the hidden linear claim, the extractor `E_B` (generalized to `c_0` columns), and the leakage ledger. Its blinded terminal (A5, C05, M05) is reused for W2's mini terminal and is the template for the CS terminal checks. |
| **Reference baseline** | **Yes** | A fully specified, independently reviewed construction with checked exact HVZK laws (G02 review B2; G03 Z1) and a smaller proof surface. It may be completed as a milestone theorem labeled **"non-succinct reference construction"** in target naming. Its completion does not discharge deliverable 2/4 efficiency. |
| **Justified final** | **No** | It fails FC-2, FC-3, FC-7 and FC-11 (table in §5.1). Against the CS-route at equal conventions (Part C): reads 66 314 vs 6 611 (N = 2^16), 1 049 378 vs 8 610 (2^20), 16 778 042 vs 10 744 (2^24); explicit cells `≈ q` vs ≤ 494; proof-dependent verifier work 25×–5182× larger. Proof length (ratio 0.97) and prover encoding (B0 is 1.2× more) are comparable, so the extra cost of the CS-route is proof complexity, not resources. Proof convenience is not a justification (SCOPE_UPDATE). The only legitimate path to "final" is an **E00 amendment** (U-E1/D-1), for example the user accepting read-linear verification. |

**Explicit cost comparison, symbolic (§4.4):**

| Measure | B0 | CS-route |
|---|---|---|
| `Q_tot` | `q + κ1 + κ2 + 2t1 + 2t2 + 6k + 9` | `3k + 4 + Σ_i(2k_i + t_i w_i) + T + 2t2 + K2` |
| `E_tot` | `q + κ1 + K2 + 6k + 5` | `3k + 4 + 2K + T + K2` |
| `L_tot` | `2n1 + 2n2 + K1 + K2 + 3k + 4` | `(1+ω)c_0M_0 + Σ_{i≥1} c_iM_i + 2n2 + K2 + T + 2K + 3k + 4` |
| `R_tot` | `k + 6` | `k + K + r + 6` |
| `V_pf` | `Θ(q)` (`⟨u1,σ1⟩`) + `min(2t1K1, (n1/2)log K1)` | `O(Σ t_i(w_i + d_i) + (1+Σt_i)T + K)` |
| `V_in` | `n_x + m + 2nnz + O(q)` | same, `+ O(S_0)` kernel fold |
| `T_P` | `2E(n1,K1) + O(nnz + m + q)` | `2c_0E(M_0,ℓ_0) + Σ_{i≥1}(…) + O(nnz + m + S_0)` |
| `T_E` | `T_dec(n1)` | `c_0·T_dec(M_0)` (smaller code) |
| `T_S` | `O(V_in + min(t1K1, E(n1,K1)))` | `O(V_in + T_P,post + c_0E(M_0,ℓ_0))` |

---

## 7. What G03 must specify so that it cannot close on proof convenience alone

G03 closes against E00 only if its frozen specification provides all of the following.

1. **A family membership.** The frozen construction is a member of a family (the CS-route or another) whose
   parameters include the schedule `(r; k_0..k_r)`, column layout, codes `C_i` (domain, basis, rate, pad layout), radii
   `δ_i`, queries `t_i`, pads `κ_0` (and `κ_i` if small-mask), terminal type and size, the consistency-batching
   mechanism (`ζ` or OOD/zero-evader), and challenge domains and order.
2. **All of FC-1…FC-12** written as formulas in those parameters, with the inequalities shown on paper and handed to
   B01/V01/V04.
3. **The recursive schedule**: per-level reduction, terminal size, number of levels as a function of `N` and
   `T_max`, and the per-level error terms with named library sources and admissibility (§4.2–§4.3). It must say
   explicitly that `r` grows with `N`.
4. **The ZK ledger per level**: the read-union rule (C1) at level 0, the argument that levels `≥ 1` are functions of
   `U_0`, the single-aggregate rule, and the never-reveal list extended to `ρ_mask`, `F1` rows outside `Q_0`, the W1/W2
   split of the aggregate, and any OOD value.
5. **The RBR state and bad events for code-switch levels** in the unique-decoding regime, with the G04 route R2 shape
   (extraction still from `Π_1`).
6. **The B0 classification** of §6, recorded in the SPEC. If a staged delivery is chosen (B0 milestone first), the
   CS-level tasks must be registered before G03 closes, and target names must distinguish the reference theorem from
   the efficient construction.
7. **Named extractor and simulator algorithms** (§4.6) with their B01 obligations, and the computable-decoder
   agreement (MC-1) registered.
8. **The delta list** (§8), adopted or amended, for B00.

### 7.1 Finding on the current G03 draft (read-only, `SPEC.md` sha256 `ebbca64c…`)

The draft freezes `Bizook.B0` as the construction (§0, §14.1 names `B0.*`). Its §8.3 states that the verifier "reads
`u1` in full … **not succinct**. Succinctness … is out of scope (§16 O8)".
- Under SCOPE_UPDATE ("G03 MUST NOT SILENTLY FREEZE B0 AS THE FINAL EFFICIENT PROTOCOL") and FC-2/FC-3/FC-7, this draft
  **does not meet E00**.
- Its B0 content (front end, pad-first layout, full-field challenges, unique decoding, named extractor, simulator) is
  compatible with the CS-route and should be retained as the base case.
- **Recommended G03 action:** keep the SPEC as "B0 = base case/reference", and add a CS-level section satisfying items
  1–8. Alternatively, request an E00 amendment with user sign-off.

I did not write to G03's directory. The coordinator should relay this.

---

## 8. Delta list: mathematical construction versus benchmarked `rust/bizook` (`bizook3`)

Source: `rust/bizook` files hashed in §1. Each item names the difference and the consequence for B00/B02. "Theorem"
means the CS-route of §4 with B0's front end (G03 SPEC conventions).

| # | Area | Theorem (intended) | `rust/bizook` as implemented | Consequence |
|---|---|---|---|---|
| D1 | Relation | Square R1CS `cs.Sat x w` over `Fin p ⊕ Fin q`, public `x` | Masked **vector opening**: `⟨a,w⟩ = b`, `w[l]·w[r] = w[o]` for public triples, `w[m] ∈ GF(2^16)`. The R1CS-to-form reduction is in the external C++ frontend (zkgolf/GordieHowe), not in this repo. | The front end has no Rust counterpart. Implement it, or report benchmarks as a different relation (withhold R1CS claims). |
| D2 | Statement / commit order | `Π_1` is sent after `x` is fixed; `cs` is a model parameter | `commit(w)` happens **before** `(form, target)` is known; the root, form hash, target and context form the statement | The two-phase API is not the IOP shape. It needs a committed-witness relation or an adaptation argument. |
| D3 | Front-end reduction | `τ`; suffix-masked cubic zero-check (`3k+1` coins); one product gadget `(ρ1, ρ2, π, σ)`; `(T,U)`; batch `(1, η, η²)` | Per general triple `z_k = ρ_k + t·W[left]`, with cells `ρ_k`, `π_k` in the extended witness; squarings batched by independent `μ_j` with `(ρ, σ = ρ²)`; relations batched by independent `η_i` (`3 + 2·general` of them) | Different reduction and error terms (DESIGN "Products") |
| D4 | Challenges | `τ ∈ F^k`; `ε, α, λ, η, λ', γ_{i,h}, ζ ∈ F`; index tuples with replacement | All full-field from SHA-256 (16 bytes); indices from 8 bytes masked to `d` bits; many independent challenges (`μ` per squaring, `η` per relation, `ζ` per query) | Ledger shapes differ; FS/ROM modelling is a separate layer |
| D5 | Masks | FM design: `ρ_mask` over `c_0×ℓ_0` committed in `Π_1`; **one aggregate** with the W2 blinder; front-end suffix masks | FM over 8 columns × `m0` committed at `commit`; `c_r = ⟨abar, r⟩` alone (no W2 analogue); no front-end masks (no zero-check) | Same mechanism at level 0; front-end masking is absent in Rust |
| D6 | Pads | Pad-first per column (G03 C2, aligned block `L = 0`), `κ_0 ≥` distinct level-0 reads | High pads at `L0 + j` with `L0` a multiple of 256 (`b_{L0+j} = b_{L0}·b_j`; `b_{L0} ≠ 0` on the `2^64`-offset domain); `P0 = t(L0+256, D0) + 8` | Layouts differ. Rust's `+8` slack serves compiled-leaf min-entropy (DESIGN ZK item 5), which is not an IOP requirement. |
| D7 | Code / domain | Novel-basis RS on `β_{d_i} + span(β_0..β_{d_i−1})` for a fixed abstract `F_2`-basis `β` (G03 §4.1) | `x_i = 2^64 + i`, `β_j = x^j` (polynomial-basis bits), offset `β_64`; `MAX_LOG = 26` | Concrete basis choice and isomorphism needed for reference-vector agreement (D18) |
| D8 | Rates / lengths | Profile parameters; **power-of-two column lengths** for §4.5 | `D0 = 2^⌈log2 4(L0+256)⌉` (rate 0.159 at the credential size), 8 witness + 8 mask columns; `D1 = 2^⌈log2 8L1⌉` (rate 0.079), 16 columns; `m0 = 10390`, `L1 = 650`, not powers of two | Rust's verifier cannot use the tensor shortcut (FC-7) |
| D9 | Query rule | Least `t` with `(1−δ)^t ≤` round target; radius from the frozen family (relUDR or `3δn < d`) | `t = ⌈SEC / −log2((1+ρ)/2)⌉ + 1` via `f64`; radius exactly `(1−ρ)/2` (= relUDR boundary) | The G03 default `3δn < d` would raise `t`: G03 Profile M uses `t = 256` at `δ = 6/25`, against 148 (rate 1/4) or 122 (rate 1/8) at relUDR, i.e. about 1.7–2.1×. `f64` rounding is an implementation artifact. |
| D10 | Security convention | `Σ_r κ_r ≤ 2^{−λ}` (BoundsValid), every term proved | Per-round target 110 bits ("every round ≥ target"); plain sum 2^-108.98. Proximity terms quoted "from memory" (BCIKS20 `D/\|K\|`, row-wise interleaving without column factor). | Not comparable without re-derivation (BD-5, U-E4) |
| D11 | Recursion schedule | Parameterized `r`, `k_i`, `T ≤ T_max`; `r` grows with `N` | Fixed `r = 1`: fold 2^3, switch to 16 columns, fold 2^4, clear terminal `v2` of `L1 = ⌈m0/16⌉ ≈ n/128` cells | The Rust shape is a member of the family only for its `(r, k_i)`. Its terminal is linear in `n` (Part S: `T = 8200` at 2^20, `131080` at 2^24). |
| D12 | Code-switch consistency | `ζ`-batched evaluation claims folded into the linear claim (or OOD); verifier tensor evaluation | `ζ`-batched; verifier `accumulate_points` = transposed encode over the full `D0` domain, `(D0/2)·log2 m0` multiplications | Same idea; the verifier cost class differs (D15) |
| D13 | Fold sumcheck / bit order | Degree-2 compressed `(c0, c2)`; front end cubic `(c0, c2, c3)`; G03 uses the LSB-first cube (ArkLib `MLE'`) | Degree-2 `(c0, c2)`, top bit first, `eq` weights `(1+x, x)`, column index = high bits | The bit-order map must be fixed in B00 |
| D14 | Rounds | `k + K + r + 6`; `(Q_i, ζ_i)` may share a round | 13 public-coin phases (Part R), with separate phases for `q0` and `ζ` because openings are absorbed before `ζ` under FS | Round correspondence is not 1-to-1 |
| D15 | Verifier work | `V_in` (index and form) + `V_pf` sublinear (§4.5) | Materializes the kernel of length `8·m0` (form, `O(n)`); code-switch accumulation `Θ(D0 log m0)`; `t1` basis vectors of length `L1` | Total `O(n log n)`; the proof-dependent part is not sublinear as implemented |
| D16 | Compiled layer | Ideal IOP; Merkle/FS/QROM separate | Row-leaf SHA-256 Merkle trees (tags `bz3-leaf/node`), **unsalted** leaves, cap level 7 (128 nodes per tree); FS SHA-256 chain binding version, SEC, layout, triples, members, root, `SHA256(form)`, target, context | Compiled hiding relies on pad slack and ROM (DESIGN ZK item 5). A compiler citation must check this (SCOPE). |
| D17 | Statement binding | `x` explicit; `cs` fixed | The form is absorbed **as a hash** | Binding relies on collision resistance |
| D18 | Field representation | `GaloisField 2 128` (abstract) | Polynomial basis `x^128+x^7+x^2+x+1`, little-endian bytes | Needs an explicit isomorphism or reference vectors (old CAPSTONE_PLAN A01–A03), not machine-code proofs |
| D19 | Randomness | Uniform finite coins | 32 bytes of `/dev/urandom`, SHA-256 counter DRBG; one-opening API flag; no erasure | Implementation assumption, outside the IOP |
| D20 | Extended witness features | General R1CS only | GF(2^16) membership chains (15 cells and 16 squarings per member) | An application concern: express it as R1CS constraints |
| D21 | Parameter bounds | Admissibility per §4.2 | `n ≤ 2^24`, triples and members `≤ 2^20`, `P0 ≤ 256`, `d ≤ 26`; `BZ3_SEC` env override changes the layout | Benchmarks must pin SEC and record the bounds |
| D22 | Measurements | None exist for the theorem's construction | Commit 20.3–21.6 ms, prove 4.1–4.3 ms, verify 1.8–1.9 ms, 151 876 B at `n = 80 724`, 138 triples, 64 members, SEC 110 per round, M1 Pro, 1 thread. The complete credential (472/178 ms, 315 KB) includes the external C++ frontend. | **Cover only this opening on that statement** (BD-6). Not B0, not R1CS, not other CS parameters. |
| D23 | Older kernel | – | `PROTOCOL_AUDIT.txt` / `Bizook/Schedule.lean` describe the pre-optimization ZK01/ZK02 kernel (zkgolf repo) with the **linear ZJ01 terminal**, which B0 structurally resembles | Its numbers (e.g. Keccak 26 824 B at `q = 4`, experimental) do not certify B0 either |

---

## 9. What the cost model must contain (B01 required; E01 optional)

**Machine model.** An algebraic RAM over `F`.
- **Charged instructions** (unit charges, reported as a count vector):
  - `add` (XOR in char 2), `mul`, `inv` (counted separately), `sq` (may equal `mul`), `eq-test`;
  - `sample` (one uniform element of `F` or `Fin M`);
  - `readCell` (one proof-cell read, the contract's `Query.read`), `readInput` (one cell of `x`), `readIndex` (one
    sparse triple).
- Index and control arithmetic on `ℕ` is uncharged, but must be bounded by the charged count, i.e. no loops without
  charged work.
- **Excluded:** hashing, Merkle, FS, serialization, memory hierarchy, SIMD, threads, `f64`.

**Setup versus online.** `setup : idx → params → Pre` is charged once. `online : Pre → x → ρ → Π → …` is charged per
proof. The size of `Pre` is reported.

**Primitive cost hypotheses** (abstract in the generic family; to be justified concretely for GF128 in B01):

| ID | Hypothesis | Justification route |
|---|---|---|
| H-enc | `Enc_{C}` on `ℓ` coefficients and `M` points: `≤ (M/2)·⌈log2 ℓ⌉` `mul` and `≤ M·⌈log2 ℓ⌉` `add` per column (LCH14; levels above `2^⌈log2 ℓ⌉` only copy) | Recurrence of `Upstreaming/NovelBasisFFT.transform` (`transform_eq_encode`, `transform_zeroExtend_eq_encode`); Rust `code.rs::encode` structure |
| H-pt | `b(x) ∈ F^ℓ` in `≤ ℓ − 1 + 2⌈log2 ℓ⌉` `mul` given `W_j(β_j)^{-1}`; tensor scalar `Π_h((1+γ_h) + γ_h Ŵ_{a+h}(x))` in `O(k + d)` | Definition of the novel basis as a product over bits (G03 §4.1) |
| H-tenc | Transposed encode on a sparse weight vector: `≤ (M/2)·⌈log2 ℓ⌉` `mul` | Transposition principle; Rust `accumulate_points` |
| H-dec | RS unique decoding at radius `δ`: explicit `D_RS` with `T_dec(M) ≤ c·M³` (Berlekamp–Welch); correct inside the radius, explicit failure outside | Standard. B01 must give the algorithm, including the char-2 arithmetic and inversion count. |
| H-mat | Sparse `M·z` and `Mᵀ·y`: `nnz_M` `mul` + `nnz_M` `add` + `nnz_M` `readIndex` | §3.4; Zook Def 10.1 |
| H-eq | `eq(α,·)` table on `2^k`: `2^k` `mul` (`1+x` is an `add`) | Standard halving |
| H-sc | Cubic zero-check prover `≤ c·m`; degree-2 fold round on length `2s`: `≤ 3s` `mul` (dot, dot-sums, fold) | Standard; Rust `round_message`/`fold` |
| H-inv | `inv` is charged separately. Used only in setup (`≤ e` normalizer inverses) and the decoder. For GF128, `inv ≤` 127 `sq` + `O(log e)` `mul` (Itoh–Tsujii). | Paper |
| H-coin | Sampling from a finite uniform type costs its cell count; no rejection sampling | Contract coins are finite and uniform |

**GF128 instantiation** (B01 required):
- `F = Field128`, `e = 128`; every `d_i ≤ 127` so the affine domain exists.
- The normalizers `W_j(β_j) ≠ 0` for `j ≤ 127` are G03 O1, an **open producer**; H-enc and H-pt depend on them.
- All formulas are evaluated with exact integers for the V04 profiles.
- The mapping "one `mul` ≈ five PMULL plus reduction" is benchmark commentary (B02), never a formal claim. Formal
  operation counts are not Rust machine-code verification.

**Reuse candidates for the optional E01** (not built or audited here):
- VCVio `fc54dd3d` `OracleComp.MeasuredProgram` / `CostModel`.
- ArkLib `51a35e41` `OracleReduction/Security/Resources.lean` (`knowledgeSoundnessWithResources`, measured extractor
  programs).

Their own docstrings warn that **pure Lean code between instructions is uncharged**, so "a program that computes its
result without instructions, for example by exhaustive search, costs zero". E01 must therefore fix a charge table and
forbid uncharged heavy pure code; that is exactly the scope trap. Whether co-importing them with z-lean hits the G01
`Prover` clash is unverified.

---

## 10. Consumers

| Requirement | G03 | G04 | G05 | G06 | V01 | V02/V03 | V04 | B00 | B01 | B02 | H03 | E01–E04 (opt.) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| FC-0 algorithm identity | ✓ |  | ✓ names | ✓ targets |  |  |  |  | ✓ |  | ✓ | E01/E04 |
| FC-1 length, FC-4 rounds, FC-12 coins | ✓ formulas |  | ✓ data `len/rounds/Rand/Coins` |  |  |  | ✓ |  | ✓ | ✓ | ✓ | E02 |
| FC-2 reads, FC-3 explicit/terminal | ✓ | | ✓ | ✓ | ✓ exact `QueryBound` |  | ✓ |  | ✓ | ✓ | ✓ | – |
| §4.2–4.3 schedule and errors | ✓ | ✓ state/bad events | ✓ params, Adm | ✓ |  | ✓ ledger, budgets | ✓ |  |  |  | ✓ | – |
| FC-5 prover, FC-6/7 verifier, FC-8 index | ✓ |  | ✓ `idx` |  |  |  |  | ✓ | ✓ | ✓ | ✓ | E01/E02 (MC-2, MC-3) |
| FC-9 extractor | ✓ | ✓ G04-D2 extended to `c_0` columns | ✓ | ✓ named `E` |  |  |  |  | ✓ |  | ✓ | E03 (MC-1) |
| FC-10 simulator | ✓ |  | ✓ | ✓ named sim |  |  |  |  | ✓ |  | ✓ | E03 |
| FC-11 GF128 nonvacuity | ✓ paper |  |  |  |  | ✓ | ✓ Lean numbers |  | ✓ primitives |  | ✓ | E04 |
| BD-1…BD-6 | ✓ delta adoption |  |  |  |  |  | ✓ ideal error column | ✓ | | ✓ | ✓ | – |

Proof tasks consuming the CS-route via G05/G06 (new child tasks, to be registered by the coordinator):
- C-series: per-level codes, MCA, spot check;
- R-series: fold sumcheck, degree 2;
- I-series: per-level states;
- M-series: FM ledger, level-0 rows;
- S06 and M08: unchanged shape.

---

## 11. Unresolved questions and coordinator decisions

**Decisions needed to close E00:**
- **D-1** Ratify the B0 classification (base case + reference baseline, not final), and that efficiency deliverable 2/4
  requires the CS-route or an equivalent family.
- **D-2** The ZK design for levels: the **full-mask** level 0 (`ω = 1`, Rust's mechanism, characteristic-free;
  recommended) versus small masks with per-level ZK encodings (`ω ≈ 0`, Zook-like; needs A9/A10 degree-2 suffix masks
  and `κ_i ≥ t_i`, so `T ≳ t`).
- **D-3** The FC-11 thresholds: `T_max = 512`, `E_tot ≤ 1024`, read ratio ≥ 32 for `N ≥ 2^20`, budget `2^{−100}`,
  sizes `{2^16, 2^20, 2^24}`.
- **D-4** The decoder exponent in FC-9: is cubic Berlekamp–Welch acceptable as the "must", with quadratic or
  quasi-linear as "should"?
- **D-5** Whether the sparse index `idx` is model data (setup 0) or built in setup; this affects only FC-6.

**Open research and verification items (not blocking E00, blocking G03/B01 downstream):**
- **U-E1** Holography. Sublinear **total** online verification for unstructured R1CS needs index commitments with a ZK
  sparse-evaluation argument. This is out of scope; claim it only if a new gate is opened.
- **U-E2** The small-mask alternative (D-2) and its char-2 suffix-mask fold sumcheck (G02 A9/A10).
- **U-E3** RBR soundness of ζ-batched code switching in the unique-decoding regime (state function, bad events,
  `1/|F|` batching term). Rust has a sketch only; Zook 9.10 uses OOD and list decoding. Owned by G03/G04, then the
  I/R/C children.
- **U-E4** The interleaved MCA term: a row-wise argument without column factor (Rust DESIGN) versus generic Lemma 3.15
  `× #columns`. Candidate library lemma ArkLib `ProximityGap.mcaError_interleaved_eq` (SOURCES ARK-CODES), not checked
  here. A factor `c_0` would tighten admissibility (§4.2) but not change costs.
- **U-E5** Availability of a quasi-linear unique decoder for novel-basis RS with a checkable description (FC-9
  "should").
- **U-E6** The relation mismatch D1: does the delivery need an R1CS front end in Rust, or will benchmarks be reported
  for the vector-opening statement with R1CS claims withheld? (B00.)
- **U-E7** GF128 admissible `N` range for the CS-route. The script uses `M_0 ≤ 2^23` with `c_0 = 16`. Larger `N` needs
  wider `c_0` (row width grows) or a smaller `λ`. G03/V04 must state the range.
- **U-E8** Whether W2 (4 aux cells) is better folded into a level-0 column set than given a mini terminal. The cost
  difference is `O(t2 + K2)`; this is G03's choice.
- **U-E9** The Zook Nov-16 revision remains uninspected (G02 U1). E00 uses Feb-25 statements only as a cost template.
- **U-E10** VCVio/ArkLib cost machinery: build and axiom audit, and the co-import with z-lean (optional track only).

---

## 12. Verified versus unverified claims

**Verified (by computation or direct reading in this task):**
- **Rust layout.** The `rust/bizook` layout, re-derived from `protocol.rs` formulas, matches `DESIGN.md` and the
  bench log exactly. Checked: `used`, `L0`, `P0`, `m0`, `D0`, `t0`, `L1`, `D1`, `t1`, the rates, the 111.06 and
  111.23 query bits, the 1 144 squarings, the 39 relations, and every proof section summing to **151 876** bytes
  (Part R).
- **Rust as an IOP.** Its verifier reads at most **4 940** field cells excluding Merkle data, in **13** public-coin
  phases.
- **Rust terminal.** `v2` has `⌈m0/16⌉ = 650` cells, about `n/126` (Part R); under the fixed shape it grows as
  `s_0/128` (Part S).
- **B0 formulas.** They reproduce G03 Profile M proof cells and reads exactly for `(1001, 1 046 576)` and
  `(2^20, 2^20)` (Part B).
- **Degenerate point.** B0's `(Q, E, L, R)` equal the CS-route formulas at `(k_0 = 0, r = 0, ω = 1, T = K1)` for
  `N ∈ {2^16, 2^20, 2^24}` (Part U).
- **Illustrative profiles.** CS-route profiles exist with `Σκ ≤ 2^{−100}` (exact Fractions), `T ≤ 264`,
  `E_tot ≤ 494`, and read ratios 10.0, 121.9 and 1561.6 against B0 at the same conventions (Part C).
- **Rust verifier code.** `verify_inner` materializes and folds a kernel of length `8·m0`, and runs
  `accumulate_points` over the full `D0` domain (read in `protocol.rs` and `code.rs`).
- **G03 draft.** It declares the verifier "not succinct" and succinctness out of scope (§8.3, §16 O8; read).
- **Zook text.** Thm 11.3 verifier time `O(log ℓ·ℓ_out + ℓ)` (L4015); Def 10.1 transposition (L3631–3643); the
  Thm 10.2 recursion structure (L3646–3860; read).
- **Cost machinery docstrings.** VCVio `MeasuredProgram` exists at pin `fc54dd3d` and its docstring states that pure
  code is uncharged (read).

**Unverified (stated as such above):**
- All soundness and ZK claims of the CS-route: U-E3 (code-switch RBR), the FM ledger re-proof, and the per-level
  error terms as theorems (§4.3 rows cite candidate lemmas only).
- The interleaved MCA factor (U-E4).
- Decoder cost bounds and the existence of a quasi-linear novel-basis decoder (U-E5).
- The constants `c, c1…` in FC-5…FC-10. B01 must derive them; Part C's operation counts are rough leading-term
  estimates.
- The script's `t_i` use the relUDR radius and rate-≤1/4 power-of-two domains. G03's frozen `3δn < d` family would
  raise every `t`; ratios were not recomputed for it (argued robust in §5.1, not computed).
- Whether VCVio/ArkLib cost modules build in this repo's import cone.
- Any timing or byte claim for anything other than the exact Rust instance in D22 (none is made).

---

## 13. Completion template

- **Task ID and status:** E00, **needs-resolution.** The deliverable is complete. Closing the gate needs coordinator
  decisions D-1…D-5 and an independent review. The G03 draft conflict (§7.1) must be relayed to G03.
- **Files changed:** created `evidence/E00/E00.md`, `evidence/E00/e00_costs.py` and `evidence/E00/e00_costs.out`.
  These are evidence only and stay in this repo. Nothing else was edited.
- **Exact theorem names and types:** none. E00 is a design gate. Proposed targets are FC-0…FC-12 (§5.1) and MC-1…MC-3
  (§5.3).
- **Existing theorems reused:**
  - cited only, not ported: G02/G03 formulas; G04-D2; Zook Feb-25 Thms 7.1, 9.10, 10.2, 11.3 and Def 10.1 as a cost
    template;
  - Rust `bizook3` formulas, read and recomputed;
  - local `Upstreaming/NovelBasisFFT` names as the justification route for H-enc.
- **Proof outline:** Define the cost measures and the evidence levels. Write the recursive CS-route as a parameterized
  family with exact cost formulas. Show that B0 is its zero-level point. State the acceptance criteria as inequalities
  in which the decisive ones (FC-2, FC-3, FC-7) forbid `q`-proportional reads, explicit cells and proof-dependent
  verifier work. Check nonvacuity numerically for GF128 sizes and record the Rust delta list.
- **Validation:**
  - `python3 -I evidence/E00/e00_costs.py > evidence/E00/e00_costs.out` exits 0, is deterministic (a rerun diffs
    empty) and runs in about 0.1 s.
  - Every regression line reports OK or IDENTICAL; there is no MISMATCH, DIFFERENT or FAILS.
  - Python 3.13.2.
- **Transitive `#print axioms`:** N/A (no Lean).
- **Remaining assumptions with producers:**
  - U-E3 → G03/G04, then I/R/C children;
  - U-E4 → C03 (MCA);
  - O1 normalizers → C00/F04;
  - H-* primitives → B01 (optional E01/E02);
  - FC-9/FC-10 algorithms → B01 (optional E03; MC-1 recommended);
  - FC-2 → V01; FC-11 numbers → V04;
  - BD-* → B00/B02.
- **Discrepancies found:**
  - (a) The G03 draft fails E00 (§7.1).
  - (b) The benchmarked Rust backend is itself linear-terminal (`n/128`), so "recursive backend efficiency" is a
    constant-factor read reduction at a fixed `r`, not asymptotic succinctness (Part S).
  - (c) The Rust verifier's proof-dependent work is `Θ(n log n)` because of `accumulate_points` and the non-power-of-two
    layout (D8, D15).
  - (d) The Rust crate proves a vector-opening relation, not R1CS (D1).
- **Suggested next steps:**
  - The coordinator ratifies D-1…D-5 and relays §7 to G03.
  - G03 adds the CS-level section.
  - B01 drafts §4.4/§4.6 derivations alongside G03.
  - B00 starts from §8 after G03 closes.
  - Optional E01 should start only if requested, beginning with MC-1.
