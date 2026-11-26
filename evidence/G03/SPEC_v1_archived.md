# G03 — Frozen mathematical Bizook construction (general R1CS over GF(2^128))

Gate G03 ("Freeze complete mathematical Bizook construction"). Lead specification. Date 2026-11-19.
Baseline: **B0** from `evidence/G02/PLAN.md`, with the independent review's corrections C1–C10
(`evidence/G02_review/REVIEW.md`) applied, and with the coordinator's G04 decisions (unique decoding, named
first-message extractor, native route R2; `evidence/G04_prep/DOSSIER.md`) reflected.
This is a specification, not a proof. No contract, target or security predicate is changed. Nothing here is a
Lean theorem unless a Lean name is cited as already proved.

**Status: needs-resolution** (completion template in §18). The construction, formulas, read program, coins,
stage relations, extractor, state/bad-event family, simulator, leakage ledger and parameter predicate are frozen
below. The gate needs coordinator ratification of three named choices (§16 Q1–Q3), and several mathematical
obligations remain open with named producers (§16). None of them is hidden in a definition.

Computational evidence: `evidence/G03/checks/` (stdlib Python, deterministic, independent of the G02 scripts):
`g03_spec_check.py` implements this document's formulas literally (15/15 checks pass, §17), and `g03_params.py`
evaluates the admissibility predicate and the error ledger with exact rationals.

---

## 0. Summary of the frozen construction

One public-coin IOP `Bizook.B0` for the fixed square R1CS `cs : ConstraintSystem p q`
(`Bizook.Capstone.Candidate cs`): statement `x : Fin p → F` (public inputs), witness `w : Fin q → F` (arbitrary
field elements), relation `cs.Sat x w`. Field `F = Field128 = GaloisField 2 128`. With `ℓ = clog2(p+q) ≥ 1`
row variables, it has `ℓ + 6` rounds:

| round | prover string `Π_r` (field cells) | challenge `ρ_r` |
|---|---|---|
| 1 | `W1 = Enc1(p1 ‖ w ‖ masks ‖ tail)` | `τ ∈ F^ℓ` |
| 2 | `µ̃ = s_1(1)` | `ε ∈ F` |
| 2+j (j=1..ℓ) | `(c_{j,0}, c_{j,2}, c_{j,3})` of the masked cubic round polynomial | `α_j ∈ F` |
| ℓ+3 | `W2 = Enc2(p2 ‖ ρ1, ρ2, ρ1ρ2, ρ1·b+ρ2·a)` | `λ ∈ F` |
| ℓ+4 | `(T, U) = (ρ1+λa, ρ2+λb)` | `η ∈ F` |
| ℓ+5 | `G1 = Enc1(g1) ‖ G2 = Enc2(g2) ‖ µ' = ⟨g1,σ1⟩+⟨g2,σ2⟩` | `γ ∈ F` |
| ℓ+6 | `u1 = g1 + γ f1 ‖ u2 = g2 + γ f2` | `(S1, S2) ∈ (Fin n1)^{t1} × (Fin n2)^{t2}` |

The verifier has no explicit sumcheck check. It reconstructs the running claim from the compressed rounds,
computes public linear forms `σ1, σ2` and a target `µ`, and accepts iff
(i) `⟨u1,σ1⟩ + ⟨u2,σ2⟩ = µ' + γµ`, and
(ii) `Enc_i(u_i)[s] = G_i[s] + γ·W_i[s]` for every `s ∈ S_i`, `i = 1, 2`.

Its read program is non-adaptive and fixed (§8). Codes are novel-basis Reed–Solomon codes on affine cosets with a
**pad-first aligned pad block** (C2). The decoding regime is **unique decoding** with radius `3δ_i n_i < d_i`. The
extractor decodes `Π_1 = W1` and keeps the witness block. Knowledge soundness follows the native route R2, with
errors
`κ = (ℓ, 1, 3,…,3, 2, 2, 1+n1+n2, max_i(1−δ_i)^{t_i})` (the first six over `|F|`). HVZK is perfect (`ζ = 0`) through
one block-triangular change of variables over the whole view.

---

## 1. Sources and pins (read for this spec)

| Object | Path / pin |
|---|---|
| Contract (frozen, normative) | `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Review/R1CS.lean` |
| Targets | `Bizook/Capstone/Targets.lean` (`Candidate`, `Targets.*For`), `Bizook/Capstone/Field.lean` |
| Scaffold | `Bizook/Scaffold/{README,SOURCES,WORKER_PROMPT}.txt`, `tasks.json` (G03–G06, F, I, R, C, M, P, S, V cards) |
| Reuse ledger | `evidence/G01/REUSE_LEDGER.txt` (Z1–Z8, A1–A33) |
| Baseline + review | `evidence/G02/PLAN.md` (B0), `evidence/G02_review/REVIEW.md` (C1–C10) |
| G04 pre-research | `evidence/G04_prep/DOSSIER.md` (+ `NativeRoute.lean`: `nativeState`, `TerminalLaw`, `knowledgeSound_of_firstMessage_badEvents`) |
| Integrated closures | `evidence/{F02,F03,I00,I01,M00,M06}/CLOSURE.txt` |
| ArkLib | `.lake/packages/Arklib` @ `51a35e417c2ebbace76e4fff746d3f521bf1f812` (Spartan Algebra/ZeroCheck/Batching, Sumcheck Spec, RandomEvaluation) |
| z-lean | `.lake/packages/sumcheck` @ `d6202f1fd5d51d001158313e20a66bc26a0be414` (LinearCodes.MCA) |
| Local Lean | `Bizook/MaskAlgebra.lean`, `Bizook/MaskTargets.lean`, `Bizook/Proofs/Mask{,2}.lean`, `Bizook/Model/{PadPrivacy,NovelPadPrivacy,NovelPadQueries}.lean`, `Upstreaming/{NovelBasis,NovelBasisDegree,NovelBasisFFT,NovelBasisPad,NovelBasisRank,InterleavedDistance}.lean` |
| Concurrent analyst | `evidence/G03_soundness/` (read-only for me; reconciled in §15) |

---

## 2. Relation, statement, layout

### 2.1 Relation (unchanged)
`F := Bizook.Capstone.Field128`, `CharP F 2`, `|F| = 2^128` (`field128_fintype_card`).
- `cs : ConstraintSystem p q = Zook.R1CS F (Fin p) (Fin q)`: three square matrices indexed by `Fin p ⊕ Fin q`.
- `Stmt := Fin p → F`, `Wit := Fin q → F`, `R x w := cs.Sat x w`, i.e. `∀ s, (A z)_s (B z)_s = (C z)_s` with
  `z = Sum.elim x w`.

Private coordinates are arbitrary field elements; nothing is Boolean. Affine constants are the application's
business: it pins a public coordinate to 1 (F03 `withOne`, `sat_withOne_iff`; F03 `pin_required` shows why).
The circuit `cs` is a fixed parameter of the model, and the verifier may compute any public function of it.

### 2.2 Layout (frozen to F03's `pow2Size`, LSB-first cube)
- `ℓ := Nat.clog 2 (p+q)`, the row variables (`pow2Params ℓ_m`). Admissibility requires `p+q ≥ 2`, hence `ℓ ≥ 1`
  (§3).
- Rows: `m = 2^ℓ`, with `rowIndex s = castLE (finSumFinEquiv s)` (public rows first). Rows `≥ p+q` are zero rows.
- Columns: F03 `pow2Size p q` (`ℓ_w = clog2(max p q)`, `n_x = n_w = 2^ℓ_w`, `n = 2^(ℓ_w+1)`, `colIndex`).
- Padded objects: `Â_M := pow2Matrices cs M` and `ẑ(x,w) := R1CS.𝕫 (pow2Statement x) (pow2Witness w)`. Padded
  witness entries are 0 **by definition of the protocol**. They are not prover cells; only `w ∈ F^q` is committed.
- Cube convention: `b ∈ {0,1}^ℓ ↔ cubeIndex b = Σ_i b_i 2^i` (F03 `cubeIndex = finFunctionFinEquiv`, LSB-first,
  matching ArkLib `MLE'`).
- Row vectors: `y_M(x,w) := Â_M *ᵥ ẑ(x,w) ∈ F^{2^ℓ}` for `M ∈ {A,B,C}`.

Reused facts:
- F03 `pow2_relation_iff`, `sat_iff_cubeResidual`, `sat_iff_residualMLE_eq_zero`, `residualMLE_degreeOf_le`.
- ArkLib `Spartan.Algebra.residualMLE_zero_iff_r1cs`.

---

## 3. Parameters and admissibility

### 3.1 Parameters (data, `Params`)
`(p, q)` come from `cs`. Profile parameters:
- `κ1, κ2 ∈ ℕ`: pad counts;
- `t1, t2 ∈ ℕ`: query counts, with replacement;
- `d1, d2 ∈ ℕ`: `log2` of the code lengths;
- `δ1, δ2 ∈ ℚ`: proximity radii.

Derived quantities:
- `N1 := q + 3ℓ + 1`, the message cells of `W1`, and `N2 := 4`;
- `K_i := κ_i + N_i`, the code dimension;
- `n_i := 2^{d_i}`, the code length;
- `dist_i := n_i − K_i + 1`, the minimum distance;
- `rounds := ℓ + 6`.

Fixed basis: `β : ℕ → F` with `β_0, …, β_127` an `𝔽_2`-basis of `F`, extended arbitrarily for indices `≥ 128`.
It is any fixed basis, chosen once in G05, for example via `Module.finBasis (ZMod 2) F` and `field128_finrank`.

### 3.2 Admissibility `Adm` (numeric shape conditions only; no security conclusion)
- **A-shape:** `p + q ≥ 2` (so `ℓ ≥ 1`; the mask needs at least one round).
- **A-code:** `1 ≤ d_i ≤ 127` and `K_i ≤ n_i` (in fact implied by A-radius).
- **A-radius (unique decoding, frozen):** `0 < δ_i` and `3·δ_i·n_i < dist_i`, for `i = 1, 2`.
  - This implies `2δ_i n_i < dist_i` (unique decoding) and `δ_i ≤ (dist_i−1)/(2n_i)` (ArkLib relUDR premise) when
    `dist_i ≥ 3`.
  - It is exactly z-lean Z6's premise `γ·(ℓ+1) < δ_C/n`, with `ℓ = 2` words.
- **A-query:** `1 ≤ t_i ≤ κ_i`. The lower bound gives a nontrivial spot check; the upper bound is the ZK read
  budget, see C1 in §11.
- **A-budget (V03, not an Adm field):** `Σ_j κ_j ≤ budget < 1` must be **proved**, not assumed (§12).

`Adm` is inhabited by useful profiles (§12). Fixed GF(2^128) bounds `n_i ≤ 2^127`; no claim is made for circuits
or radii outside `Adm`.

---

## 4. The codes (C00–C02 data)

### 4.1 Novel basis and encoder
- `basis β k i := ∏_{j<k, bit j of i} Ŵ_j` with `Ŵ_j = W_j / W_j(β_j)` (`LinearCodes.NovelBasis.basis`, `What`,
  `Wpoly`).
- Code `i` uses `k := d_i` basis bits. A-radius gives `K_i ≤ n_i = 2^{d_i}`, so the prefix
  `basis(0..K_i−1)` spans exactly `F[X]_{<K_i}` (`NovelBasisRank.prefix_span_degreeLT`).
- **Domain** `L_i : Fin n_i → F`, `L_i(s) := β_{d_i} + FFT.span β ((FFT.addressEquiv d_i).symm s)`.
  - Position `s` maps to `β_{d_i} + Σ_{j<d_i} bit_j(s)·β_j` (LSB ↔ `β_0`).
  - Injective: `FFT.affine_domain_injective`.
  - The affine offset is kept for compatibility with LCH14/Rust conventions. **No security argument below uses
    `0 ∉ L_i`** (pad-first layout, §4.2; check K2/Z1 shows `0 ∈ L` is harmless).
- **Encoder** `Enc_i : F^{K_i} → F^{n_i}`, `Enc_i(c)[s] := Σ_{t<K_i} c_t · basis(β, d_i, t)(L_i(s))`, that is
  `NovelBasis.encode β d_i K_i n_i L_i c`.
  - Linear: `encode_add`, `encode_smul`.
  - Injective, with image the RS code `RS_i := {(f(L_i(s)))_s : deg f < K_i}`. Producer C01 uses
    `FFT.message_polynomial_injective`, `prefix_span_degreeLT` and `encode_eq_eval`.

### 4.2 Coefficient layout: pad-first aligned pad block (correction C2)
Coefficient vectors are `f = (pad ‖ msg) ∈ F^{K_i}`: pads at basis indices `0..κ_i−1`, message at indices
`κ_i..K_i−1`. There is no gap and no zero padding.

**Why this satisfies C2.** This is the `L = 0` instance of the aligned pad block in
`NovelPadPrivacy.highPadHom β k r L p q` (pad at basis indices `2^r·L + j`, with `L := 0`, `r := k := d_i`,
`p := κ_i ≤ 2^{d_i}`). There the shared factor is `basis(β, k, 2^r·0) = basis(β,k,0) = 1` (`basis_zero_bits`), so
the "factor ≠ 0 on the domain" premise holds for **every** point. The affine-domain lemma is not needed.

Equivalently, the pad map at points `S` is `NovelBasis.encode β k κ_i |S| L_i|_S`. Its surjectivity at `≤ κ_i`
distinct points is exactly `NovelBasisRank.prefix_evaluation_surjective`. Raw (repeated) query tuples are covered
by `NovelPadQueries.raw_queries_source_independent` with `L := 0`.

The B0 "message first, κ high pads" layout is **rejected** for the novel basis. Its pads at unaligned indices
have no proved rank lemma, and check N7 exhibits a concrete leak at `0 ∈ L`.

Message blocks:
- `msg1 := (w_0..w_{q−1}, m_{1,1}, m_{1,2}, m_{1,3}, …, m_{ℓ,1}, m_{ℓ,2}, m_{ℓ,3}, tail) ∈ F^{N1}`;
- `f1 := (p1 ‖ msg1) ∈ F^{K1}`;
- `aux := (ρ1, ρ2, π, σ) ∈ F^4` and `f2 := (p2 ‖ aux) ∈ F^{K2}`.

Coefficient index maps (frozen):
- pad `j ↦ j`;
- `w_i ↦ κ1+i`;
- `m_{j,e} ↦ κ1+q+3(j−1)+(e−1)`;
- `tail ↦ κ1+q+3ℓ`;
- `ρ1, ρ2, π, σ ↦ κ2, κ2+1, κ2+2, κ2+3`.

### 4.3 Distance, closeness, unique decoder (C02, C07)
- `MinDistAtLeast RS_i dist_i`. Producer C02 uses `InterleavedDistance.novelBasis_minimum_distance` with
  `columns := 1`, or z-lean `reedSolomonSubmodule_minDist` after the C01 identification.
- **Closeness (frozen, = z-lean's MCA event shape):** for a word `y : Fin n_i → F`,
  `Close_i(c, y) :⇔ ∃ T : Finset (Fin n_i), (T.card : ℚ) ≥ n_i(1−δ_i) ∧ ∀ s ∈ T, c[s] = y[s]`.
  `y` is δ_i-close to the code iff `∃ v, Close_i(Enc_i v, y)`, which is `InRestrictedCode RS_i T y` for such a
  `T`.
- **Decoder** `dec_i : (Fin n_i → F) → Option (F^{K_i})`. It returns `some v` iff `Close_i(Enc_i v, y)`, and
  `none` otherwise.
  - Well defined by A-radius: two close codewords are within `2δ_i n_i < dist_i` of each other, hence equal
    (`InterleavedDistance.novelBasis_unique_decoding`).
  - It may be **noncomputable** (`Classical.choose`), per the coordinator decision. It is total and never consults
    `R` or a challenge.

---

## 5. Polynomials and algebraic objects (R03, R05, R07 data)

All arithmetic is in `F`, characteristic 2, so `+ = −`. Row coordinates are `X = (X_0, …, X_{ℓ−1})`. Sumcheck
round `j` (1-based) binds `X_{j−1}`, matching ArkLib `Sumcheck.Spec` (`p ⸨challenges, x⸩`: challenges fill the
leading coordinates). Notation `α = (α_1..α_ℓ)` means the point with `X_{j−1} = α_j`.

### 5.1 Row polynomials and residual
- `eq(b, X) := ∏_{i<ℓ} (b_i X_i + (1+b_i)(1+X_i))`, which is ArkLib `eqTilde` / `eqWeight`.
- `M̃z(X) := Σ_{b∈{0,1}^ℓ} eq(b,X)·y_M[cubeIndex b]`, which is ArkLib `Algebra.rowProduct (Â_M) ẑ` (multilinear).
- `P_τ(X) := eq(τ,X)·(Ãz(X)·B̃z(X) + C̃z(X))`, which is ArkLib `Algebra.firstVirtual`:
  - `deg_{X_i} ≤ 3` (`firstVirtual_degree_le_three`);
  - `Σ_{b} P_τ(b) = res̃(τ)` (`firstVirtual_cubeSum_eq_residualMLE`).
- `res̃ := MLE(y_A∘y_B + y_C)`, which is ArkLib `Algebra.residualMLE`:
  - multilinear;
  - `res̃ = 0 ⇔ cs.Sat x w` (F03 `sat_iff_residualMLE_eq_zero` with `pow2Unpad (pow2Witness w) = w`).
- **Row-combination vectors** (public, computed by the verifier). For `M ∈ {A,B,C}`:
  - `r_M^pub(α)_j := Σ_{s∈Fin p⊕Fin q} eq(bits(rowIndex s), α)·cs.M[s, inl j]`;
  - `r_M^w(α)_i := Σ_s eq(bits(rowIndex s), α)·cs.M[s, inr i]`.

  Then `M̃z(α) = ⟨r_M^pub(α), x⟩ + ⟨r_M^w(α), w⟩`. This is an R07 identity; check I6 confirms it equals the padded
  `pow2Size` computation.
- `a := Ãz(α)`, `b := B̃z(α)`, `c := C̃z(α)`; `a_pub := ⟨r_A^pub,x⟩` and `a_w := ⟨r_A^w,w⟩` (likewise for
  `b`, `c`); `E := eq(τ, α)`.

### 5.2 Suffix-selector mask (degree D = 3; `3ℓ+1` coins)
- `s_j(Y) := m_{j,1}Y + m_{j,2}Y² + m_{j,3}Y³` (so `s_j(0) = 0`).
- `M(X) := tail + Σ_{j=1}^{ℓ} s_j(X_{j−1})·∏_{i=j}^{ℓ−1} X_i`.
- This is `Bizook.Mask.Data F ℓ` with `linear j = m_{j+1,1}`, and so on. The local `normalizedMask` puts `tail` as
  the constant term of the last round, which is the same polynomial (check I1).

Facts. A1 below is the obligation to prove the link; the recurrence side is already proved locally.
- `Σ_{b∈{0,1}^ℓ} M(b) = s_1(1) = m_{1,1}+m_{1,2}+m_{1,3}` (needs `ℓ ≥ 1`, char 2).
- With `R^M_0 = 0` and `R^M_j = R^M_{j−1}·α_j + s_j(α_j)`, the round-`j` partial-sum polynomial of `M` is
  `h^M_j(Y) = s_j(Y) + Y·R^M_{j−1} + [j<ℓ]·s_{j+1}(1) + [j=ℓ]·tail`. These are
  `MaskAlgebra.maskRound` / `MaskTargets.roundPolynomial`.
- Its compressed form `(c_0,c_2,c_3) = ([j<ℓ]s_{j+1}(1) + [j=ℓ]tail, m_{j,2}, m_{j,3})` is challenge-free:
  `MaskTargets.observe`.
- `M(α) = tail + Σ_j s_j(α_j)·∏_{i>j} α_i` (`MaskTargets.suffixEvaluation`; `Mask.Proofs2.terminal_suffix`).

### 5.3 Masked sumcheck polynomial and compressed rounds
- `Q(X) := ε·P_τ(X) + M(X)` has `deg_{X_i} Q ≤ 3`.
- Round `j`: `h_j(Y) := Σ_{b∈{0,1}^{ℓ−j}} Q(α_1..α_{j−1}, Y, b) = c_{j,0} + c_{j,1}Y + c_{j,2}Y² + c_{j,3}Y³`.
  - The prover sends `(c_{j,0}, c_{j,2}, c_{j,3})` (`MaskAlgebra.compress`).
- Verifier reconstruction (`MaskAlgebra.decompress`), for **arbitrary** received cells:
  - `run_0 := µ̃` (the public zero-check claim 0 contributes `ε·0`);
  - `c_{j,1} := run_{j−1} + c_{j,2} + c_{j,3}`;
  - `ĥ_j(Y) := c_{j,0} + c_{j,1}Y + c_{j,2}Y² + c_{j,3}Y³`;
  - `run_j := ĥ_j(α_j)`;
  - `R := run_ℓ`.
- Then `ĥ_j(0) + ĥ_j(1) = run_{j−1}` for every message (`decompress_consistent`; char 2 kills `c_0`; check I7).

### 5.4 Product gadget and hidden linear claims
Honest objects:
- `π := ρ1ρ2`, `σ := ρ1·b + ρ2·a`, `T := ρ1 + λa`, `U := ρ2 + λb`;
- the identity `TU = π + λσ + λ²ab` (I3).

Linear claims on the committed messages `(msg1, aux)`, all sides in char 2:
- **L1** `ρ1 + λ·a_w = T + λ·a_pub`;
- **L2** `ρ2 + λ·b_w = U + λ·b_pub`;
- **L3** `εE·π + εEλ·σ + λ²εE·c_w + λ²·M(α) = λ²R + εE·T·U + λ²εE·c_pub`, where
  `M(α) = tail + Σ_j Σ_{e=1}^3 m_{j,e} α_j^e ∏_{i>j}α_i` is linear in the mask coins.

The batched claim is `L1 + η·L2 + η²·L3`: `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ`, with these public vectors (the pad coordinates
of `σ1` and `σ2` are 0).
- **σ1** on `f1`:
  - `w_i ↦ λ r_A^w(α)_i + ηλ r_B^w(α)_i + η²λ²εE r_C^w(α)_i`;
  - `m_{j,e} ↦ η²λ²·α_j^e·∏_{i>j} α_i`;
  - `tail ↦ η²λ²`;
  - pads `↦ 0`.
- **σ2** on `f2`:
  - `ρ1 ↦ 1`, `ρ2 ↦ η`, `π ↦ η²εE`, `σ ↦ η²εEλ`;
  - pads `↦ 0`.
- **µ** `:= T + λa_pub + η(U + λb_pub) + η²(λ²R + εE·T·U + λ²εE·c_pub)`.

Identities, for **arbitrary** decoded `f1, f2` and arbitrary `T, U, R` (checks I4, I5):
- `⟨f1,σ1⟩ + ⟨f2,σ2⟩ + µ = e1 + η e2 + η² e3`, where `e1, e2, e3` are the residuals (left side + right side) of
  L1, L2, L3 evaluated on the decoded entries `(w', m', tail', ρ1', ρ2', π', σ')`.
- At `T* := ρ1' + λa'` and `U* := ρ2' + λb'`:
  `e3(T*, U*) = Φ(λ) := λ²·Δ + εEλ·(σ' + σ*) + εE·(π' + π*)`, with
  - `Δ := εE(a'b'+c') + M'(α) + R`;
  - `σ* := ρ1'b' + ρ2'a'`;
  - `π* := ρ1'ρ2'`.

### 5.5 Terminal (blinded aggregate)
- Prover coins `g1 ∈ F^{K1}`, `g2 ∈ F^{K2}`.
- `G_i := Enc_i(g_i)` and `µ' := ⟨g1,σ1⟩ + ⟨g2,σ2⟩`, sent before `γ`.
- `u_i := g_i + γ f_i ∈ F^{K_i}`, sent before the queries.

---

## 6. Coins, challenges, round schedule, proof-string layout (P00, I02 data)

### 6.1 Prover coins
`Coins := F^{3ℓ+1} (masks: m_{j,e}, tail) × F^{κ1} (p1) × F × F (ρ1, ρ2) × F^{κ2} (p2) × F^{K1} (g1) × F^{K2} (g2)`.
- Every coin is uniform and independent; the type is finite and nonempty.
- Derived cells (`c_{j,1}`, `π`, `σ`, `µ'`, `T`, `U`, `G_i`, `u_i`) are not coins.

### 6.2 Verifier randomness `Rand r` (uniform; finite, nonempty; zero included)
| `r` | `Rand r` | name | zero handling |
|---|---|---|---|
| 1 | `Fin ℓ → F` | τ | zeros allowed; Schwartz–Zippel over `F^ℓ` counts them |
| 2 | `F` | ε | `ε = 0` is the single root counted by `1/|F|` |
| 2+j, j=1..ℓ | `F` | α_j | counted in the `3/|F|` root bound |
| ℓ+3 | `F` | λ | `λ = 0` is one of ≤2 roots of `Φ` (`2/|F|`) |
| ℓ+4 | `F` | η | `η = 0` is one of ≤2 roots (`2/|F|`) |
| ℓ+5 | `F` | γ | `γ = 0` is one MCA seed and/or the linear root (both counted) |
| ℓ+6 | `(Fin t1 → Fin n1) × (Fin t2 → Fin n2)` | `(S1, S2)` | with replacement; repeats allowed |
| otherwise (`0`, `> ℓ+6`) | `PUnit` | – | – |

**Decision: full-field challenges everywhere.** PLAN's `F^×` for ε, λ, η is **not** adopted. The zero values are
exactly roots inside the stated root counts. The concurrent analyst's H-checks and the G02 review's side remarks
both identify 0 as one such root, so `F` costs only `|F|` versus `|F|−1` in the denominators. G05 then needs a single
challenge type. ZK holds for every value, including 0 (checks Z1 cover `λ=0`, `γ=0`, `ε=0`, `η=0`, `E=0` and all
zeros).

### 6.3 Proof strings `len r` (all cells are `F`; contract string index `j : Fin rounds` holds `Π_{j+1}`)
| `r` | `len r` | cell layout |
|---|---|---|
| 1 | `n1` | `W1[s]`, `s ∈ Fin n1` |
| 2 | `1` | `µ̃` |
| 2+j | `3` | `c_{j,0}, c_{j,2}, c_{j,3}` |
| ℓ+3 | `n2` | `W2[s]` |
| ℓ+4 | `2` | `T, U` |
| ℓ+5 | `n1+n2+1` | `G1[0..n1)`, `G2` at `n1+s`, `µ'` at `n1+n2` |
| ℓ+6 | `K1+K2` | `u1` at `0..K1)`, `u2` at `K1+t` |
| otherwise | `0` | – |

---

## 7. Honest prover (causal; message `r` uses only `ρ_1..ρ_{r−1}`)

- `P_1 = Enc1(f1)` with `f1 = (p1 ‖ w ‖ masks ‖ tail)`.
- `P_2 = µ̃ := m_{1,1}+m_{1,2}+m_{1,3}`.
- `P_{2+j} = (c_{j,0}, c_{j,2}, c_{j,3})` of `h_j` (§5.3). It uses `τ, ε, α_1..α_{j−1}`.
- `P_{ℓ+3} = Enc2(p2 ‖ ρ1, ρ2, ρ1ρ2, ρ1·b + ρ2·a)`. It uses `α`, and `a, b` are computed from `w`.
- `P_{ℓ+4} = (ρ1+λa, ρ2+λb)`.
- `P_{ℓ+5} = Enc1(g1) ‖ Enc2(g2) ‖ ⟨g1,σ1⟩+⟨g2,σ2⟩`. `σ_i` uses `τ, ε, α, λ, η` only, not `T, U` or `R`.
- `P_{ℓ+6} = (g1 + γf1) ‖ (g2 + γf2)`.
- Messages for `r > ℓ+6` are empty.

Behaviour off the honest domain is total: the prover never checks `Sat`, and every formula is defined for every
input. Check C1 runs this prover through the contract-shaped read program.

---

## 8. Verifier: exact non-adaptive read program and decision (P01, I03, V01; correction C9)

### 8.1 Read program (fixed order; one `Query.read` per listed cell; repeats re-read the same cell)
1. `Π_2[0]` (µ̃).
2. For `j = 1..ℓ`: `Π_{2+j}[0], Π_{2+j}[1], Π_{2+j}[2]`.
3. `Π_{ℓ+4}[0], Π_{ℓ+4}[1]` (T, U).
4. `Π_{ℓ+5}[n1+n2]` (µ').
5. `Π_{ℓ+6}[t]` for all `t < K1+K2` (u1, u2 in full).
6. For each `s` in the tuple `S1`: `Π_1[s]`, then `Π_{ℓ+5}[s]`.
7. For each `s` in `S2`: `Π_{ℓ+3}[s]`, then `Π_{ℓ+5}[n1+s]`.
8. `done(decision)`.

The read set is a function of `ρ` only (non-adaptive). Nothing else is ever read:
- no `W_i` or `G_i` cell outside `S_i`;
- no out-of-domain point, and no `c_{j,1}`;
- nothing from `Π_1`, `Π_{ℓ+3}` except at `S_i`.

**Any added read requires re-running the §11 leakage ledger** (C9).

### 8.2 Public computation and decision
From the answers and `(x, cs, ρ)`:
1. `R := run_ℓ` (§5.3).
2. `E := eq(τ, α)`.
3. `r_M^{pub/w}(α)`, then `σ1, σ2, µ` (§5.4).

Accept iff
- (i) `⟨u1,σ1⟩ + ⟨u2,σ2⟩ = µ' + γµ`, and
- (ii) `∀ s ∈ S1: Enc1(u1)[s] = G1[s] + γ·W1[s]`, and `∀ s ∈ S2: Enc2(u2)[s] = G2[s] + γ·W2[s]`.

The decision is a total function of arbitrary received cells. Witness arrays are never read except at the listed
cells.

### 8.3 Query complexity `q_r` (distinct cells per string; check Q1)
- `q_1 = |set S1| ≤ t1`;
- `q_2 = 1`;
- `q_{2+j} = 3`;
- `q_{ℓ+3} = |set S2| ≤ t2`;
- `q_{ℓ+4} = 2`;
- `q_{ℓ+5} = 1 + |set S1| + |set S2| ≤ 1+t1+t2`;
- `q_{ℓ+6} = K1 + K2`;
- else `0`.

Frozen bound function: `bounds.queries r x := (t1, 1, 3,…,3, t2, 2, 1+t1+t2, K1+K2)` at `r = 1..ℓ+6`, and 0
otherwise. The total is `6t + q + 6ℓ + 9` when `κ_i = t_i = t`.

The verifier is linear in the witness size: it reads `u1` in full (`K1 = κ1+q+3ℓ+1` cells). That is fine for the
contract's `QueryComplexity`, but **not succinct**. Succinctness (PLAN's S1 variant) is out of scope (§16 O8).

---

## 9. Soundness specification (route R2, named extractor, unique decoding)

### 9.1 Named extractor (G04-D2, coordinator decision (2))
- `C_E := Unit`.
- `E_B x Π c := match dec1(Π_1) with | some v => wpart(v) | none => 0`, where `wpart(v)_i := v_{κ1+i}`.
- `E_B` reads only `Π_1` (`pfs ⟨0,_⟩`). It sees no challenges, round index, aux or output witness, never mentions
  `R`, and uses no coins.
- Expected `rfl`-level lemmas (I04): `E_B x Π c = D x (Π 0)` with `D := wpart ∘ dec1`.
- `Valid(x, Π_1) :⇔ cs.Sat x (D x Π_1)`.

### 9.2 Intermediate relation at every arrow (R00)
These are claims on a prefix `(Π_1..Π_r, ρ_1..ρ_r)`. `D1 := dec1(Π_1)` and `D2 := dec2(Π_{ℓ+3})` are parsed per
§4.2 as `D1 = (p1', w', m', tail')` and `D2 = (p2', ρ1', ρ2', π', σ')`. Primed polynomials (`P'`, `M'`, `Q'`, and
`a', b', c'`) use `(x, w')` and `m'`.

| after round | claim `C_r` (state-level relation) |
|---|---|
| 0 (input) | `Sat(x, w)` (original relation; the honest witness) |
| 1 (τ) | `D1 ≠ none ∧ res̃_{x,w'}(τ) = 0` |
| 2 (ε) | `D1 ≠ none ∧ Σ_{b∈{0,1}^ℓ} Q'(b) = µ̃` with `Q' = εP'_τ + M'` |
| 2+j (α_j) | `D1 ≠ none ∧ Σ_{b∈{0,1}^{ℓ−j}} Q'(α_1..α_j, b) = run_j`; at `j = ℓ` this reads `Q'(α) = R` |
| ℓ+3 (λ) | `D1, D2 ≠ none ∧ Φ'(λ) = 0` (⇔ some `(T,U)` satisfies L1–L3 on the decoded data, namely `(T*,U*)`) |
| ℓ+4 (η) | `D1, D2 ≠ none ∧ ⟨D1,σ1⟩ + ⟨D2,σ2⟩ = µ` (⇔ `e1 + ηe2 + η²e3 = 0` for the sent `T,U`) |
| ℓ+5 (γ) | `∃ v1 v2, Close_1(Enc1 v1, G1+γW1) ∧ Close_2(Enc2 v2, G2+γW2) ∧ ⟨v1,σ1⟩+⟨v2,σ2⟩ = µ'+γµ` (raw words; **no** `D_i ≠ none` conjunct) |
| ℓ+6 (S) | `decision = accept` |

Witnesses at each arrow:
- before round 1, `w`;
- rounds 1..ℓ+2, the decoded `(w', m', tail')` from the retained `W1`;
- rounds ℓ+3, ℓ+4, in addition the decoded `aux'` from the retained `W2`;
- round ℓ+5, the γ-combination codewords `(v1, v2)` (existential, unique by A-radius);
- terminal, none.

Every `C_r` is a function of the prefix only. This is the "intermediate relation at every arrow"; each probabilistic
arrow has its own error task (R02, R06, R08, C06), and no arrow is an `Encoding.exists_iff`.

### 9.3 Bad events and state (G04 F3 indexing: `bad j` is contract round `j+1`)
- `bad_0 := C_1`.
- `bad_j := ¬C_j ∧ C_{j+1}` for `1 ≤ j ≤ ℓ+5`.

Each is prefix-fixed, with coefficients from `Π_{≤j+1}` and `ρ_{≤j}`, then the fresh `ρ_{j+1}`. The state is G04's
`nativeState π R D bad`:
- `afterVerifier x i := [0<i] ∧ (Valid ∨ ∃ j<i, bad_j)`;
- `afterProver` is analogous on the `i`-prefix.

`empty` and `proverMoves` hold for every statement and every malicious string (dossier F1/F3).

**Terminal law (S05).** `accept ⇒ ∃ j, bad_j` (stronger than `Valid ∨ ∃ bad`). Proof by induction: if no `bad_j`
occurs, then `C_1 = bad_0 = false`, and `¬C_j ∧ ¬bad_j ⇒ ¬C_{j+1}`. So `C_{ℓ+6} = accept = false`. The content of
"acceptance forces extraction" therefore sits entirely in the per-round bounds; S05 is a short induction plus the
definition `C_{ℓ+6} := decision`.

### 9.4 Per-round bounds (hypothesis `hbound` of `knowledgeSound_of_firstMessage_badEvents`)
For every prefix with `¬Valid` and no earlier bad event (only `¬Valid` is used, and only at `j = 0`):

| j (round) | event | bound `κ_{j+1}` | derivation (paper) | component lemma (reuse) | producer |
|---|---|---|---|---|---|
| 0 (τ) | `C_1` | `ℓ/|F|` | `D1 = none ⇒ 0`. Else `¬Sat(x,w')` ⇒ residual table ≠ 0 ⇒ `res̃ ≠ 0`, total degree ≤ ℓ (multilinear) | F03 `sat_iff_residualMLE_eq_zero`; ArkLib `MLE_eq_zero_iff`, `totalDegree_le_card_of_degreeOf_le_one`; Mathlib `MvPolynomial.schwartz_zippel_totalDegree` (or ArkLib `RandomEvaluation.prob_answer_eq_zero_le` via I00); I01 fiber lift | R01, R02 |
| 1 (ε) | `¬C_1 ∧ C_2` | `1/|F|` | `res̃(τ) =: v ≠ 0`; `C_2 ⇔ εv + s'_1(1) = µ̃`: degree-1, nonzero; `µ̃`, `v`, `s'_1` fixed before ε | ArkLib `firstVirtual_cubeSum_eq_residualMLE`; A1 (`Σ M' = s'_1(1)`); I01 `condProb_triple_fresh_field_polynomial_le` | R03, R06 |
| 1+j (α_j), j=1..ℓ | `¬C_{1+j} ∧ C_{2+j}` | `3/|F|` | true round poly `h*_j(Y) = Σ_b Q'(α_{<j},Y,b)`: `h*(0)+h*(1) ≠ run_{j−1} = ĥ(0)+ĥ(1)` ⇒ `ĥ ≠ h*`, both degree ≤ 3, fixed before `α_j`; `C_{2+j} ⇔ ĥ(α_j) = h*(α_j)` | `MaskAlgebra.decompress_consistent` (R05, arbitrary messages); ArkLib `firstVirtual_degree_le_three` + mask degree (R03); I01 `rbr_round_condProb_le_of_fresh_polynomial` / `Polynomial.card_roots'` | R03, R05, R06 |
| ℓ+2 (λ) | `¬C_{ℓ+2} ∧ C_{ℓ+3}` | `2/|F|` | `D_i ≠ none` and `Q'(α) ≠ R` ⇒ `Δ ≠ 0` ⇒ `Φ'` is a nonzero polynomial of degree ≤ 2, fixed before λ (W2 sent before λ) | identity I5 (R07); I01 field-polynomial lemma | R07, R08 |
| ℓ+3 (η) | `¬C_{ℓ+3} ∧ C_{ℓ+4}` | `2/|F|` | `Φ'(λ) ≠ 0` ⇒ `(e1,e2,e3) ≠ 0` (if `e1 = e2 = 0` then `T,U = T*,U*` and `e3 = Φ'(λ)`); `T, U` sent before η; nonzero degree ≤ 2 | identity I4 (R07); I01 | R07, R08 |
| ℓ+4 (γ) | `¬C_{ℓ+4} ∧ C_{ℓ+5}` | `(1 + n1 + n2)/|F|` | ⊆ `MCA_1(γ) ∪ MCA_2(γ) ∪ Root(γ)`, see below | z-lean `LinearCodes.MCA_unique_decoding_bound` + `Generator.affineLine_IsMDS` (primary); ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR` (alternative) | C03, C05, C06 |
| ℓ+5 (S) | `¬C_{ℓ+5} ∧ accept` | `max_i (1−δ_i)^{t_i}` | some code `i` has `agree(Enc_i u_i, G_i+γW_i) ≤ (1−δ_i)n_i`; independent uniform positions | I01 `condProb_triple_queries_le`; ArkLib `spotcheck_round_game_bound` (pattern only) | C04, C05, C06 |

**γ round, exact inclusion (C05 obligation; check S1).** `MCA_i(γ)` is z-lean's bad event for
`us = (G_i, W_i)` under the affine line `G(γ) = (1, γ)`:
`∃ T, |T| ≥ n_i(1−δ_i) ∧ InRestrictedCode RS_i T (G_i+γW_i) ∧ (G_i ∉ RS_i|T ∨ W_i ∉ RS_i|T)`.
`Root(γ)` requires all of `D1, D2, dec_i(G_i)` to be `some`, and is the event
`γ(⟨D,σ⟩ + µ) + (⟨dec(G),σ⟩ + µ') = 0`.

Inclusion argument:
- If `C_{ℓ+5}` holds and neither MCA event does, then for the witnessing `T_i`, both `G_i|T_i` and `W_i|T_i` are
  codeword restrictions.
- Unique decoding then gives `v_i = dec_i(G_i) + γ·D_i`, so both `D_i ≠ none`.
- `¬C_{ℓ+4}` makes the γ-polynomial nonzero of degree 1, so `Root` holds and has at most one solution.
- Its coefficients (`D_i`, `dec_i(G_i)`, `σ`, `µ`, `µ'`) are all fixed before γ.

Bound: z-lean gives `Pr[MCA_i] ≤ (max(n_iδ_i,1)+1)/|F| ≤ n_i/|F|` (since `n_i ≥ 2` and `δ_i ≤ 1/3`), and ArkLib relUDR
gives `n_i/|F|`. **Frozen ledger term: `n_i/|F|`.** It is valid for either library instantiation, so C03's library
choice does not move the ledger.

**Query round (check S2).**
- If some `G_i+γW_i` is not δ_i-close to `RS_i`, then every codeword, `Enc_i(u_i)` included, agrees with it on fewer
  than `n_i(1−δ_i)` positions.
- Otherwise both are close to unique `v_i`, and `⟨v,σ⟩ ≠ µ'+γµ`. If check (i) passes, then `u ≠ v`. For an `i` with
  `u_i ≠ v_i`, the agreement is `≤ (n_i − dist_i) + δ_i n_i ≤ (1−δ_i)n_i`, using `2δ_i n_i ≤ dist_i`.
- `(u, G, W)` are fixed before `S`, and the `t_i` positions are independent and uniform. So
  `Pr ≤ (1−δ_i)^{t_i} ≤ max_i`.

### 9.5 Frozen knowledge-error ledger `bounds.knowledgeError r x` (independent of x)
- `κ_1 = ℓ/|F|` and `κ_2 = 1/|F|`;
- `κ_{2+j} = 3/|F|` for `j = 1..ℓ`;
- `κ_{ℓ+3} = 2/|F|` and `κ_{ℓ+4} = 2/|F|`;
- `κ_{ℓ+5} = (1+n1+n2)/|F|`;
- `κ_{ℓ+6} = max((1−δ1)^{t1}, (1−δ2)^{t2})`;
- `κ_r = 0` otherwise.

All values are rational and `≥ 0`.
`Σκ = (4ℓ + 6 + n1 + n2)/|F| + max_i(1−δ_i)^{t_i}`. The analyst's ledger agrees term by term (§15).

### 9.6 Target form (coordinator decision (4); G04-D3)
G06 publishes the named form
`KnowledgeSoundWith π R κ C E RBRState`: definitionally the body of `IOP.KnowledgeSound` after its existential
quantifiers. S06 proves it for:
- `C := Unit`;
- `E := E_B`;
- `RBRState := nativeState π R D bad hk hterm`;
- the ledger κ above.

S06 then derives `Targets.knowledgeFor`. The proof skeleton is G04 F3
(`G04Prep.knowledgeSound_of_firstMessage_badEvents`, which goes through I01 `knowledgeSound_of_fiber`), restated
for the named `E`.

### 9.7 Retained-oracle invariants (R00, S00)
- `W1 = Π_1` is sent once, before any challenge, and never replaced. Every claim `C_1..C_{ℓ+4}` refers to the same
  `dec1(Π_1)`. The masks used by the sumcheck claims (`m'`, `tail'`) and the witness used by `P'` come from the
  **same** decoded word, which links masks and witness.
- `W2 = Π_{ℓ+3}` is sent once, before λ. `C_{ℓ+3}` and `C_{ℓ+4}` refer to the same `dec2(Π_{ℓ+3})`, which links
  the gadget aux to the batched claim.
- `G1, G2, µ'` are sent together before γ. `C_{ℓ+5}` refers to the **raw** words `W_i, G_i` (no decoding
  assumption), which is why far words are caught by MCA rather than assumed away.
- The verifier reads `W_i`/`G_i` only at `S_i` and only at the end. No claim refers to a hidden polynomial except as
  a function of decoded retained oracles plus public transcript scalars.

---

## 10. Honest completeness trace (P02, P03, S01)

Fix `Sat(x,w)`, any coins and any `ρ` (zeros included).
1. `res̃ ≡ 0` (F03), so `Σ_b P_τ(b) = res̃(τ) = 0` for every τ, and `Σ_b Q(b) = Σ_b M(b) = s_1(1) = µ̃ = run_0`.
2. Inductively, `h_j(0)+h_j(1) = run_{j−1}`. So `decompress(run_{j−1}, compress h_j) = h_j`
   (`decompress_compress`), the verifier's `ĥ_j` is `h_j`, and `run_j = Σ_b Q(α_{≤j}, b)`. Finally
   `R = Q(α) = εE(ab + c) + M(α)` (`firstVirtual_eval`, `terminal_suffix`; I2).
3. L1 and L2 hold by definition of `T, U`. L3 follows from `TU = π + λσ + λ²ab` and step 2 (I3). Hence
   `⟨f1,σ1⟩+⟨f2,σ2⟩ = µ` (I4 with zero residuals).
4. Check (i): `⟨u,σ⟩ = ⟨g,σ⟩ + γ⟨f,σ⟩ = µ' + γµ`.
5. Check (ii): `Enc_i(u_i) = Enc_i(g_i) + γEnc_i(f_i) = G_i + γW_i` at **every** position, so repeated positions
   in `S_i` are harmless.

Hence `prob = 1` (check C1: 96/96 runs, including `ℓ = 1` and eight challenge patterns).
Producers: R01 (step 1), R03/R04/R05 (step 2), R07 (step 3), C09 (step 5), P02/P03 (assembly).

---

## 11. Honest-verifier ZK specification (M01–M08), corrections C1, C4, C9, C10 applied

### 11.1 Leakage ledger (whole view; fixed `ρ`)
`dS_i := set S_i` (distinct positions).

| visible block | cells | absorbing coins | map (diagonal block) | lemma |
|---|---|---|---|---|
| `T_sc = (µ̃; c_{j,0},c_{j,2},c_{j,3})_j` | `3ℓ+1` | masks (`3ℓ+1`) | `T_sc = observe(masks) + ε·compress(h^P)`; observe is a challenge-free bijection | `Mask.Proofs.observation_bijective`, `translated_bijective`, `compressed_round` (+ A1, A2) |
| `(T,U)` | 2 | `(ρ1,ρ2)` | translation `(ρ1,ρ2) + λ(a,b)` | M00 `prob_bijective` |
| `W1|dS1` | `|dS1| ≤ t1` | `p1` (`κ1 ≥ t1`) | `PadMap1_{dS1}(p1) + Enc1(0 ‖ msg1)|dS1`; surjective; shift uses `w`, masks | `prefix_evaluation_surjective`; `raw_queries_source_independent` (L=0) |
| `W2|dS2` | `|dS2| ≤ t2` | `p2` (`κ2 ≥ t2`) | `PadMap2_{dS2}(p2) + Enc2(0 ‖ aux)|dS2`; shift uses `ρ1, ρ2, a, b` | same |
| `u1` | `K1` | `g1` | `g1 + γf1` | translation |
| `u2` | `K2` | `g2` | `g2 + γf2` | translation |
| `µ'` | 1 | – | determined: `⟨u,σ⟩ + γµ`, using the honest identity `⟨f,σ⟩ = µ` (needs `Sat`) | C09/R07 |
| `G_i[s]`, `s ∈ dS_i` | `|dS1|+|dS2|` | – | determined: `Enc_i(u_i)[s] + γW_i[s]` | linearity (C09) |
| challenges; derived `c_{j,1}, R, σ_i, µ` | – | – | public functions | – |

Slack is `(κ1 − |dS1|) + (κ2 − |dS2|) ≥ 0`. Every other independent visible scalar consumes exactly one coin.

**C1 read-union budget (frozen hypothesis of the M08 claim):** for each `i`, the distinct positions read in `W_i`
**or** `G_i` number at most `κ_i`. In this read program both sets are `dS_i`, so the condition is
`|dS_i| ≤ t_i ≤ κ_i`.

**Never reveal (frozen list; checks N4–N6, N7):**
- `M(α)`, any `s_j(α_j)`, `a, b, c`, `π`, `σ`, `ρ1`, `ρ2`, any aux entry in the clear;
- any `W_i` or `G_i` cell outside `S_i`;
- any out-of-domain or evaluation claim of the `W_i` or `G_i` polynomials;
- `c_{j,1}` (it carries challenges; it is derived, not sent).

### 11.2 Simulator (M03)
- Coins: `C_S := Seq Rand (ℓ+6) × F^{3ℓ+1} × F^2 × F^{K1} × F^{K2} × (Fin n1 → F) × (Fin n2 → F)`, uniform. Finite
  and nonempty; the random functions make repeated positions consistent.
- Output: `S(x; ρ, T_sc, (T,U), u1, u2, f1, f2)` builds the **virtual proof** `Ψ(x,ρ,Y)`:
  - `Π_1 := f1`, `Π_2 := T_sc[0]`, `Π_{2+j} :=` block `j` of `T_sc`;
  - `Π_{ℓ+3} := f2`, `Π_{ℓ+4} := (T,U)`;
  - `Π_{ℓ+5} := (Enc1(u1) + γf1) ‖ (Enc2(u2) + γf2) ‖ (⟨u1,σ1⟩+⟨u2,σ2⟩+γµ)`, where `σ_i, µ` are computed from
    `(x, ρ, T_sc, T, U)` with `R := reconstruct(T_sc)`;
  - `Π_{ℓ+6} := u1 ‖ u2`.

  It then outputs `(x, ρ, ((V x ρ).run Ψ).2)`, the **same** Query program run on the virtual proof (review §7).
- The simulator uses only public data: no `w`, no relation oracle. It is total on unsatisfiable statements too.

### 11.3 Proof route (perfect, joint; M04/M05/M07/M08)
Fix `x`, a satisfying `w`, and `ρ`. The real proof equals `Ψ(x, ρ, Y_real)` on every **read** cell, where
`Y_real := (T_sc, (T,U), u1, u2, W1, W2)`:
- `G_i = Enc_i(u_i) + γW_i` holds everywhere;
- `µ' = ⟨u,σ⟩ + γµ` holds by the completeness identity (§10 step 3).

The answers depend on `W_i` only through `W_i|dS_i`.

The coin-to-`(T_sc, (T,U), W1|dS1, W2|dS2, u1, u2)` map is **block-triangular** in the coin order
(masks, `(ρ1,ρ2)`, `p1`, `p2`, `g1`, `g2`). Each diagonal block is a surjective additive map of its own coins, and
each shift depends only on earlier coins and on `(w, ρ)` (§11.1). Hence the tuple is uniform on
`F^{3ℓ+1} × F^2 × F^{dS1} × F^{dS2} × F^{K1} × F^{K2}` for every `w`. This is the n-block lemma A6: iterate M00
`prob_joint_mask` / `prob_masked_surjective`.

The simulator's tuple has the same law: `f_i|dS_i` is uniform. Averaging over `ρ` (M00 `prob_product`) gives
equality for every test, so `ZeroKnowledge R (fun _ => 0)`.

C10: this argument does not cite Zook Lemma 7.3; `W1` answers come from the pads. Check Z1 computes the exact laws
for 8 challenge patterns, plus `κ > t` and `0 ∈ L`, with `real(w1) = real(w2) = simulator`.

Updated obligations (A-labels from PLAN §9, with C4/C5 applied):

| ID | statement | producer |
|---|---|---|
| A1 | `Σ_b M(b) = s_1(1)`, and the compressed hypercube partial sums of `M` equal `compress(maskRound …)` = `observe(masks)` (challenge-free). Paper-proved (review §2); Lean pending. | M01 (+R03) |
| A2 | compressed transcript of `Q` = `ε·compress(P-rounds) + observe(masks)` (linearity) | M01, M04 |
| A3 | `(T,U)` is a translation; `TU = π+λσ+λ²ab`; L3 is equivalent to the terminal sumcheck relation for honest aux | M04, R07 |
| A4 | pad-first pad map surjective at ≤ κ_i distinct points of `L_i` (`prefix_evaluation_surjective`), raw tuples (`raw_queries_source_independent`, L=0), and **two codewords jointly** with the read-union rule | C08 |
| A5 | blinder block: `u_i` translation; `µ'`, `G_i|dS_i` determined (direct triangular argument, not Lemma 7.3) | M05, C09 |
| A6 | n-block triangular uniformity from M00 (`prob_joint_mask`, `prob_masked_surjective`, `prob_product`); or M06 `prob_view_run_eq` with ε = 0 | M00 (generic; integrated pieces), M05/M06 |
| A7 | real proof = `Ψ` on read cells; the simulator runs the same Query program on `Ψ`; finite nonempty `C_S`; hence `ZeroKnowledge … 0` | M02, M03, M07, M08 |
| A8 | admissibility: `ℓ ≥ 1`, `κ_i ≥ t_i`, domain injective, `K_i ≤ n_i` | F03, F04, C00 |

Not claimed: malicious-verifier ZK, Fiat–Shamir/Merkle hiding, multi-session privacy, or ZK under any read program
other than §8.1.

---

## 12. Per-stage admissible-parameter inequalities and profiles (F04, V03, V04)

### 12.1 Inequalities each stage consumes
| stage | inequality | consumer |
|---|---|---|
| layout | `p+q ≥ 2` | mask (`k > 0` in `Mask.Proofs`), R01, M01 |
| code domain | `d_i ≤ 127`; normalizers `W_j(β_j) ≠ 0` for `j ≤ 127` (from `β` linearly independent; **open producer lemma**) | C00, C01, `affine_domain_injective`, `prefix_*` |
| encoder | `K_i ≤ 2^{d_i}` | C01 |
| unique decoding | `2δ_i n_i < dist_i` (implied) | C02, C07, I04 |
| MCA (z-lean Z6) | `0 ≤ δ_i`, `3δ_i n_i < dist_i`, `0 < n_i`, `affineLine_IsMDS` (`2 ≤ |F|`) | C03 |
| MCA (ArkLib alternative) | `0 < δ_i ≤ (dist_i−1)/(2n_i)` (implied when `dist_i ≥ 3`) | C03 |
| ledger term | `(max(n_iδ_i,1)+1) ≤ n_i` (`n_i ≥ 2`, `δ_i ≤ 1/3`) | V02 |
| spot check | `2δ_i n_i ≤ dist_i`, `t_i ≥ 1` | C05 |
| ZK pads | `t_i ≤ κ_i ≤ 2^{d_i}` | C08, M05 |
| τ round | `ℓ < |F|` (nonvacuity) | R02 |
| budgets | `Σ_r κ_r ≤ budget.knowledge < 1`, `privacyError = 0 ≤ budget.privacy < 1` | V03 |

### 12.2 Profiles (exact rationals: `g03_params.py` / `.out`)
**Profile M (main):**
- `κ_i = t_i = 256`, `δ_i = 6/25`;
- `d1 := clog2(4·K1)` (rate ≤ 1/4), `d2 := 11` (`K2 = 260`, `n2 = 2048`).

| (p, q) | ℓ | K1 | n1 | rounds | Σκ | proof cells | max reads |
|---|---|---|---|---|---|---|---|
| (2, 0) | 1 | 260 | 2^11 | 7 | ≈ 2^-101.36 | 8 719 | 1 551 |
| (1, 1) | 1 | 261 | 2^11 | 7 | ≈ 2^-101.36 | 8 720 | 1 552 |
| (1001, 1 046 576) | 20 | 1 046 893 | 2^22 | 26 | ≈ 2^-101.30 | 9 439 921 | 1 048 241 |
| (2^20, 2^20) | 21 | 1 048 896 | 2^23 | 27 | ≈ 2^-101.25 | 17 830 535 | 1 050 247 |

- The query term `(19/25)^256 ≈ 2^-101.36` dominates.
- The proposed knowledge budget is `2^-100`; the privacy budget is 0.
- `Adm` holds in all four rows, including the z-lean and ArkLib radius premises.

**Profile T (tiny, regression only; NOT a security profile):**
- `p=2, q=3`, `κ_i = t_i = 8`, `δ_i = 1/5`, `n1 = 128`, `n2 = 64`;
- `Σκ ≈ 2^-2.58 ≤ 1/2`.

Use it for executable `decide`/`norm_num` regression of the definitions.

Rejected illustration: `δ = 1/3` at rate 1/4 violates A-radius.

**Not claimed:** negligible error for arbitrary circuits over GF(2^128). The predicate caps `n_i ≤ 2^127`, and the
ledger grows with `ℓ` and `n_i`. V04 must re-prove the profile rows with `norm_num`. A tighter radius
(`δ_i ≤ relUDR`) would cut `t_i` by about 40% but forces C03 onto ArkLib (§16 O2).

---

## 13. Corrections C1–C10: where each is applied

| corr. | requirement | applied in |
|---|---|---|
| C1 | pad budget counts `G_i` reads; never reveal `G_i` outside `S_i`, OOD claims, aux in clear | §8.1 (G read only at `S_i`), §11.1 read-union hypothesis and never-reveal list; checks N2/N3 |
| C2 | aligned pad block for the novel basis, or zero-pad, or a new rank lemma | §4.2 pad-first block = aligned block at `L = 0`, factor ≡ 1; check K1/K2/Z1 (incl. `0 ∈ L`); N7 shows the rejected layout leaks |
| C3 | cite legacy mask results by theorem name | §5.2, §11 (`Bizook.Mask.Proofs.*`, `Bizook.Mask.Proofs2.terminal_suffix`, `MaskAlgebra.*`) |
| C4 | M00/M06 integrated; restate A6 via M00/M06 | §11.3 A6 |
| C5 | U3 paper-proved, Lean pending | A1 in §11.3 |
| C6 | Thm 11.3's `2·` is not an independent obstruction | B0 imports no Zook 11.x statement; recorded §16 O9 |
| C7 | informal Zook Theorems 1, 2, 4 omit `char ≠ 2` | not cited anywhere here; §16 O9 |
| C8 | A0 ordering/ζ (A0 only) | A0 not adopted (§16 O8) |
| C9 | freeze exact non-adaptive read set as an M08 hypothesis | §8.1 + §11.1 |
| C10 | Lemma 7.3 is a pattern, not an import | §11.3 |

---

## 14. Mapping of spec items to downstream tasks (and G05 data interfaces)

### 14.1 G05 data interfaces to publish (data only; suggested names)
- **Shape and layout:**
  - `B0.Params` (κ_i, t_i, d_i, δ_i);
  - `B0.Adm` (§3.2);
  - `B0.ell := clog2 (p+q)`;
  - layout reexports from F03 (`pow2Size`, `pow2Matrices`, `pow2Statement`, `pow2Witness`, `cubeIndex`, `rowIndex`).
- **Codes:**
  - `B0.beta` (fixed basis);
  - `B0.dom i`, `B0.enc i` (= `NovelBasis.encode β d_i K_i n_i (dom i)`);
  - `B0.padIdx`, `B0.msgIdx`, `B0.Close i`, `B0.dec i`.
- **Messages:**
  - `B0.msg1 w masks`, `B0.f1`, `B0.aux`, `B0.f2`;
  - `B0.Masks := Bizook.Mask.Data F ℓ`, or `Fin (3ℓ+1) → F` with an explicit `Equiv`.
- **Algebra:**
  - `B0.rowComb M α` (pub, w);
  - `B0.P`, `B0.Mask` (eval), `B0.Q`, `B0.roundPoly`;
  - `compress`/`decompress` (reuse `MaskAlgebra`), `B0.reconstruct` (R);
  - `B0.sigma1`, `B0.sigma2`, `B0.mu`;
  - `B0.Phi`, `B0.residuals (e1,e2,e3)`.
- **Protocol:**
  - `B0.Coins`, `B0.Rand r`, `B0.len r`, `B0.rounds := ℓ+6`;
  - `B0.prover`, `B0.readList ρ`, `B0.decisionPred`, `B0.verifier : Query`.
- **Security data:**
  - `B0.D := wpart ∘ dec 1`, `B0.E := fun x Π _ => D x (Π 0)`;
  - `B0.claim r`, `B0.bad j`;
  - `B0.kappa r`, `B0.queries r`, `B0.budgets`.
- **ZK data:** `B0.SimCoins`, `B0.virtualProof Ψ`, `B0.sim`.
- **Typed targets (G06):** `KnowledgeSoundWith`, plus every per-round bound and identity listed in §9.4/§5.4/§11.3.

### 14.2 Item → task map
| spec item | tasks |
|---|---|
| §2 relation, layout, residual ⇔ Sat | F02, F03 (integrated), R01, R09 |
| §3 Params/Adm, profiles | G05, F04, V03, V04 |
| §4.1 basis, domain, encoder; normalizer lemma for `β` | C00, F04 |
| §4.1 image = RS, injectivity | C01 |
| §4.3 distance, Close, unique decoder | C02, C07 |
| §4.2 pad-first rank/privacy (A4) | C08 |
| §5.1 P, res̃, row-combination identity | R01, R03, R07 |
| §5.2 mask facts (A1) | M01, R03 |
| §5.3 round polynomials, degree, compression | R03, R04, R05 |
| §5.4 gadget, L1–L3, σ, µ, I4/I5 identities | R07 (both directions), R08 |
| §5.5 terminal identities | C09, R07 |
| §6 coins, Rand, len, schedule | P00, I02, G05 |
| §7 honest prover | P00, P02, P03 |
| §8 read program, decision, query bound | P01, I03, V00, V01 |
| §9.1 extractor | I04 (+C07) |
| §9.2 claims `C_r` | R00, I06 |
| §9.3 bad events, nativeState, terminal law | I05, I06, S05 |
| §9.4 τ bound | R02, I07 |
| §9.4 ε, α bounds | R06, I07 |
| §9.4 λ, η bounds | R08, I07 |
| §9.4 γ inclusion, MCA instantiation | C03, C05, C06 |
| §9.4 query bound | C04, C05, C06 |
| §9.5 ledger, nonnegativity | P05, V02, V03 |
| §9.6 named target, composition | G06, S02, S03, S04, S06 |
| §9.7 retained-oracle invariants | R00, S00 |
| §10 completeness | P02, P03, P04, S01 |
| §11.1 leakage ledger, C1 rule | M02 |
| §11.2 simulator | M03 |
| §11.3 sumcheck/gadget blocks (A1–A3) | M01, M04 |
| §11.3 oracle/terminal blocks (A4, A5) | C08, M05, C09 |
| §11.3 composition, projection, closure (A6, A7) | M06 (integrated), M07, M08 |
| model assembly | P05, H00 |

---

## 15. Reconciliation

**With the G04 dossier and the coordinator's decisions.**
- (1) Unique decoding is frozen for `W1` and `W2` (§4.3, A-radius); there is no list regime.
- (2) `E_B = wpart ∘ dec1 ∘ (·0)` with `C = Unit` (§9.1), and `dec1` may be noncomputable.
- (3) Route R2: `nativeState` with `bad_0 = C_1`, so round 1 pays for extraction against `¬Valid` (§9.3), and the
  per-round lemmas are fixed-prefix only (§9.4).
- (4) The named-extractor target is in §9.6.
- Difference from the dossier's provisional table: challenges ε, λ, η are in `F`, not `F^×` (§6.2); the
  denominators are `|F|`.
- The dossier's S05 case analysis is replaced by the claim-chain induction (§9.3). Its content moved into the
  γ-round and query-round inclusions, which are the same facts (dossier §9 (a)–(b2-ii) = §9.4 rows ℓ+4, ℓ+5).
- Dossier V10 (two-code γ round) is resolved by **per-code MCA events plus one aggregate root** (§9.4). C05 must
  prove this inclusion. It is not ToyProblem's single-code lemma.

**With the concurrent soundness analyst** (`evidence/G03_soundness/`: `params.py/.out`, `soundness_checks.out`,
`Audit.out`, read 2026-11-19).
- Term-by-term agreement for τ, ε, α_j, λ, η, γ (`ε_mca1 + ε_mca2 + Λ1Λ2/|F|`, with `Λ = 1` in the unique regime)
  and the query round.
- The read-count formula `n_w + 6t + 6k + 9` agrees.
- Their checks independently confirm:
  - the zero-challenge root cases (H);
  - λ-elimination over all aux (D);
  - the two-code γ inclusion (F);
  - per-prefix flips ≤ ledger in an end-to-end harness (I).
- Differences, both resolved:
  - (a) Their default MCA route is ArkLib relUDR (`δ_i = (d−1)/(2n)`); mine freezes the stricter `3δn < d`. Under
    mine both libraries apply, and the ledger term `n_i/|F|` covers both. Profile M needs `t = 256` where their
    route-U profiles use about 148. That is an efficiency difference, not a soundness one; §16 O2 leaves it to the
    coordinator.
  - (b) Their PLAN-default `F^×` denominators versus my `F`; their params script supports both.

**With PLAN/B0 (deliberate deltas).**
- Novel-basis pad-first layout replaces "message-first, κ high pads" (C2).
- Full-field challenges replace `F^×`.
- Stage relations, extractor, state and bad events are specified (PLAN left them to U5/U6).
- The MCA ledger term is frozen to `n_i/|F|`.

Everything else is B0 verbatim: message order, coins, mask, gadget, σ1, σ2, µ, µ', terminal, and simulator.

---

## 16. Open questions and unresolved obligations (none hidden in a definition)

**Coordinator decisions (ratify or override; each has a frozen default above):**
- **Q1.** Full-field challenges (`F`) versus PLAN's `F^×` for ε, λ, η. Default `F` (§6.2).
- **Q2.** MCA radius family `3δn < d` (z-lean and ArkLib both applicable) versus ArkLib-only relUDR (fewer queries).
  Default `3δn < d`, with ledger term `n_i/|F|` (§9.4, O2).
- **Q3.** Pad-first layout (C2 via `L = 0`) versus message-first with zero padding to `2^r ≥ κ`. Default pad-first
  (§4.2).

**Mathematical obligations (producer tasks; open, not assumed):**
- **O1** (C00/F04). `β` with `W_j(β_j) ≠ 0` for `j ≤ 127`: the normalizer nonvanishing for an `𝔽_2`-independent
  family. No Lean lemma was located; it is needed by every novel-basis lemma cited here.
- **O2** (C03). Instantiate z-lean `MCA_unique_decoding_bound` (or ArkLib relUDR) for `RS_i` via the C01 code
  identification, and bridge to `prob`/I01. If the coordinator chooses relUDR-only parameters, Adm and Profile M
  change; the messages do not.
- **O3** (C05). Two-code γ inclusion (§9.4) and query-round inclusion for arbitrary words. Checked numerically (S1,
  S2), no Lean yet.
- **O4** (R03/M01). A1/A2 partial-sum link for the multivariate suffix mask. Paper-proved; Lean pending.
- **O5** (R05/R06). Compressed-round RBR for **arbitrary** messages (`ĥ` versus `h*`), with the degree-3 bound on
  `Q'` (ArkLib degree lemma for `P`, plus the mask degree).
- **O6** (R07/R08). Soundness-direction identities I4/I5 and the nonzero-polynomial arguments (λ, η, ε).
- **O7** (C08/M05). Joint two-codeword pad privacy under the C1 read-union rule, and the n-block triangular lemma
  (A6).
- **O8** (scope). Succinct verifier (PLAN S1) and the A0 variant are not adopted. B0's verifier reads `u1` in full
  (linear in `q`).
- **O9** (provenance). The Nov-16 Zook revision (U1) is still not inspected. B0 imports no Zook theorem, so nothing
  here depends on it. C6/C7 notes stand.
- **O10** (G01 §4). Do not import z-lean `SumcheckProtocol` into modules that import ArkLib `OracleReduction`
  (`Prover` clash). Route R2 needs neither for the sumcheck: rounds are univariate root counts through I01 and
  Mathlib.
- **O11** (G05/I02). Exact Lean encodings: `Rand`/`len` as `ℕ`-indexed families with `PUnit`/0 outside `1..ℓ+6`;
  the equivalence between `Mask.Data` and `F^{3ℓ+1}`; query tuples as `Fin t → Fin n`.
- **O12** (V-series). Rational proofs of the Profile M/T rows (`norm_num`), including `(19/25)^256 ≤ …`.
- **O13** (I00, only if ArkLib MCA is used). Rational upper bound for `mcaError` (ENNReal) through I00.

---

## 17. Validation evidence (this directory)

Commands (from the repo root):
```
python3 -I evidence/G03/checks/g03_spec_check.py   # -> checks/g03_spec_check.out, "ALL CHECKS PASSED (15)", ~7 s
python3 -I evidence/G03/checks/g03_params.py       # -> checks/g03_params.out, "ALL PROFILE CHECKS PASSED"
```

`g03_spec_check.py` setup:
- GF(2^8) (mod 0x11b);
- novel basis `β_j = x^j`, with LCH14 `W_j` computed and normalizers checked;
- dense random square R1CS with `p=2` (`z_0 = 1` pinned) and `q=3`, satisfied by two different arbitrary-field
  witnesses; `ℓ = 3` with three zero padding rows; also `ℓ = 1`;
- the honest prover called causally on challenge prefixes;
- the verifier is the §8.1 read list.

Results:
- **C1** completeness 96/96 (both witnesses, ℓ ∈ {3,1}, patterns random/zero/one/λ=0/E=0&γ=0/ε=0&α=0/η=0/repeated
  S).
- **I1** mask formulas (A1) by brute-force partial sums.
- **I2** `R = εE(ab+c)+M(α)`.
- **I3** gadget identity.
- **I4/I5** soundness-direction identities for arbitrary decoded data.
- **I6** row combinations = `pow2Size` padded computation.
- **I7** compressed reconstruction for arbitrary messages.
- **Q1** read counts.
- **K1** encoder rank, pad surjectivity, MDS (sampled).
- **K2** pad-first with `0 ∈ L` is fine, while msg-first leaks `c_0` at 0.
- **Z1** exact complete-view laws (coset method, all 65 536 `(ρ1,ρ2)`/`(T,U)`): `real(w1) = real(w2) = sim` for
  8 patterns, `κ > t`, and `0 ∈ L`.
- **N1–N7** controls:
  - `κ < |dS|` leaks;
  - an extra `G1` read leaks (C1), but not when the read-union is within κ;
  - revealing `M(α)`, `σ` or `s_1(α_1)` leaks;
  - msg-first with `0 ∈ L` leaks.
- **S1** (GF(16), two RS codes `n=8, K=2, δ=1/4`): `[C_γ ∧ ¬C_η] ⊆ MCA_1 ∪ MCA_2 ∪ Root` over 600 families × 16 γ,
  200 of them adversarial MCA families. Bad transitions: 207 explained by MCA, 23 by the root alone; 0 violations.
- **S2** query-round inclusion: 0 violations over 9 368 cases.

**Not verified:** any Lean statement (none produced); MCA bounds beyond the sampled inclusion; general-parameter
HVZK beyond the triangular argument and the tested instances; ArkLib/z-lean theorem applicability beyond the type
audits in G01/G04_prep/G03_soundness.

---

## 18. Completion template

**Task ID and status:** G03 — **needs-resolution.**
- The specification is complete and frozen as defaults: formulas, observed data, read set, coins, challenge
  domains, stage relations, extractor, state/bad events, error ledger, simulator, leakage ledger, admissibility and
  profiles.
- Closure needs coordinator ratification of Q1–Q3.
- Open mathematical obligations O1–O13 are each assigned to a producer task. They are proof work, not
  specification gaps.
- An independent reviewer audit is pending.

**Files changed and intended eventual repository:** evidence only, this repo:
- `evidence/G03/SPEC.md`;
- `evidence/G03/checks/{g03_spec_check.py, g03_spec_check.out, g03_params.py, g03_params.out}`.

No `.lean`, `tasks.json`, lakefile, manifest, `Review/`, Capstone target, `.lake/packages` or `evidence/G03_soundness/`
file was edited.

**Exact theorem names and complete types/hypotheses:** none. G03 is a design gate. Proposed typed targets are
listed in §9.4, §9.6, §11.3 and §14.1 for G06.

**Existing theorems reused** (cited, none ported):
- ArkLib 51a35e41 `Spartan.Algebra.{firstVirtual_cubeSum_eq_residualMLE, firstVirtual_degree_le_three, residualMLE_zero_iff_r1cs, firstVirtual_eval}`, `ProximityGap.rs_mcaError_le_of_le_relUDR` (alternative);
- z-lean d6202f1f `LinearCodes.{MCA_unique_decoding_bound, Generator.affineLine_IsMDS}`;
- Mathlib `MvPolynomial.schwartz_zippel_totalDegree`;
- integrated F03, I01, M00, M06;
- local `MaskAlgebra.*`, `Mask.Proofs.*`, `Mask.Proofs2.terminal_suffix`, `NovelBasis*`, `NovelPadQueries.raw_queries_source_independent`, `InterleavedDistance.novelBasis_unique_decoding`;
- G04 scratch `knowledgeSound_of_firstMessage_badEvents`, `nativeState`.

**Proof outline:**
- Completeness: §10.
- Knowledge soundness: claim chain `C_r` plus transition bad events. Each bound is a prefix-fixed root count, MCA or
  spot check; the terminal law is an induction; the extractor decodes `Π_1` (§9).
- HVZK: one block-triangular change of variables over the whole view, with a witness-free virtual proof (§11).

**Validation commands and results:** §17 (15/15 and profile checks pass).

**Transitive `#print axioms`:** N/A (no Lean).

**Remaining assumptions, with producer task IDs:**
- Q1–Q3 → coordinator/G05.
- O1 → C00/F04; O2 → C03; O3 → C05/C06; O4 → M01/R03; O5 → R05/R06; O6 → R07/R08; O7 → C08/M05.
- O10 → R04/R06 module plan; O11 → G05/I02; O12 → V03/V04; O13 → I00/C03.
- O8, O9 are scope/provenance notes.

**Source/model discrepancy or counterexample:**
- The PLAN B0 layout "message coefficients first, then κ high pads" is unsound for ZK in the novel basis when
  `0 ∈ L`: Enc(c)(0) = c_0 (check N7). It also lacks a rank lemma at unaligned indices. It is replaced by the
  pad-first aligned block.
- The PLAN's `F^×` challenge domains are not necessary (zero is a counted root).

**Suggested imports for coordinator and newly enabled cards:**
- G04 can be closed with the dossier §12 text plus §9 here.
- G05 publishes the §14.1 interfaces.
- After G06: C00/C01/C02 (codes), R01/R03/R05/R07 (algebra), M01 (A1/A2) and P00 can start in parallel. I04/I05 are
  instantiations of `E_B` and `nativeState`.
