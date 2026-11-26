# STUDY_A: making bizook agnostic to the characteristic of the field

## Summary (under 400 words)

**Verdict.** Characteristic-generic bizook is feasible. The mathematics is a small, sign-and-factor-2 generalization, and the char-2 case stays recoverable by cheap rewriting lemmas. The cost is in the Lean re-elaboration. The honest estimate is about 27 card-equivalents (range 20 to 40). If only the algebra is generalized and the novel-basis RS stays, the estimate is about 16 (12 to 22).

**Mathematics (hand-derived, then checked numerically on 13 fields of char 2, 3, 5, 7, 11, 13 including GF(9), GF(25), GF(27), GF(49); 1,040 mask checks, 390 full fold-stage runs, 208 front-end runs).**
- The peer's claim is correct. The partial sum of a suffix-selector mask is `s_j(Y) + R_{j-1}·Y + C_j` with `C_j = Σ_{i>j} 2^{i-j-1} s_i(1) + 2^{μ-j}·tail`. Only the constant coefficient carries the powers of 2.
- The coin-to-transcript map `(b_j, C_j)` is triangular with unit diagonal over any commutative ring. It is challenge-free.
- `Σ_b M(b) = C_0`, so sum-zero is exactly one linear condition. Solve it for the coin `a_1`: `s_1(Y) = m_1(Y²−Y) − κY`, with `κ = Σ_{j≥2} 2^{j-1} s_j(1) + 2^μ·tail`. In char 2 this is literally `m_1(Y²+Y)`.
- The verifier sets `c1 = run − 2c0 − c2 (− c3)`. It never divides by 2.
- The fold must be the lerp `col_i + θ(col_{i+m} − col_i)`. The mask coefficients and the gadget (`AB − C`, L1 to L3) acquire signs. The function-level compression bijection needs `|F| > deg`, i.e. `|F| ≥ 5` for the cubic front round. It fails over GF(3), so R05's premise `∃a ∉ {0,1}` cannot be copied.
- Pads for multiplicative-domain RS need `0 ∉ domain` (304,871 cases checked). No affine offset is needed.

**Lean.** The generic theorem chain needs char 2 in 10 capstone cards: M01, R04, R05, R07, R08, R01, C05, P02, P03 and F04, plus `Upstreaming/NovelBasisDegree`. Every other card is free of char-2 lemmas in its proof terms (28 of 65 Work modules, by a proof-term scan). All RS-specific dependence is in the `*_rs` declarations of C00 to C03, C07, C08, F04, I04, M05 and S06. The code-generic interface (CodeHyps, C07.DC, V03.budgetHyp) already suffices for odd-char RS. A monomial-basis instance is needed, with ArkLib's char-free MCA and BW decoder. V04 depends only on the number `|F|`, not on the characteristic.

**Recovery of char 2.** It is not `rfl`. Six rewriting lemmas were proved in Lean scratch (`Gen1.lean`); they cover fold, front and fold steps, `stageUni`, κ and `maskCoeff`. The rest of the defs need the same treatment.

**Packing.** The packed front end is char-2-only. The back end is shared. Sequence char-generic before packing, or M01, R05 and R08 (1,585 lines) are re-proved twice.

**Zook.** Odd-char bizook overlaps Zook in coverage, not in construction. The masks, product gadget, extractor and evidence class all differ, and list decoding is an orthogonal axis (§5).

**Unresolved.** Coin parametrization; front-mask sum-zero; the field and domain choice for N = 2^24; the latest Zook revision was not read; no Lean re-elaboration experiment was run.

---

## 0. Labels, scope, sources

- **[L]** proved-in-Lean in the repo (cited by theorem name).
- **[S-L]** checked by me in Lean scratch (`scripts/Gen1.lean`, compiled against the repo's built oleans, exit 0, no errors).
- **[S-Py]** checked by me in Python scratch (`scripts/*.py`, outputs in `outputs/`).
- **[H]** hand-derived, with the derivation given here.
- **[C]** conjecture.

Scope: nothing outside `evidence/CHARGEN_STUDY/` was written. The repo's `.lake` was used read-only through `LEAN_PATH`; all builds and scans were in `/private/tmp`. No SPEC, Lean, Review or `tasks.json` file was touched.

Sources read this session: `evidence/G03/SPEC.md` (§2, §4, §5, §5.INV, §6); `Bizook/Capstone/InterfacesRev2.lean`, `TargetsRev2.lean`, `TargetsProfiles.lean`; `evidence/G06/G06.md`; the Work cards named below; `Work/V04.lean`; `evidence/PACKING_STUDY/STUDY.md`; `evidence/RUST_ADAPT/PLAN.md` §4.13; `evidence/LD_STUDY/RESULT.md` §8; `rust/zook/DESIGN.md`; `rust/bizook/DESIGN.md`; `Zook/HANDOFF.txt`; the Zook paper (Feb 25 2026 extract, `evidence/G02/fetch/wayback/…pdf`, text lines cited as `zook.txt:N`); ArkLib `EpsCa.lean`, `ReedSolomon.lean`, `BerlekampWelch.lean`.

The Zook paper's Nov 16 revision was **not** read (`evidence/G02/SOURCES_FETCHED.txt` item 1a records it as unobtainable). Everything said about Zook uses the Feb 25 text.

---

## 1. Mathematics

### 1.0 Setup and what today's definitions bake in

Today's definitions are char-2 in these places (file:line):
- `foldOnce` (`InterfacesRev2.lean:521`) is `col_i + θ(col_i + col_{i+m})`, which is the lerp only if `−x = x`.
- `stageUni` (`:548`) uses `m_1(Y²+Y)` for `j = 1`.
- `maskCoeff` (`:553`) uses `(θ²+θ)·∏`.
- `frontStep` and `foldStep` (`:560`, `:562`) use `c1 = run + c2 (+ c3)`.
- `frontObsMu` (`TargetsRev2.lean:651`) is `coin0 + coin1 + coin2`, which is `s_1(1)`.
- `frontObserve` and `stageObserve` (`:645`, `:640`) use `c0_j = s_{j+1}(1)` or `tail`.
- `Qfront` (`:468`) is `ε·eq·(ÃzB̃z + C̃z)`.
- `muBatch`, `eL1` to `eL3`, `PhiLam`, `sigma1Msg`, `sigma2Init` (`:516` to `:559`) all use `+` where a sign is needed.
- `R05.frontBij` and `foldBij` (`:1121`, `:1124`) use `c0 + (c0 + c1 + c2 + c3) = run`.

`eqPoly` (`:449`) is already `∏(τX + (1−τ)(1−X))`, so it is char-generic.

Notation. Stage mask: `M(X) = T + Σ_{i=1}^{μ} s_i(X_i)·P_i(X)`, with `P_i := ∏_{l>i} X_l` and `s_i(Y) = a_i·Y + b_i·Y²` (no constant term, as in SPEC §5, lines 502 to 507). `T` is the tail coin. `2^e` means `(2:F)^e`.

### 1.1 Lemma A (partial sums, any field) [H] + [S-Py]

For `θ ∈ F^{j−1}`, writing `h_j(Y) := Σ_{b∈{0,1}^{μ−j}} M(θ, Y, b)`:

    h_j(Y) = s_j(Y) + R_{j−1}(θ)·Y + C_j,
    R_{j−1} = Σ_{i<j} s_i(θ_i)·∏_{i<l<j} θ_l,
    C_j     = Σ_{i>j} 2^{i−j−1}·s_i(1) + 2^{μ−j}·T.

*Derivation.* The key fact is `Σ_{b∈{0,1}^m} ∏ b_l = 1`: only the all-ones point survives.
- Terms `i < j`: `s_i(θ_i)·∏_{i<l<j}θ_l · Y · ∏_{l>j}b_l`. The `b`-sum is 1. Each contributes `s_i(θ_i)…·Y`, i.e. to the linear coefficient.
- Term `i = j`: `s_j(Y)·∏_{l>j}b_l`, summing to `s_j(Y)`.
- Terms `i > j`: `s_i(b_i)·∏_{l>i}b_l`, with `b_{j+1..i−1}` free. That gives `2^{i−j−1}` copies of `Σ_{b_i} s_i(b_i)·1 = s_i(0)+s_i(1) = s_i(1)`. This is constant in `Y`.
- Tail: `2^{μ−j}·T`.

The peer's claim (terms with `i > j+1` contribute `2^{i−j−1}s_i(1)`, tail `2^{μ−j}` times, constant coefficient only) is **correct**.

*Corollaries.*
- `C_j = s_{j+1}(1) + 2·C_{j+1}` and `C_μ = T`.
- Define `C_0 := Σ_b M(b) = Σ_{i≥1} 2^{i−1}s_i(1) + 2^μ·T`.
- The hidden constant `c·X_1⋯X_μ` contributes `c·∏_{l<j}θ_l·Y`, to the linear coefficient only.
- Char 2: `2^e = 0` for `e ≥ 1`, which gives SPEC SM2 (lines 531 to 534): `s_{j+1}(1)` for `j<μ`, `T` for `j=μ`.

*Check.* [S-Py] `outputs/t1.out`: formal polynomial identity (partial sum computed by brute-force cube sum with `Y` a formal variable) for μ = 1..4 and 13 fields: **1,040 checks, 0 failures**. Fields: GF(2), GF(4), GF(8), GF(16), GF(3), GF(9), GF(27), GF(5), GF(25), GF(7), GF(49), GF(11), GF(13).

The front mask has the same structure with `s_j(Y) = a_jY + b_jY² + d_jY³` and `ℓ` variables. [S-Py] `outputs/t4.out` checks the front-end run below.

### 1.2 Lemma B (sum-zero is one linear condition) [H] + [S-Py]

`Σ_b M(b) = C_0`. So "sum-zero for every coin value" is a single linear form `C_0(coins) = 0`. Parametrize the **free coins** as today (`m_1 := b_1`, `a_j, b_j` for `j≥2`, `T`) and let the verifier-side parameterization be

    a_1 := −b_1 − κ,   κ := Σ_{j≥2} 2^{j−1}(a_j + b_j) + 2^μ·T,
    s_1(Y) = b_1·(Y² − Y) − κ·Y.

Then `C_0 = 0` for **every** coin value, malicious decoded coins included. This is the property SM1 needs at the stage start (SPEC lines 515 to 525): the stage-start claim equals the unmasked claim. Because the shape is fixed by the verifier's parameterization, no check on the decoded coins is needed.

- Char 2: `κ = 0` and `−=+`, so `s_1(Y) = m_1(Y²+Y)`, literally today's `stageUni`. [S-L] `CharGen.stageUniG_eq_char2`, `kappaG_char2`.
- Why solve for `a_1` and not for `T`: `a_1` is the only coin that no observed quantity touches (Lemma C), so the constraint costs no transcript freedom. Solving for `T` would need `2^{−μ}` (fine in odd char, impossible in char 2) and would make the observed `C_μ = T` non-free.
- Negative controls [S-Py] `outputs/t2.out`: the literal char-2 mask `m_1(Y²+Y)` has non-zero mask sum in 33/50 to 48/50 random trials over every odd-char field tested, and 0/50 over all char-2 fields. The unconstrained `s_1` fails in char 2, as the repo already records (SPEC line 524; `sum_mask_general_ne`).

### 1.3 Lemma C (coin-to-transcript map is unitriangular, challenge-free) [H] + [S-Py]

The sent coefficients of round `j` are `(c0, c2) = (C_j, b_j)`. The linear coefficient is unsent.
- `C_j` involves only `s_i` for `i > j ≥ 1` and `T`. So `a_1` never enters `C_j`.
- The map `(b_1, a_2, b_2, …, a_μ, b_μ, T) ↦ ((C_j)_{j=1..μ}, (b_j)_{j=1..μ})` is triangular. `C_μ = T`, `C_j − 2C_{j+1} = a_{j+1} + b_{j+1}`.
- Inverse: `T = C_μ`, `a_{j+1} = C_j − 2C_{j+1} − b_{j+1}`.

This is a bijection `F^{2μ} → F^{2μ}` over any commutative ring, whatever `2` is. It does not depend on `θ`, and the hidden constant and `R_{j−1}` touch only the unsent coefficient. In char 2 it is SM3. [S-Py]: the `2μ × 2μ` matrix has determinant ±1 (sign from row ordering) in every field and μ tested.

The front mask is the same: coins `(a_j, b_j, d_j)_{j≤ℓ}, T`; observations `µ̃ = C_0`, `C_j`, `b_j`, `d_j`; same triangularity; invertible in all 13 fields for ℓ = 1..4 [S-Py] `outputs/t4.out`. Here `µ̃ = Σ_j 2^{j−1}s_j(1) + 2^ℓ T` replaces `coin0 + coin1 + coin2` (which is `s_1(1)`, the char-2 value).

### 1.4 Lemma D (verifier reconstruction; the factor 2) [H] + [S-Py]

For a round polynomial `h = Σ_{e≤d} c_e Y^e` with claim `run = h(0)+h(1) = 2c_0 + c_1 + c_2 + … + c_d`:

    c_1 = run − 2c_0 − Σ_{e≥2} c_e.

- It never divides by 2. It works uniformly for char 2 (where `2c_0 = 0` and `−c = c`, giving today's `run + c_2 (+ c_3)`), char 3 (`2 = −1`) and any other.
- In odd char one could omit `c_0` instead and recover it as `(run − c_1 − …)/2`. That would use `2^{−1}`. It is unnecessary, and in char 2 it is impossible.
- "2 is a non-unit" never arises, and in char 3 nothing special happens.
- The compressed-message map `(c_0, c_2, c_3) ↦ polynomial` (given `run`) is a bijection over every field, as polynomials.
- **Function-level injectivity needs `|F| > deg`** [S-Py] `outputs/t6.out` and [H]. A nonzero polynomial of degree ≤ d cannot vanish on all of `F` iff `|F| > d`. In GF(3), the front messages `(c_0, c_2, c_3)` and `(c_0, c_2, c_3 + λ)` give the same function (`Y³−Y ≡ 0`): **front fails, fold passes**. Over GF(2): both fail. GF(4), GF(5), GF(7), GF(8), GF(9), GF(11): both pass.
  - The repo's premise `∃ a, a ≠ 0 ∧ a ≠ 1` (`R05.Target`, `TargetsRev2.lean:1121`) is the char-2 form of `|F| > 3`. Copied literally to GF(3) it would hold (`a = 2`) while the front claim is false.
  - Generalized premise: `3 < |F|` for the front, `2 < |F|` for the fold.
  - This matters for the function-level statements R05 proves; the protocol itself (the verifier works with polynomial coefficients) is unaffected.

### 1.5 Lemma E (verifier's σ2 update coefficients) [H] + [S-Py] + [S-L]

With `P_j = ∏_{l>j} θ_l`, the coefficients with which each coin cell enters `M(θ)` are:

| coin | coefficient (generalized) | char 2 |
|---|---|---|
| `b_1` | `(θ_1² − θ_1)·P_1` | `(θ_1²+θ_1)P_1` |
| `a_j`, `j≥2` | `θ_j P_j − 2^{j−1}·θ_1 P_1` | `θ_j P_j` |
| `b_j`, `j≥2` | `θ_j² P_j − 2^{j−1}·θ_1 P_1` | `θ_j² P_j` |
| `T` | `1 − 2^μ·θ_1 P_1` | `1` |

- [S-Py] `outputs/t2.out`: `M(θ) = ⟨coef, coins⟩` and the char-2 case equals today's `maskCoeff` for all tests.
- [S-L] `CharGen.maskCoeffG_eq_char2`: `maskCoeffG μ θ = maskCoeff μ θ` under `[CharP F 2]`.

### 1.6 Whole fold stage [S-Py]

`outputs/t3.out`: 390 complete masked fold stages (μ = 1..5, all 13 fields) with the generalized lerp fold, the generalized mask, the hidden constant `c`, arbitrary (malicious) decoded coins, and the verifier's `c1 = run − 2c_0 − c_2`. Every run has:
- stage-start identity `Σ_b[⟨v,k⟩ + M'(b) + c∏b] = ⟨v,k⟩ + c`;
- per-round `c1` reconstruction and `h(0)+h(1) = run`;
- final claim `⟨v',k'⟩ + ⟨coef(θ), coins⟩ + c∏θ`.

All pass, including GF(2) and GF(3). The existing fold `col_i + θ(col_i + col_{i+m})` is not the multilinear binding in odd char (checked); the lerp is required, and equals today's fold in char 2 [S-L] `CharGen.foldOnceG_eq_char2` (for any `F`-module `V` with `x + x = 0`).

### 1.7 Front end and the product gadget [H] + [S-Py]

Zero-check polynomial `P_τ = eq(τ,·)·(Ãz·B̃z − C̃z)` (the minus is invisible in char 2). `Σ_b P_τ(b) = res̃(τ)` and `ε`, `α`, rounds are unchanged. The front-mask run (`Q = εP_τ + M`, `run_0 = µ̃`, `c1 = run − 2c_0 − c_2 − c_3`) is checked for ℓ = 1..4 on all 13 fields: 208 runs, 0 failures [S-Py] `outputs/t4.out`.

Product gadget with `T = ρ1 + λa`, `U = ρ2 + λb`, `π = ρ1ρ2`, `σ = ρ1 b + ρ2 a`:
- `TU = π + λσ + λ²ab`.
- With `R = εE(ab − c) + M(α)` and `c = c_pub + c_w`, the L3 identity holds exactly:

      λ²·M(α) − εE·π − εE·λ·σ − εE·λ²·c_w  =  λ²R − εE·T·U + εE·λ²·c_pub.

  Checked on all 13 fields [S-Py].
- The batched claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` keeps its shape. The generalized data are:
  - `σ2 = (1, η, −η²εE, −η²εEλ)`;
  - `σ1`: `w`-cells `λ r_A^w + ηλ r_B^w − η²λ²εE r_C^w`, mask cells `η²λ²α_j^e∏_{i>j}α_i`, tail `η²λ²`;
  - `µ = (T − λa_pub) + η(U − λb_pub) + η²(λ²R − εETU + εEλ²c_pub)`.
- The sign pattern is one consistent choice, not the only one. In char 2 it reduces to SPEC §4 (lines 466 to 485) and to `muBatch` (`TargetsRev2.lean:539`).
- The soundness side (R08: `Φ(λ)` is degree 2 in `λ`; `lamC2_ne_zero`) needs only `x + y = 0 ↔ x = y` replaced by `sub_eq_zero`. The degrees are the same, so the `2/|F|` counts are unchanged.

### 1.8 Lemma F (pad lemma for monomial RS on any domain) [H] + [S-Py]

Code: `gen(n,K)(x, i) = d_x^i` for an injective domain `d : Fin n → F`. LAY-DP high pads occupy indices `B, …, B+κ−1` with `B = 2^r`, `κ ≤ B`. Claim: for `q ≤ κ` distinct rows `x_1..x_q`, the map `pads ↦ (Σ_j p_j d_{x_r}^{B+j})_r` is surjective **iff all queried `d_{x_r} ≠ 0`**.

*Derivation.* The matrix is `diag(d_{x_r}^B) · V`, with `V = (d_{x_r}^j)_{r<q, j<κ}` a Vandermonde matrix of rank `q` (distinct points, `κ ≥ q`). The diagonal is invertible iff every `d_{x_r} ≠ 0`. At `d_x = 0` the value is forced to 0 (`B ≥ 1`).

- **No affine offset is needed.** The condition is `0 ∉ domain`, which multiplicative subgroups and cosets satisfy automatically. It is the exact analogue of the novel-basis condition `basis(B_s)(x) = W_r(x) ≠ 0`, which fails at `0` on a linear (non-affine) domain (SPEC lines 441 to 443, INV-7).
- Pad-first (low) pads, used for `W2`: surjective for any distinct points, even `0 ∈ domain`.
- Block factor `x^{aB+b} = (x^B)^a·x^b` is exact, so the LAY-DP reshape and kernel factorization have the same form [H] (efficiency; the Lean interface carries no efficiency target).
- Check: [S-Py] `outputs/t5.out`: **304,871** (field, B ∈ {1,2,4}, κ, subset) cases over 13 fields. Zero violations of `[high pads surjective ⟺ no queried point is 0]` and zero violations of low-pad surjectivity.
- Cross-source: `rust/zook/DESIGN.md` ("a Vandermonde system at distinct nonzero points") uses the same argument; `Zook/HANDOFF.txt` lists "evaluation points are distinct and nonzero" in `Admissible`.

### 1.9 Code-level facts without characteristic [sourced]

- ArkLib `ProximityGap.rs_mcaError_le_of_le_relUDR` (`EpsCa.lean:179`) is stated for `domain : ι ↪ F` and any `deg`, with `ε ≤ n/|F|`. No `CharP`, no power-of-2 hypothesis. This is the lemma C03 consumes (`Work/C03.lean` header).
- ArkLib `BerlekampWelch.decoder` and its correctness (`BerlekampWelch.lean:56`, `:99`, `:133`) are over any field. No `CharP`.
- `ReedSolomon.code` (`ReedSolomon.lean:65`) is `degreeLT` evaluated on an embedding, char-free.

### 1.10 Small fields, domain sizes, odd-char 2^k domains [H] + [S-Py]

- **2-power domains.** Char 2: `|F^×|` is odd, so there is no 2-power multiplicative subgroup. This is why bizook uses additive domains. Odd char: a domain of size `n = 2^d` needs `2^d | |F| − 1`. [S-Py] `outputs/t5.out`: `v2(|F|−1)` is 1, 3, 1, 2, 3, 1, 4, 1, 2 for GF(3), 9, 27, 5, 25, 7, 49, 11, 13. Cosets of any subgroup (any `n | |F|−1`) and arbitrary subsets also work, because the generic interface has `n : ℕ+` (`shapeN12` is generically admissible, G06.md §4.1).
- **Level sizes in the proved profiles.** `smr24` has `n_0 = 4,194,304 = 2^22`, and `smr20` has `2^18` (`TargetsProfiles.lean:~41`). An odd-char instance at `N = 2^24` needs `2^22 | |F|−1`.
- **Candidate fields** [S-Py `outputs/t5.out`]:
  - `p = 2^64 − 2^32 + 1` squared: `v2(p²−1) = 33`, so 2-adicity is ample. But `p² < 2^128` by the factor `1 − 4.7·10⁻¹⁰`, so V04's literal premise `2^128 ≤ |F|` fails. The ledger has margin (SPEC: `2^{−100.100}` at `N=2^24` factor 1, i.e. 6.7% below the budget), so the budget plausibly still holds when re-evaluated at `|F| = p²` [C]. It needs a recomputation of `closedForm` at `p²`.
  - `BabyBear⁴` has 123.6 bits (`v2 = 29`). The `n/|F|` terms grow by about `2^4.4`, so it likely fails the `2^−100` budget at the large sizes [C].
  - A 128-bit prime field with 2-adicity ≥ 22 also works [C: existence not constructed here].
  - The Goldilocks and BabyBear constants are from my general knowledge (not from the repo); the arithmetic above was computed here.
- **Tiny fields.** GF(2) and GF(3) are excluded in practice (`|F| ≥ 2^128` for the budget). Theorem-level corner cases:
  - Front compression bijection: `|F| ≥ 5` in odd char (§1.4).
  - Non-Boolean witnesses: `2 < |F|` (F07 `exists_non_bit_iff_two_lt_card`), automatic in odd char.
  - Fold-only needs `|F| ≥ 3`.
  - Char 3: `2 = −1`, no division anywhere, nothing special.

---

## 2. Lean: where char 2 is actually used

### 2.1 Method [S-L]

I wrote a meta-program (`scripts/ProofTermCharScan.lean`) that imports `Bizook` and, for every theorem or definition in `Bizook.*` and `Upstreaming.*`:
- records whether its proof term or type mentions a constant under `CharTwo.*` or `ringChar*` (a **direct** use);
- propagates "taint" through the constant-dependency graph (a **transitive** use).

I excluded `CharP.ofCharZero` and `CharP.cast_eq_zero`: they appear in I00, I01, V03 and S02 only for `ℚ` casts, not char 2.

Limits:
- It sees uses that go through a named Mathlib lemma. It would miss a char-2 fact obtained only by instance reduction.
- It says nothing about the extra *statement-level* dependence on definitions that will change (§2.4).
- `[CharP F 2]` appears as a binder 394 times in the capstone files (112 in `TargetsRev2.lean`). Section variables are included in a theorem's signature whenever `F` is, so the binder is no evidence of use. The scan is.

Outputs: `outputs/charscan_modules.out` (per-module taint and leaf sets), plus the path searches below.

### 2.2 Result by card

**Class A: direct `CharTwo` use in a proof body (10 Work cards, plus 1 Upstreaming module).**

| card | lines | declarations using `CharTwo` | what char 2 does there |
|---|---|---|---|
| M01 | 836 | `Generic.cube_ind`, `Generic.cube_term` (lines 168, 206, 374), `stageUni_one_one` | `Σ_{v∈{0,1}} 1 = 0` in the cube sums. Becomes `2^k`. |
| R04 | 452 | `frontStep_of_rep`, `foldStep_of_rep` (66, 75), `foldCols_one` (128) | `2 = 0` in round reconstruction; `x+x = 0` in fold |
| R05 | 346 | `two_zero'` at ~12 sites (62 to 263) | the compression identities, the `Y²+Y` bijection and the GF(2) control |
| R07 | 534 | `I4_holds`, `comp_holds`, `eL3_eq_PhiLam` (418, 427, 444, 468) | I4/I5 and L-COMP sign cancellations |
| R08 | 403 | `lamC2_ne_zero`, `batched_iff`, `eL_ne_zero` (213, 276, 277, 298) | `x+y=0 ↔ x=y` |
| R01 | 172 | `resTable` (156) | `CharTwo.sub_eq_add` |
| C05 | 309 | `switchIff_holds` (206) | `2 = 0` |
| P02 | 1,138 | `phi_zero` (574) | `2 = 0` |
| P03 | 869 | `Control.muBatch_honest` (290, 300), in a negative-control namespace | `x+x = 0` |
| F04 | 389 | `normalizers_of_betaIndependent` (237), `Wpoly_root_mem_span` (247) | the `F_2`-linear algebra of `β` (RS-instance only) |
| `Upstreaming/NovelBasisDegree` | 145 | `Wpoly_eval_add`, `Wpoly_eval_lower` (112, 122) | additivity of the subspace polynomial (RS-instance only) |

The older `Bizook.Model.*`, `Bizook.Proofs.*` and `MaskAlgebra` modules also use `CharTwo` directly (Fold, FoldRound, Product, Components, Mask, Sumcheck). They predate the capstone and are not in the generic chain.

**Class B: char-2-free themselves but reach class A through the dependency graph.**
- Algebra chain (reaches M01/R04/R05/R07/R08/R01): R03, R06, C06, S01, S02, S03, S04, P04, P05, M07, M08, I06, I07, V02, S06 (`knowledgeSound` family), H00, H04, H04All.
- RS chain (reaches F04 and `NovelBasisDegree`): C00, C01, C02, C03, C07, C08, plus the `*_rs` or `*_rsParams` declarations of I04 (`agree_rs`, `level0_u_rs`), I05 (one declaration), M05 (`unif_rs`) and S06 (`rs_discharge`, `codeHyps_rs`, `target_rs`).
- Path checks [S-L]:
  - `H00.target` has **no** path to F04 or `NovelBasisDegree`.
  - `S06.knowledgeSound` has no such path.
  - `H04.target` reaches it only via `H00.rs → S06.codeHyps_rs → F04.rs_normalizers → F04.normalizers_of_betaIndependent`.
  - So the generic capstone is RS-novel-basis-free; the char-2 content in the generic chain is the algebra only.

**Class C: no char-2 lemma in the proof closure (28 of 65 Work modules).** C04, C09, F02, F03, F05, F07, I00, I01, I02, I03, M00, M02, M03, M04, M06, P00, P01, R00, R02, R09, S00, S05, V00, V01, V02a, V03, V04, V04All. Their `[CharP F 2]` binders (or `Field128` specializations) are carried through the frozen statements and are not used by the proofs.
- F07 is generic and its char-2 lemmas are statement-level: `charTwo_card_eq_two_pow`, `charTwo_exists_non_bit_iff`.
- F02, F03, F05 and F07 hold the `Field128` specializations, which are `rfl` instances of generic lemmas (`F07.lean:37 to 71`).

### 2.3 Which cards generalize mechanically, which need new arguments

- **New arguments (5 cards, ~2.6k lines):** M01, R04, R05, R07, R08.
  - M01's cube sums are already written with an abstract bit-type `V` and a hypothesis `hbit`, and char 2 enters only at the three marked uses. The change is local, but the result statements change from `0` / `1` to `2^k`-weighted values, and the SM3 bijection changes from `s_{j+1}(1)` to the `C_j` recursion. This is real work, not a binder change.
  - R05 additionally changes its premise and function-level bijection statements (§1.4).
- **Edits (8 cards):** R01 (`sub_eq_zero`), R03 (`sumQ`, `sum_frontMask`), R06, C05, C06, C09 (`eqw`/`foldEnc` for the lerp fold), P02 (`phi_zero`), P03.
- **Re-elaboration only (about 15 to 20 cards):** the remaining cards that mention the changed definitions. By grep they are C05, C06, C09, I06, M01 to M05, P00, P02 to P04, R00, R03 to R08, S00, S02 and S03; the downstream S01, S04, S06, V02, I07, M07, M08, P05, H00 and H04 follow. Most need no proof change if the definitions keep their names and types.
- **Not affected:** the 28 Class-C cards above, except for re-checking against re-frozen definitions.

### 2.4 Does the code-generic interface already suffice for odd-char RS?

At the level of the **interface**, yes. [L] The generic theorems are stated for any `CodeFam F` with `CodeHyps` (U, INJ, CA, PAD), `C07.DC` and `V03.budgetHyp`: `H00.Target` (G06.md §5, `Work/H00.lean` header; `H00.target` and `S06.knowledgeSound` have no path to the novel basis, §2.2). The only char-2 content in the generic chain is the algebra of §1. What must be supplied for odd-char RS:

| item | needed instance | reuse |
|---|---|---|
| code family | `rsFamMono dom : CodeFam F := fun n K x i => (dom n x)^i` | new, ~10 lines; range identity with `ReedSolomon.code` is by definition (`degreeLT` map) |
| INJ (`LevelCode.Inj`) | Vandermonde injectivity for `K ≤ n`, injective `dom` | Mathlib `Matrix.vandermonde` / Lagrange |
| U | RS distance `n − K + 1` | ArkLib `ReedSolomon.dist_eq_of_le` (already used by C03 bridge iv) |
| CA | `ε ≤ n/|F|` at relUDR | ArkLib `rs_mcaError_le_of_le_relUDR` (§1.9) |
| PAD | `0 ∉ domain` plus Vandermonde (§1.8) | new lemma, small |
| DC (`C07.DC`) | `decCol := BW decoder + coeff extraction` | ArkLib `BerlekampWelch.decoder`; coefficient extraction is `f.coeff i` (monomial), simpler than `novelCoeffs` |
| numeric `budgetHyp` | V04 profile tables | see below |
| field and domain data | an `RSParams'` record with `n \| \|F\|−1` clauses in place of `d+1 ≤ e` and `BetaIndependent` | new; replaces `RSLevel e`, `FieldShape.card_eq = 2^e`, O1 |

The only RS cards that become irrelevant are C00 (FFT spec), the normalizers part of F04, and `NovelBasis*`. The generic `C02.g`, `C08.g` and `C07.g` children are reused.

### 2.5 What V04 and the profile machinery assume about |F| and the characteristic

- `V03.budgetHyp ca ca2 P := closedForm ca ca2 P.shape (ell p q) |F| ≤ P.knowledgeBudget ∧ P.knowledgeBudget < 1` (`V03.lean:15`). It depends on `|F|` only as a number.
- `V04.budgetHyp_of_table` (`V04.lean:625` to `628`) is stated for `RSParams F` with `2^128 ≤ Fintype.card F` and `P.shape = table mode k`. The characteristic enters only through the binder `[CharP F 2]` and `RSParams`.
- `V04shape` carries `RSLevel 128 l` and `RSAux 128 sh` (`V04.lean:12`). Those clauses are the char-2 part: `log₂ n + 1 ≤ e`, with `n = 2^d` the additive domain size.
- The profile tables `smr*` are `Shape` values (data); `smrAt`, `minT` and the `decide +kernel` evaluations are pure arithmetic on `n, K, rad, t, κ`. They are unchanged.
- So the odd-char V04 is: replace `RSLevel e` by an `RSLevelMult` clause (`n` a power of two, `n | |F|−1`, same `K ≤ n`, `2·rad + K ≤ n`, `κ ≤ body`), keep every table, and re-state `|F| ≥ 2^128` (or re-evaluate `closedForm` at the actual `|F|`, §1.10).

---

## 3. Is the char-2 instance of the generalized statement today's protocol?

### 3.1 Answer

**Not definitionally (`rfl`), but by cheap local rewriting lemmas.**
- The generalized definitions contain `2·c_0`, `−x` and `2^e` factors. These reduce only after `(2 : F) = 0` and `−x = x`, so they are propositionally, not definitionally, equal to today's.
- [S-L] `scripts/Gen1.lean` (compiles with no errors against the built repo) proves, for `[CharP F 2]`:
  - `foldOnceG_eq_char2` (generalized lerp = today's `foldOnce`, for any `F`-module `V`);
  - `frontStepG_eq_char2`, `foldStepG_eq_char2`;
  - `kappaG_char2` (κ = 0);
  - `stageUniG_eq_char2` (the κ-corrected `s_1` = `m_1(Y²+Y)`);
  - `maskCoeffG_eq_char2` (all `2μ` coefficients).
- Still to write, by the same pattern (not done here): `Qfront`/`ab−c`, `muBatch`, `eL1` to `eL3`, `PhiLam`, `sigma1Msg`, `sigma2Init`, `frontObsMu`, `frontObserve`, `stageObserve`, the generalized `Params`.
- This is the route to recover today's theorem. Prove the generalized `H00G`. Then show the generalized prover, verifier, claim family and simulator slots (`P00.prover`, `P01.verifier`, `R00.chain`, `M02.psi`) equal today's under `[CharP F 2]` by `funext` plus the lemma set. The model then rewrites to today's `mkModel`. The existing `H04.Target`, `H04All.profileAll` and the Field128 capstone follow by `simp`.
- The alternative that needs no rewriting: keep today's char-2 cards untouched and add generic cards in parallel. That duplicates ~3k lines of algebra and is not recommended.
- Frozen-target consequence: `Params`, `RSParams`, `Candidate` and ~112 binders in `TargetsRev2.lean` mention `[CharP F 2]`. The generalization is a re-freeze (rev 8), as rev 2 was (G06.md B7).

### 3.2 Card-count estimates (card equivalents; one card ≈ one existing Work module of 200 to 800 lines)

| package | content | estimate | basis |
|---|---|---|---|
| gate | SPEC revision (suffix-selector, fold mask, gadget, premises) plus independent review | 1 gate (not cards) | G03 had its own gate |
| definitions and re-freeze | new `Params` without `CharP`; ~14 generalized defs; char-2 compat lemmas | 2 | `Gen1.lean`: 6 lemmas in ~110 lines took one pass; the rest are the same shape |
| algebra, new arguments | M01 (×1.5), R04, R05, R07, R08 | 5.5 | 2,571 lines; M01 is the largest |
| algebra, edits | R01, R03, R06, C05, C06, C09, P02, P03 | 4 (8 cards × ~0.5) | direct uses are 1 to 3 per card |
| re-elaboration | 15 to 20 cards mention changed defs | 3 to 6 | ~0.2 to 0.3 each; unknown until built (see §6) |
| odd-char RS instance | F04′, C01′, C02′, C03′, C07′, C08′, `_rs` wrappers (I04/M05/S06), V04′, H04′ | 8 to 10 | each ≈ 30 to 40% the size of its novel-basis twin: C00 to C03, C07, C08 and F04 total 2,717 lines, plus 1,052 in Upstreaming |
| concrete field with 2-adic domain (optional) | e.g. `GaloisField p 2` with cyclic-group root of order `2^22` | 1 to 2 | Pratt certificate for `p`; root by `IsCyclic` |

- **Full char-generic, odd-char corollary, char-2 recovered: about 27 card-equivalents (range 20 to 40).**
- **Algebra-only (char-generic algebra, RS novel-basis only, so a char-generic statement whose only inhabited instance is still char 2): about 16 (12 to 22).**
- Context: the capstone has ~83 tasks; the packing study estimates 50 to 55 cards for packed bits (`PACKING_STUDY/STUDY.md` §4). The estimates here are [H] and not backed by a build.

---

## 4. Interaction with packing (Flock comparison)

- The packed bit front end (`evidence/PACKING_STUDY`) is **char-2-only**: bits are `F_2` elements, packing is by the trace-dual / Frobenius coordinates, and the new "squaring bridge" is sound "because squaring is additive in characteristic 2" (`STUDY.md:131` to `152`). It has no odd-char analogue. A Boolean witness in odd char is just a field element with a `w·w = w` row, handled by the unpacked capstone.
- The packing study's design keeps bizook's **back end unchanged**: code switching, fold masks, blinded terminal, ending in the K-linear claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` (STUDY.md §0 item 2). That back end is exactly what this study makes char-generic. So the two are orthogonal. Packed `B^pk` at char 2 would sit on the generalized back end via the compat lemmas of §3.
- **Sequencing issue.** `STUDY.md:195` counts "char-2 mask, round and aggregation algebra M01, R05, R08" (1,585 lines) as reused as-is for `B^pk`. If char-generic is done, these cards change. Doing packing first means re-proving them twice. Do the char-generic card set first, or do both against the generalized definitions.
- **Flock comparison.** Flock is a bit-circuit, char-2 packed system (non-ZK by its authors, PACKING_STUDY §3). Odd-char bizook has no packed-bit story and no Flock row. Its natural comparison is with Zook (§5) and with field-native circuits (the repo's `rust/zook` has mldsa and ecdsa bridges).
- The proved capstone is unpacked, one cell per witness element, `N ≤ 2^24`. That is unchanged by this study.

---

## 5. Interaction with Zook, stated plainly

Zook (Chiesa, Fenzi, Weissenberg, ePrint 2026/391, Feb 25 text) is an HVZK IOP for R1CS whose zero-knowledge needs `char(F) ≠ 2` (`zook.txt:840`, Lemma 6.4 at `:2187`, Thm 11.3 at `:4042`). A char-generic bizook in odd char covers the same relation (square R1CS, `ℓ = n_0` power of two in Zook's Thm 11.3, any `p, q` in bizook) and the same regime (HVZK, a code-agnostic interleaved-RS skeleton). It still differs, row by row (my reading of the Feb 25 text; the RUST_ADAPT §4.13 table is the earlier statement of the same comparison):

| aspect | bizook (char-generic, this study) | Zook | label |
|---|---|---|---|
| zero-check / sumcheck mask | suffix-selector `T + Σ s_j(X_j)∏_{l>j}X_l`, **coins inside the committed oracles** (`W1`, `W2`), compressed `(c_0, c_2 (, c_3))`; the `2^{k−j}` factor sits only in the constant coefficient (Lemma A) | **sum of univariates** `Σ_j s_j(X_j)` as separate ZK-encoded mask oracles, `µ̃`, full `ĥ_j`; the non-constant coefficients of `ĥ_j` are `2^{k−j}` times those of `s_j`, which is why `char ≠ 2` is needed (`zook.txt:2237`) | [H] vs sourced |
| hidden-ness of `Az, Bz, Cz` | the **hidden product gadget** `(ρ1, ρ2, π, σ)` in `W2`; no value of `a`, `b`, `c` is revealed | `3(log ℓ + 1)` inner-mask oracles `ξ̄_{M,i}` vanishing on {0,1}; masked values revealed; a zero-evader `ze` for the joint constraint (Constr. 11.4, `zook.txt:4040`+; Thm 11.3 error term `ε_zero`) | sourced (RUST_ADAPT §4.13 row 6) |
| fold masks | degree-2 **sum-zero** masks, `2μ_s` coins in `W2` (Lemma B/C) | a fresh `C_zk` mask oracle per sumcheck (Constr. 6.3) | sourced |
| code switching | unique decoding, no OOD step, pads routed to a carried region | list decoding with OOD and a zero-evader | sourced |
| extractor | straight-line first-oracle extractor `E_B`, which reads only `W1` | RBR knowledge soundness with list sizes `\|Λ\|`, extraction time `Σ t_cor` | sourced |
| code and domain | monomial RS on multiplicative cosets (this study) or novel basis in char 2 | monomial RS on multiplicative cosets, NTT | sourced for Zook |
| verifier | not succinct in the matrices (it computes `r_M^w(α)`) | non-succinct (no holographic step: `zook.txt:1347`) | [H] for bizook (read from `sigma1Msg`, `TargetsRev2.lean:516`), sourced for Zook |
| **what is machine-checked** | **Lean**: completeness, knowledge soundness with the named extractor, HVZK (error 0), query bound and `Σκ ≤ 2^{−100}` at 9 sizes `N = 2^16..2^24`, **in char 2 over GF(2^128), unique decoding** (`H04All`, `profileAll`) | **paper only**. The repo's Lean `Zook/` has typed but *unproved* component targets; the only proved item is honest-acceptance completeness of Construction 7.2 (`Zook/Base.lean`; `Zook/HANDOFF.txt`) | [L] / sourced |

- A char-generic bizook would extend the *Lean-proved* result to odd char at unique decoding. It would **not** by itself match Zook's list-decoding regime. List decoding is an orthogonal axis: `evidence/LD_STUDY/RESULT.md` §8 lists the arguments still needed for list-decoding bizook (OOD, MCA in the Johnson range, the extractor `open` for level 0) and states the composed ZK protocol is *not proved*. Zook §9's lemmas have no char hypothesis (LD_STUDY §8 row "ZK of the OOD answers").
- Where bizook's design is *simpler* in odd char: it needs no extra mask oracles for the zero-check, no revealed masked products, and no `ze` for the R1CS part. Where Zook is ahead: list decoding, a published paper proof, and per-(level) mask oracles that make the ZK argument modular.
- `rust/zook` (the `native-q` backend) is an implementation of a different construction: its DESIGN says "the masking layer and the direct final step are new constructions without a published proof". `rust/bizook` is char 2 over GF(2^128).
- Note `Zook/HANDOFF.txt`: "Do not use this profile for Bizook: its characteristic-two masks are different."

---

## 6. Caveats, what was not done, and unresolved questions

Not done, or limits:
1. **No Lean re-elaboration experiment.** I did not re-freeze the interface and rebuild the capstone with changed definitions. The 15-to-20 "re-elaboration only" estimate is from grep for mentions, not from a build. Stripping `[CharP F 2]` from a scratch copy gave only errors from the frozen statements, which carry it by type, so it carried no information (§2.1).
2. **The generalized sum-zero and partial-sum lemmas are not Lean-proved.** They are hand-derived and checked on 13 small fields (§1.1 to §1.7). Lean covers only the char-2 rewriting lemmas (§3.1). The generalized M01 cube sums are the first proof obligation.
3. **The scan is a proof-term scan.** It cannot see char-2 facts reached only through typeclass reduction, and it flags module-level, not statement-level, dependence.
4. **The Zook comparison uses the Feb 25 text.** The Nov 16 revision was not obtainable (G02 SOURCES item 1a).
5. **Field constants** for the odd-char profile (Goldilocks, BabyBear) are from my general knowledge, not the repo. The derived quantities were computed here.
6. **Numerics**: I tested formal polynomial identities, not security. No new error terms are claimed. The V04 ledger for odd-char fields below `2^128` is not recomputed.

Unresolved questions for the coordinator:
- **Coin parametrization.** Option A (§1.2, existing coin layout plus the κ-correction) keeps today's char-2 definitions literally equal. Option B (coins as observations `(b_j, C_j)`) makes the algebra simpler (`coef(C_j) = (1−2θ_j)∏_{l>j}θ_l`) but changes the `W2` layout in char 2. Which?
- **Front-mask sum-zero.** In odd char the front mask could be made sum-zero too (drop `µ̃`). That is an optional design change; it would shorten the transcript by one cell. Is it wanted?
- **Premise form for R05.** `3 < |F|` (function level) versus restating the statements on polynomials, which need no field-size premise.
- **Field choice for `N = 2^24`.** A 128-bit prime with 2-adicity ≥ 22, `GaloisField p 2` over a ~64-bit prime (needs recomputing `closedForm` at `p²` since `p² < 2^128`), or accepting a weaker target.
- **Proof of the constructive existence** of a 2-power-order root in Lean (cyclic group of units) versus a hypothesis-carrying statement as in today's V04 (`∀ RSParams` over fields with `|F| ≥ 2^128`).
- **Sequencing with packing** (§4), and whether to do the char-generic SPEC revision before or together with the packed-front-end SPEC.
- **Does the paper want this at all?** The Flock comparison is bit-oriented and char 2; an odd-char row would be compared with Zook, which changes the paper's narrative.

---

## Appendix: artifacts (all in this directory)

- `scripts/ff.py`: small finite fields (tables) GF(p^k).
- `scripts/t1.py`: partial sums and sum-zero (Lemma A, B).
- `scripts/t2.py`: observation bijection, σ2 coefficients, negative controls (Lemma C, E).
- `scripts/t3.py`: whole masked fold stages (§1.6).
- `scripts/t4.py`: front-end masked zero-check, gadget identity, front observation bijection (§1.3, §1.7).
- `scripts/t5.py`: pad lemma (304,871 cases), 2-adic table, candidate field arithmetic (§1.8, §1.10).
- `scripts/t6.py`: function-level compression injectivity (§1.4).
- `scripts/Gen1.lean`: char-2 rewriting lemmas, compiled against the repo's oleans (§3.1).
- `scripts/ProofTermCharScan.lean`: the char-2 proof-term scan (§2.1).
- `outputs/*.out`: the corresponding outputs.

Reproduction: Python 3.13 with `python3 scriptname.py` from `scripts/`; Lean with `LEAN_PATH` from `lake env printenv LEAN_PATH` in the repo and `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean scripts/Gen1.lean`. Both Lean scripts use only `import Bizook…` and write nothing into the repo.
