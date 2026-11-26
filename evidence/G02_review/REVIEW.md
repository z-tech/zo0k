# G02 independent review: characteristic-two ZK ingredients

Gate G02 ("Select known characteristic-two ZK ingredients"). Reviewer: independent opus/max review, 2026-11-19.
Object reviewed: `evidence/G02/PLAN.md` and its evidence (`checks/`, `SOURCES_FETCHED.txt`, `fetch/`), against the
G02/G03 cards in `Bizook/Scaffold/tasks.json`, `Review/IOPContract.lean`, the local mask/pad Lean, and the M00/M06
closures. Read-only on the repo except this directory. No `.lean`, `tasks.json`, lakefile or manifest was edited,
and no `lake build` was run, so nothing under `.lake` was written.

## Verdict: ACCEPT WITH CORRECTIONS

G02 can close with **B0** as the G03 baseline and A1–A8 registered as named obligations, provided G03 applies
corrections C1–C10 (§6). I found **no flaw that invalidates the B0 perfect-HVZK claim**:

- I recomputed the **exact** law of B0's complete verifier view, not samples or a hand-built bijection. It is
  witness-independent and equal to the simulator's `Φ(ρ, uniform Y)` for 8 challenge patterns, including all-zero
  challenges, `λ=0`, `E=0`, `γ=0`, repeated query positions and `κ>t`.
- 8 negative controls fail exactly where the theory predicts.
- The Zook characteristic audit is correct.
- The suffix-selector mask algebra holds as polynomial identities over ℤ, so in every characteristic and for every
  challenge value.

The acceptance criterion holds: every masking step either has a known proof (pads, blinder pattern) or is a precisely
stated obligation (A1–A8, with corrections). No full ZK is claimed from an ordinary sumcheck or from marginal
uniformity. The unresolved claims are reported.

Neither of the worker's two blocking reasons blocks B0:

- **U1** (the Nov-16 Zook text) affects only Zook statements that B0 does not import.
- **U2** (no published char-2 theorem) holds by design: the plan carries it as obligations A1–A7, and I verified
  their content independently.

One correction is substantive: the pad budget must also count reads of the blinder codewords G_i (C1). It does not
affect B0 as specified, but G03 could break ZK by adding such reads.

---

## 1. Zook Feb-25 characteristic audit (task item 1)

Text: `evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt`. I re-extracted
`fetch/wayback/zook-391-wayback-20260226163803.pdf` with `pdftotext -layout` (v26.10.0). The output is
**byte-identical** to the extract (sha256 `eec84767…05fe`). PDF CreationDate is 2026-02-25 18:01:33 CET, 82 pages.
`grep` finds exactly 10 `char(F) ≠ 2` occurrences. I read each statement and the proof that uses it:

| Line | Statement | Where the premise is used | Verified source of dependency |
|---|---|---|---|
| 824, 840 | Lemma 2.11 (informal, overview) | L840: "ensures that the mask contribution in the sumcheck claim does not cancel" | sum-of-univariates mask |
| 2129 | Thm 6.2 ZK clause | via Lemma 6.4 | same |
| 2187, 2237 | Lemma 6.4 + proof | L2237: "non-constant coefficients of ĥj are 2^{k−j} times those of sj and char(F) ≠ 2" | the 2^{k−j} factor; masks from Constr 6.3 step 1–2 (L2139–2145) |
| 2833 | Thm 8.1 ZK clause | proof applies Thm 6.2 (L2877) and Thm 7.1 | inherited from 6.2 only |
| 3590 | Thm 9.10 ZK clause | proof (L3600–3615) applies Thm 6.2 and Thm 9.6 | inherited from 6.2 only |
| 3775 | Thm 10.2 ZK clause | proof applies Thm 9.10 per stage, Thm 7.1 base (L3789–3800) | inherited via 9.10 |
| 4042 | Thm 11.3 ZK clause | outer masks `ξ_1(a_1)+…` (L4103–4114), "same linear-algebra argument as in Lemma 6.4" (L4324–4329) | sum-of-univariates mask |
| 4343 | Thm 11.3 value claim | "multiplication by 2 is a bijection" for `v_M = const_M + 2·ξ̄(α)` (L4341) | factor 2, see note (i) |

No characteristic premise appears in Thm 4.5 (L1834), Def 3.16 (L1633), Prop 3.19 (L1673), Claim 3.23 (L1707),
Thm 7.1/Lemma 7.3 (L2467/L2545), Lemma 9.3 (L2941), Lemma 9.8 (L3274) or any RBR clause. I also checked their proofs
for a hidden factor-2 step and found none.

**Every line citation in PLAN §2 exists and says what the plan says.** Checked: L2151 `ĥj ∈ F<max{2,ℓzk}[X]`, L2237,
L3036–3039, L4117–4162, L4163 `α_{log ℓ+1} ← F∖{0,1}`, L4166 `µ̃j = ξj(αj)`, L4341–4343, and the ranges in the §2.2
table.

The plan's §2.5 discrepancies are confirmed:

- **(a)** Equation 8 (L2030) makes `(⊙_j sl)(st,(γ,X))` multilinear. L2161 calls `f(γ,X,…)` "linear in X". The honest
  witness term therefore has degree 2, so `ℓzk = 2` (sending `F<2[X]`) is incomplete.
- **(b)** Lemma 9.5's `(f̂ + X^ℓ r̂)(L)` reveals `f̂(0)` when `0 ∈ L`. My control N1 below confirms the same leak in B0.
- **(c)** Confirmed.

Additional findings not in the plan:

- **(i)** The Thm 11.3 factor 2 contradicts the construction itself. Step 8 defines `v_M` with the inner masks added
  **once** (L4174–4180). The next line rewrites it with `2·` (L4183–4185), and ĝ adds them once (L4142–4157). Under the
  coefficient-1 reading (the construction's own definition), the value-claim argument needs only
  `α_{log ℓ+1} ∉ {0,1}` and no `char ≠ 2`. Then the outer sum-of-univariates mask is 11.3's only real characteristic-2
  obstruction. B0 is unaffected under either reading.
- **(ii)** The informal Theorems 1, 2, 4 (L206, L248, L1293) **omit** the `char ≠ 2` premise that their formal versions
  (8.1, 9.10, 10.2) carry. Never cite the informal statements without it.

## 2. Re-runs and independent derivation (task item 2)

**Worker checks.** I ran `python3 -I` twice on each script. All four outputs are byte-identical to the stored `.out`
files (sha256 `d8d0afba…` and `247d92dd…`, same as in `SOURCES_FETCHED.txt`). Both scripts are seeded and
deterministic. Copies are in `rerun/`.

**My script** (`review_checks.py`, stdlib only, deterministic; a second run was byte-identical). It shares no code with
the worker's checks: its own field (`x^8+x^4+x^3+x^2+1`, checked primitive), its own symbolic algebra over ℤ, and B0
re-implemented from the PLAN text.

**S1, suffix-selector mask, for every (k, D) with 1 ≤ k, D ≤ 5.** These are identities in
ℤ[m, tail, γ, X], hence valid in every field and characteristic and for every challenge value, including 0:

- Brute-force hypercube partial sums equal the general-characteristic closed form
  `h_j(X) = 2^{k−j}·tail + s_j(X) + X·R_{j−1} + Σ_{i>j} 2^{i−j−1}·s_i(1)` with `R_j = γ_j R_{j−1} + s_j(γ_j)`, and
  `µ̃ = 2^k tail + Σ_i 2^{i−1} s_i(1)`.
- Mod 2 this is exactly the plan's formula (= local `maskRound`), and `µ̃ = s_1(1)`.
- The compressed observation `(µ̃; c_{j,0}, c_{j,2..D})` contains **no challenge variable**. `c_{j,1}` does for j ≥ 2,
  which is why it must be reconstructed, not sent.
- The integer observation matrix has **det = ±1**, so it is bijective in every characteristic. The worker's
  "characteristic-agnostic" remark is confirmed in general; the local `maskRound` formula itself is the char-2
  specialization.
- The output equals local `MaskTargets.observe` mod 2.
- The plan's explicit inverse is correct mod 2.
- Char-2 decompression holds: `c_1 = run + c_2 + … + c_D`.
- Running-sum consistency holds, and the final value is `h_k(γ_k) = M(γ) = tail + R_k` (local `suffixEvaluation`).

Hand derivation, valid for all k ≥ 1. For the term with index i:

- i < j: `Σ_{x>j} Π_{l>j} x_l = 1`, which gives `X·R_{j−1}`;
- i = j: `s_j(X)`;
- i > j: the factor `2^{i−j−1}·(s_i(0)+s_i(1)) = 2^{i−j−1}·s_i(1)`, since `s_i(0)=0`;
- tail: `2^{k−j}`.

The PLAN §2.3 derivation is therefore already a complete paper proof. **U3 can be downgraded** to "paper-proved;
Lean pending (A1/M01)".

**S2, Zook mask.** The exact `2^{k−j}`, `2^{k−j−1}`, `2^{k−1}` factors of the Lemma 6.4 proof hold over ℤ for
k ≤ 5, ℓzk ≤ 5. Mod 2:

- rounds `1..k−2` vanish;
- round k−1 is a constant equal to the sum of round k's non-constant coefficients;
- `µ̃ = 0` (k ≥ 2).

So the char-2 rank is exactly ℓzk, against `1+k(ℓzk−1)` needed. Over GF(3), GF(5), GF(257) the rank is full. This
reproduces the plan's E1 table and proves the obstruction for every k ≥ 2, not only at sampled points.

## 3. Attack on B0 (task item 3)

**Model.** I implemented B0 from PLAN §5.2 in contract shape:

- k+6 rounds, one proof string per round;
- W1 coefficients `(w ‖ m ‖ tail ‖ p1)` in the monomial basis with a high pad on nonzero points;
- the exact σ1, σ2, µ, µ′ formulas;
- decision checks (i) and (ii).

The verifier touches proof strings **only** through `read(round,pos)`. The view is `(x, ρ, recorded answers)`, i.e.
`Review.View`'s QueryAnswers. Every verifier-visible scalar is therefore in the tested view by construction: 42 read
cells in the generic case.

Instance: GF(2⁸); R1CS with m = 4 rows, one of them a zero padding row, `z = (1, x1, w)`, n_w = 3; **dense random**
A, B, C satisfied by two arbitrary field witnesses; t = 3 queries per codeword, with replacement. Sizes are as in the
plan: 7 = 3k+1 masks, n1 = 13, n2 = 7.

**Exact-law method.** Fix ρ. The view is affine in the coins `(masks, p1, p2, g1, g2)`, with a coefficient matrix A
independent of `(ρ1, ρ2)` and of the witness. The offset is bilinear in `(ρ1, ρ2)`. Both facts are checked at random
points before use. The view law is then exactly the multiset of cosets `{b(ρ1,ρ2) + Im A}` over all 65 536 pairs.
The simulator is handled the same way, with (T, U) in place of (ρ1, ρ2).

**Results (B2).** For all 8 patterns: real(w1) = real(w2) = Φ(ρ, uniform Y), the same Im A, and identical coset
multisets.

| Pattern | Result |
|---|---|
| generic | rank 33 of 33 coins, so the map is injective (no hidden degree of freedom, no double counting); 65 536 distinct cosets |
| all challenges 0 with `S = (0,0,0)` | rank 29: pad kernel, only 1 distinct position |
| all challenges 1 | equal |
| `λ = 0` | equal (the gadget is still a translation; π, σ stay hidden) |
| `E = eq(τ,α) = 0` with `γ = 0` | equal |
| repeated positions `S1 = (5,5,9)`, `S2 = (9,9,9)` | equal |
| `ε = 0`, `α = (0,0)` | equal |
| `κ = 5 > t` | equal (rectangular pads, nontrivial kernel) |

All honest runs accept.

**Negative controls (B3).** "Differ" means the view laws for w1 and w2 differ, i.e. the condition is load-bearing:

| Control | Laws for w1, w2 |
|---|---|
| `0 ∈ L1` and queried | differ (the `0 ∉ L` condition is needed) |
| `κ1 = 2 <` 3 distinct reads | differ |
| **G1 read at a position outside S1, `κ1 = 3`, `γ ≠ 0`** | **differ** (see C1) |
| same, with `κ1 = 4` | equal |
| same, with `γ = 0` | equal |
| `M(α)` revealed | differ |
| `π = ρ1ρ2` revealed | differ |
| Zook sum-of-univariates mask in place of the suffix mask | differ |

**Exhaustive check (B4).** Over GF(4) I enumerated all 4⁸ core coins (masks, ρ1, ρ2, p1, p2) through the plain
prover/verifier code. The map to `(W1[S1], µ̃, c0, c2, c3, W2[S2], T, U)` is a bijection for both witnesses, at random
and at all-zero challenges.

**Answers to the specific attack questions:**

- **Is every verifier-visible scalar accounted for?** Yes, for the read set of §5.2: µ̃; 3 cells per round; T, U; µ′;
  all of u1‖u2; W_i and G_i at S_i.
- **Is the gadget jointly simulable with the sumcheck and the code openings, with no overcounting?** Yes. The rank
  equals the number of coins, and only the pads contribute kernel.
- **λ chosen after the W2 commitment.** For HVZK, λ is independent of the prover coins and ZK holds for every fixed
  λ, including 0. For soundness, W2 must precede λ, which the schedule ensures.
- **Does any linear dependency leak a·b, ρ-combinations or witness data?** No: the exact laws are equal.
  `R = εE(ab+c) + M(α)` is visible only through T_sc, and `M(α)` is never read.
- **Is the whole view a witness-free function of a uniform vector?** Yes, exactly (Φ, B2).
- **Are κ ≥ t and the pad surjectivity conditions stated correctly?** Yes for B0 as specified, but they need C1
  (blinder-codeword reads) and C2 (novel-basis alignment).

Side observations (soundness and efficiency; not G02 acceptance items):

- At `λ = 0` check L3 is vacuous, at `η = 0` L2 and L3 are, at `ε = 0` the zero-check is, and at `γ = 0` the
  W1–G1 link is. The plan's `F^×` domains for ε, λ, η are therefore needed. If γ ranges over F, `1/|F|` must be
  accounted for.
- B0's verifier reads u1 and u2 in full: `n_w + 3k + 6 + κ1 + κ2` cells, linear in the witness. That is fine for the
  contract's QueryComplexity, but G03 should confirm it meets its "efficient" goal; S1 is the plan's succinct
  alternative.
- Test-quality note: in the worker's `b0_protocol_check.py`, `make_instance` solves a singular 2×2 system (both rows
  equal `[1, x1]`). Every C row therefore falls back to a basic solution supported on columns {0, 2} (verified). The
  conclusions are unaffected, and my B2 uses dense C.

## 4. Other sources (task item 4)

I re-fetched the same Wayback `id_` captures into scratch. **All five sha256 values match `SOURCES_FETCHED.txt`.**
Reported hypotheses:

- **BCL22.** Thm 4.2/4.13: "For every finite field F" (L1559, L1674). Construction 4.14 takes `α ∈ F∖{0}` and seeds
  in `(F∖{0})^s` (L1723–1724). Lemma 4.17 is "(semi)honest-verifier zero-knowledge" (L1823). Its proof uses only
  `α ≠ 0` and nonzero entries of r; I recomputed the relevant 4×4 minor as `±r′r″α²`. Thm 9.1 requires `|F| = Ω(N)`
  with error `O((M+…)/|F|)`. Correct. One nuance: the quote "for every finite field F" comes from Thm 4.2/4.13, not
  from the statement of Lemma 4.17.
- **CFS17.** L463: the multilinear scheme is "not hiding (in fields of characteristic different than 2)", via
  `B̂(2^{−1},…) = a·2^{−k}`. Correctly reported.
- **Libra.** "Let F be a prime field" (L535). Mask `g = a0 + Σ g_i(x_i)` (L1042). "ℓd+1 independent linear
  constraints" (L1119). Correct; the same `2^{ℓ−i}` collapse applies in characteristic 2.
- **Aurora.** Thm 9.2: "over binary fields F", "L be any subspace", `2max(m,n+1)+2b ≤ ρ|L|`, ZK against b-query
  (malicious, Def 4.4) verifiers (L1976–1978). §7.1: "L will be affine so that 0F ∉ L" (L1462–1463). The proof uses
  an affine L disjoint from H1 ∪ H2 (L2013). The plan quotes both; the "any subspace" in the theorem statement is
  Aurora's own looseness.
- **Dia25.** Affine `S^(0) = β_{ℓ+R+1} + ⟨β_0..β_{ℓ+R}⟩` (L183). Thm 4.3 simulator is given `s` (L298). Lemma 4.4
  uses disjointness from `⟨β_0..β_{ℓ−1}⟩` (L338, L419). Correct.
- **ArkLib Spartan.** The local clone is at 608f550b. `git diff 51a35e41 608f550b -- ArkLib/ProofSystem/Spartan` is
  empty. The Terminal oracles are MLE-point queries (`Query := (Fin ℓ_m → R) × (Fin ℓ_n → R)` and
  `Query := Fin ℓ_w → R`, Terminal.lean L31 and L38). Consistent with "not ZK".

**No field-size or characteristic hypothesis is misreported.**

## 5. U6 / G04: can the contract extractor decode without challenges? (task item 5)

**Yes.** The contract's `E : Stmt → all proof strings → coins → Wit` sees `Π_1 = W1`.

- **Unique decoding.** `E` decodes W1 and projects w, needing no challenge and no later string.
- **List decoding.** `E` may enumerate the list and output any candidate whose w-part satisfies the decidable R. The
  contract asks for no efficiency, so the plan's example selection rule is valid and challenge-free.

The RBR state function must still be built so that "decode(W1) invalid" keeps the state at 0 except with the stated
error. That is G04/I04 work.

Observation for G04, outside the G02 scope: the Candidate's `Wit = Fin n → GF(2^128)` is finite and R is decidable.
A brute-force `E` that ignores the proof strings and outputs a satisfying witness whenever one exists therefore
inhabits the contract. With it, `KnowledgeSound` reduces to RBR soundness on false statements, plus the structural
state-function laws, which are trivially satisfiable for true statements. G04 should decide explicitly whether
policy requires a decoding-based E. Either way, U6 does not block G02.

## 6. Corrections G03 must apply

- **C1 (pad budget must include blinder-codeword reads).** If `γ ≠ 0`, reading `G_i(s) = Enc(u_i)(s) + γ·W_i(s)`
  at a position s where W_i is not read reveals `W_i(s)`. Control B3 confirms the leak.
  - Replace the §5.4 rule "each of W1 and W2 may be queried at most κ distinct positions" with: for each i, the set of
    distinct positions read in W_i **or** in G_i has size ≤ κ_i, and the pad-evaluation map is surjective on that set.
  - Add to the §7 item 4 never-reveal list: any G_i cell outside S_i; any out-of-domain or evaluation claim of the
    W_i or G_i polynomials; ρ1, ρ2 or any aux entry in the clear.
- **C2 (novel-basis pad conditions).** `NovelPadPrivacy.affine_highPad_uniform` covers only an aligned pad block:
  - pad at basis indices `2^r·L + j` with `κ ≤ 2^r` and `κ ≤ 2^k`;
  - affine domain `β_N + span(β_0..β_{d−1})` with `d ≤ N`, `k ≤ N+1`;
  - nonzero normalizers.

  So the W1 and W2 messages must be zero-padded to a multiple of `2^r ≥ κ`, or a new rank lemma proved. "Message
  coefficients first, then κ high pads" (§5.1) is exact only for the monomial basis (`Σ pad_j·x^{n+j}`, which needs
  `0 ∉ L`).
- **C3 (naming).** "M01–M06" in PLAN §0.2 and §4 refer to the legacy `MaskTargets` labels, while §6 and §9 use
  scaffold task IDs. Cite legacy results by theorem name, e.g. `Bizook.Mask.Proofs.observation_bijective`,
  `Bizook.Mask.Proofs2.terminal_suffix`.
- **C4 (stale status).** M00 and M06 are integrated. `prob_product` is public as `Bizook.Capstone.M00.prob_product`.
  M06 supplies `prob_view_run_eq` and `exists_simulator_of_stagewise`. Restate A6 as: derive the n-block triangular
  uniformity, or M06's per-stage equality premise with ε = 0, from M00/M06. Drop "M00 can start now".
- **C5.** Mark U3 as paper-proved (§2), with Lean pending under A1.
- **C6.** In U4 and §2.2, record that Thm 11.3's `2·` contradicts L4174–4180 and L4142–4157. Do not cite it as an
  independent characteristic-2 obstruction.
- **C7.** Add to U4: the informal Theorems 1, 2, 4 omit `char ≠ 2`.
- **C8 (A0 only).** Round k's witness part depends on `c_M`, so the triangular order must put `c_M` before the
  sumcheck masks. The ZK error is `2/|F|` unless `α_k ∈ F∖{0,1}`.
- **C9 (freeze the read program).** State the exact non-adaptive read set (§3 above) as an explicit hypothesis of the
  proposed M08 claim. Any added read (OOD samples, extra openings, G reads outside S_i) requires re-running the leakage
  ledger.
- **C10 (Lemma 7.3 is a pattern, not an import).** Zook Lemma 7.3's simulator queries the input oracle `f[S]`
  (L2553). B0's W1 is a prover message whose answers must come from the pads, so A5 must be proved by the direct
  triangular argument of §5.5, not by citing Lemma 7.3.

## 7. Additional obligations and missing leakage

- No missing leakage in B0 as specified.
- New or sharpened obligations:
  - C1's read-union condition goes into A4 and A7.
  - C2's alignment goes into A4, C00 and F04.
  - The simulator should produce `QueryAnswers` by running the same Query tree on a virtual proof built from
    `Φ(ρ, Y)` (as in my model). This fixes M07's projection identity, including the Option pattern for repeated and
    unread positions.
  - Soundness: ε, λ, η must range over `F^×`, and γ's zero case must be accounted for (U5).

## 8. Verified versus unverified claims

**Verified:**

- all characteristic dependencies and line citations of PLAN §2.1–§2.2 and §2.5(a)–(c);
- E1, E2 and E3 reproduced deterministically; the E1 ranks match my symbolic rank `ℓzk`;
- the suffix-mask round formula, challenge-free bijection (any characteristic), inverse, decompression and final value
  (exact, k, D ≤ 5; hand proof for all k);
- A2 numerically;
- B0 completeness and the identities of A3 (`TU = π + λσ + λ²ab`; `R = εE(ab+c) + M(α)`;
  `⟨msg1,σ1⟩ + ⟨aux,σ2⟩ = µ`), 80/80 runs;
- B0 exact joint HVZK on the tested instance, 8 patterns;
- each stated B0 condition is load-bearing;
- source hashes and reported hypotheses (BCL22, CFS17, Libra, Aurora, Dia25); the Zook PDF provenance and
  extract identity;
- local Lean statements cited in PLAN §4 exist with the stated hypotheses: `highPadding_uniform` needs
  `q ≤ r`, injective and nonzero points; `affine_highPad_uniform` as in C2; `observe` takes no challenge; Mask
  theorems need `k > 0` and `CharP F 2`;
- the U6 answer.

**Not verified:**

- the Nov-16 Zook revision (U1). The worker reports eprint 403; at review time the Wayback CDX API was "Temporarily
  Offline". No bot check was bypassed.
- the Plonky3 p3-sumcheck corroboration (not fetched; the degree issue itself was verified from the text);
- RW24 statements;
- the absence claim "no source proves a small-mask char-2 ZK sumcheck" (no literature search done);
- B0 HVZK for general parameters, beyond the tested instance and the (sound) triangular argument; this is formal work
  under A6/A7/M08;
- all soundness/RBR error claims (U5, §5.7);
- local Lean modules not rebuilt here; axiom status relies on prior closure evidence.

## 9. Files and commands

All under `evidence/G02_review/`:

| File | Content | sha256 |
|---|---|---|
| `review_checks.py` | the independent checks | `64835894930b11fff6409eb921aebf020667ebf5511327e44c1279644028ac4a` |
| `review_checks.out` | its output (`SUMMARY: ALL EXPECTATIONS MET`) | `dd3d9aa6de47f2156d5f3527864b7b7488e56f9275a6218dff34d836d656f51a` |
| `review_checks.timing` | timings (stderr, about 22 s) | |
| `rerun/` | two runs of each worker script, identical to stored outputs | |

Commands, from any directory:

```
python3 -I evidence/G02_review/review_checks.py
python3 -I evidence/G02/checks/mask_checks.py
python3 -I evidence/G02/checks/b0_protocol_check.py
```

Python 3.13.2.
