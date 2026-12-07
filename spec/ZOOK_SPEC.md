# Zook: field-generic protocol specification

Version 0.2, 2026-12-07. Status: **accepted**. The owner approved draft 0.1 on 2026-12-07 and
delegated the open decisions; they are recorded as **DECIDED** in §10.

This document defines one Zook protocol over any finite field. The characteristic-2 backend
(BLAKE3 challenge), the P-256 backend (ECDSA) and the Lean proof must all implement exactly this
protocol. A backend may differ only in its *profile* (§9): field, code domains, sizes, hash and
query counts. A profile cannot change the protocol steps, the masks or the security accounting.

Primary source: Zook paper, ePrint 2026/391, revision 2026-11-16. Section and theorem numbers below
refer to it. Where this spec deviates from the paper, it says so.

## 1. Layers

Zook has two layers.

- **Core.** A zero-knowledge proof that a committed vector satisfies a batch of linear claims.
  This is the paper's committed sumcheck relation (Def 5.7) proved by Construction 11.1. The core
  is the same for every field and every application.
- **Front end.** It reduces an application relation (R1CS, CCS, packed Boolean R1CS) to linear
  claims on the committed vector. The front end must satisfy the contract in §7. Front ends are
  allowed to differ between applications; the core is not.

## 2. Fields and challenges

- **F** is the message field: witness entries, codewords and Merkle leaves are over F.
- **E** is the challenge field, with F ⊆ E. Every verifier challenge is drawn uniformly from E,
  or from E minus a stated finite set (§3.4). E = F is allowed; the P-256 profile uses it. The
  characteristic-2 profile has F = E = GF(2^128). Its Boolean statement is embedded through the
  front end, not through the core.
- No characteristic is assumed anywhere in the core. Every formula below is written with
  subtraction. In characteristic 2 subtraction equals addition, and the formulas reduce to the
  current characteristic-2 implementation's.
- The only algebraic requirement is that differences of distinct challenges are invertible.
  This holds in any field (the paper's strong sampling sets, Def 3.8).

## 3. Core protocol

### 3.1 Code

- **Code.** Each level i uses an interleaved Reed–Solomon code with 2^{k_i} rows, message length
  K_i, an evaluation set L_i ⊆ F and a basis B_i.
- **Evaluation set.** L_i is any injective list of n_i points in F. No subgroup, subspace,
  power-of-two size or relation between levels is required. Folding acts on rows, not on the
  domain (paper §3.3.2).
- **Basis.** B_i must be degree-triangular: element j has degree exactly j. The monomial basis
  and the additive novel basis are both allowed. The basis is part of the profile.
- **Encoding of a row.** The paper's layout (§11) is: seed in the lowest coefficients, then the
  2 mask coefficients, then the message. A profile may place the seed block elsewhere only if it
  proves the PAD law (§5.2) for that placement.

### 3.2 Commitment and transcript

- **Commitment.** A codeword is committed by a Merkle tree whose leaves are rows of the
  interleaved codeword (all 2^{k_i} values at one point). Leaf and node hashing are part of the
  profile.
- **Transcript.** The Fiat–Shamir transcript starts with a domain separator. The separator binds:
  - the full serialized profile;
  - the front-end description (circuit digest);
  - **every public input of the statement**.

  Today the characteristic-2 backend binds no instance public input. It must, before any claim
  is made about a statement.

### 3.3 Rounds (per level i = 1..n)

1. **Mask sum.** The prover sends μ̃_i = Σ_{b ∈ {0,1}^{k_i}} U_i(b) (§4.1). This is the
   paper's step and is required in every characteristic. Masks are never designed to sum to zero.
2. **Batching challenge.** The verifier sends ε_i ∈ E \ {0}.
3. **Sumcheck, k_i rounds**, on H_i = U_i + ε_i · ⟨claim forms, folded vector⟩. The round
   polynomial h has degree ≤ d. The prover sends every coefficient except c_1. The verifier sets
   c_1 = run − 2·c_0 − Σ_{τ≥2} c_τ (the paper's check h(0) + h(1) = run, solved for c_1). The
   verifier then draws the challenge γ_ij ∈ E.
4. **Code switch** (i < n).
   - The prover commits level i+1.
   - If the level's regime is list decoding (§6), the verifier sends t_ood,i ≥ 1 out-of-domain
     points z ∈ E \ L_{i+1}. The prover answers, and the OOD pad of §4.3 masks each answer.
     Under unique decoding, t_ood,i = 0.
   - The verifier sends t_i query indices into L_i, drawn uniformly with replacement.
   - The verifier sends one batching challenge.
   - The prover opens the queried rows. Folded values, OOD answers and the running claim are
     batched with powers of that challenge (paper eq. 11).
5. **Base case** (i = n), paper Construction 7.2.
   - The prover has committed a fresh blinder codeword g (§4.4).
   - It sends μ⋆, the claim value of g's message.
   - The verifier sends γ⋆ ∈ E.
   - The prover reveals the message of g + γ⋆ · (folded level-n codeword).
   - The verifier checks the claim identity on the revealed vector, and checks consistency at t_n
     uniform points of L_n against the openings of g and level n.

### 3.4 Excluded challenge values

A profile lists every challenge drawn from a restricted set, together with the reason. These
exclusions are required:

| Challenge | Excluded values | Reason |
|---|---|---|
| ε (claim batching) | 0 | a zero challenge removes the claim |
| last front-end sumcheck challenge | {0, 1} | keeps the front-end masks invertible (§7) |
| OOD points | L_{i+1} | needed for the OOD bound as stated in the paper |

The P-256 backend currently samples OOD points from all of F while using the bound for E \ L.
It must either sample outside L or use the bound for all of E.

## 4. Masks (zero knowledge)

All mask randomness is sampled before the first challenge it hides. The protocol has exactly
the following masks.

### 4.1 Sumcheck masks

- **Form.** The paper's suffix-product mask U^σ (Def 6.1), with masking degree d_s = 3. The mask
  takes 2(k_i + 1) coefficients per level.
- **Storage.** The mask coefficients live in the spare (mask) coordinates of each row of level
  i's codeword (§3.1). No separate oracle holds them.
- **Why this form.** It hides the round messages in every characteristic (Lemma 6.2). It replaces
  the characteristic-2 backend's zero-sum cubic masks and the P-256 backend's separate sparse
  quadratic mask column.

### 4.2 Codeword seeds

- **Size.** Every committed row gets a seed of r_i ≥ t_i + t_ood,i uniform coefficients, where
  t_i is the number of queries the level receives.
- **Purpose.** With this seed, opened rows and OOD answers are jointly uniform (paper Lemma 3.29;
  Lemma 9.4 for OOD). This replaces the characteristic-2 backend's high-block pads and the P-256
  backend's prefix masks. Both are already seeds; they differ only in placement.

### 4.3 Code-switch carry

- **Carry.** At each switch, the old seed and folded mask are re-encoded inside the next level's
  message as its auxiliary block (paper §2.6).
- **OOD pad.** Each OOD answer is masked by a fresh pad of r_ood,i ≥ t_ood,i uniform elements,
  combined with a nonzero challenge β (paper §11).

### 4.4 Base-case blinder

- **Form.** g is a fresh, uniform codeword of the last level, with message, mask and seed all
  uniform.
- **Storage.** See §10.1: the paper's layout, or a separate mask tree declared in the profile.

### 4.5 Front-end masks

These are defined by the front end (§7), not by the core.

## 5. Laws a backend must satisfy

These are the properties the Lean proof uses. A profile is valid only if each one holds for its
code and basis.

1. **Inj.** Encoding is injective.
2. **PAD.** For every set of at most r_i opened points, the seed block maps onto the opened values
   (so opened values are uniform). For the monomial basis with the seed in the lowest
   coefficients this is a Vandermonde argument, valid over any injective L. For the novel basis
   with a high-block seed it is the existing characteristic-2 lemma.
3. **U and CA.** Unique-decoding distance and correlated agreement at the chosen proximity. Both
   follow from Inj and RS distance over any injective L (Lean C02, C03).
4. **DC.** A decoder that is complete for the chosen radius. Berlekamp–Welch on any injective L
   suffices (Lean C07).

## 6. Queries and decoding regime

- **Regime.** Each level picks unique decoding or list decoding (Johnson regime) in the profile.
  - Unique decoding: δ_i = ⌊(n_i − K_i)/2⌋ / n_i, and t_ood,i = 0.
  - List decoding: 1 − δ_i = √ρ_i + η_i, with list size Λ ≤ 1/(2η_i √ρ_i) (paper §4; Johnson
    bound), and t_ood,i ≥ 1.
- **Query count.** t_i = ⌈(λ_q − g_i) / −log2(1 − δ_i)⌉, where λ_q is the query-term target and
  g_i the grinding bits at that query round. Query indices are drawn with replacement.
- **Rates.** ρ_i is computed from the actual n_i, after any rounding of the domain size.

## 7. Front-end contract

A front end supplies:

1. **Reduction.** A reduction from its relation to linear claims on the committed vector, with
   its own round-by-round knowledge-soundness error terms. These enter the ledger of §8.
2. **HVZK simulator.** A simulator for its messages, given the masks it commits as part of the
   core's level-0 message. Its masks must be sampled before its first challenge.
3. **Public-input binding.** Its public inputs are bound into the transcript (§3.2).

The general R1CS/CCS front end is the paper's Construction 12.3, extended to degree-d products:

- inner masks η_h = a_h · X_last(X_last − 1);
- outer mask ξ (one univariate per variable);
- last challenge ∉ {0, 1};
- the prover sends the masked evaluations and the outer-mask evaluations.

The P-256 backend's CCS reduction already has this shape.

The packed Boolean front end of the characteristic-2 backend (AG skip round, product gadget,
lincheck, trace link) is a characteristic-2 front end. It is allowed under this spec once it
meets the contract, with its own RBR and HVZK lemmas. Today those lemmas are unproved
(PQ N1–N12, M6).

## 8. Security accounting

Every backend emits the same ledger.

- **Rows.** One row per protocol step: the front-end rounds, each sumcheck round, each code
  switch (OOD term, query term, batching term), the base case and mask binding. Each row gives the
  formula and its value in bits. Formulas are the paper's (Thm 6.3, Lemma 9.11, Lemma 7.4,
  Thm 12.2) with |E| as the field size.
- **Composition.** The proof's soundness is reported as the **sum** of all rows (union bound).
  The minimum per-step value is reported next to it, but is not the headline number.
- **Grinding.** Proof-of-work bits are credited only to the query term of the round they precede.
  No credit is taken in zero-knowledge mode unless the profile says so explicitly.
- **Assumptions.** Each row names its assumption:
  - proved;
  - proved in the paper only below δ(C)/3 (generic MCA);
  - Johnson-regime MCA [BCHKS25];
  - ideal hash or random oracle.

Today neither backend's ledger includes everything:

- The P-256 ledger omits the CCS front end and the claim batching.
- The characteristic-2 ledger sums its terms but rests on unproved front-end lemmas.

## 9. Profiles

A profile fixes:

- F, E;
- the number of levels n, fold sizes k_i, message lengths K_i;
- evaluation sets L_i and bases B_i;
- regimes, query counts t_i, OOD counts t_ood,i and seed sizes r_i;
- grinding bits;
- leaf and node hash, and salts (salted leaves, or t + 1 seeds unsalted as in paper Appendix B);
- the front end.

The profile is serialized into the transcript (§3.2).

| | Characteristic 2 (BLAKE3) | P-256 (ECDSA) |
|---|---|---|
| F = E | GF(2^128) | P-256 base field |
| Evaluation sets | additive: subspace cosets; level 0 is 9/16 of a subspace | real parts of a circle subgroup in F[i] |
| Basis | novel basis | monomial |
| Regime | unique decoding, all levels | list decoding (Johnson), 1 level |
| Hash | keyed BLAKE3, 28-byte nodes, salted | SHA-256, unsalted |
| Front end | packed Boolean R1CS (char-2 only) | degree-4 CCS (Construction 12.3 form) |

## 10. Divergences to resolve

Each backend's current behaviour against this spec. "Change" means the backend must change;
"profile" means the difference is allowed.

| Item | Characteristic-2 backend | P-256 backend | Lean model |
|---|---|---|---|
| Round decoding (§3.3) | char-2 form of the same rule; no change | same rule; no change | uses `run + c2 + c3`; **change** to the generic codec |
| Mask sum sent (§3.3.1) | zero-sum masks, no sum sent; **change**: send μ̃ (one field element per level) | sends the mask sum; no change | sends μ̃ per level, batched with ε (done 2026-12-07) |
| Sumcheck mask form (§4.1) | zero-sum cubic masks in carried rows; **change** | sparse quadratic in the joint column; **change** | suffix-product masks; partly aligned |
| Seeds (§4.2) | high-block pads; profile, needs PAD lemma | prefix masks; profile | high-block pads (novel basis) |
| OOD (§3.3.4) | none (unique decoding); profile | t_ood = 1, sampled from all of F; **change** sampling or bound | none (unique decoding) |
| Base-case blinder (§4.4) | merged lanes G_a, G2; see §10.1 | separate blinder tree H; see §10.1 | paper form |
| Level-0 domain | 9/16 linear union, not a power of two; allowed once Lean is generic over L | allowed | **change**: generic evaluation set (§5) |
| Public inputs bound (§3.2) | not bound; **change** | bound | n/a |
| Ledger (§8) | sum of terms; **change**: list assumptions per row | per-step minimum; **change**: add front end and batching rows, report the sum | budget generic in card F |
| Non-ZK variants | revealed-claim variant | — | not covered; outside this spec |

### 10.1 DECIDED: where non-row masks are committed

There are three layouts in use for the base-case blinder and the masks that are not seeds:

- **Paper:** inside the level messages (auxiliary blocks) plus a fresh codeword g.
- **Characteristic-2 backend:** as extra lanes of existing trees.
- **P-256 backend:** in a separate joint-mask tree with its own code. Today's single-thread win
  came from encoding that tree at rate 1/4.

**Decision (2026-12-07):** a separate mask tree is a profile option, with its own code and query
count, accounted for in the ledger. The Lean model proves the paper's layout first, then the
separate-tree layout as an equivalent instance. Forcing every backend into the paper's layout was
rejected because it would cost the P-256 backend its rate-1/4 gain.

### 10.2 DECIDED: the characteristic-2 front end

The packed Boolean front end is what makes the BLAKE3 prover competitive with Flock. It is
characteristic-2 only, and its soundness and zero-knowledge lemmas are unproved.

**Decision (2026-12-07):** it stays as a front end under §7 and is proved separately. A generic
R1CS front end over GF(2^128) is a correctness fallback, not a performance option.

## 11. Lean work plan

From the dependency audit of 2026-12-07. About 60 declarations need real changes, plus about 200
mechanical binder edits across about 40 files.

0. Fix the z-lean pin: the manifest names `86d6eb2`; the working checkout is `c5f0499`. Rebuild.
1. **Signs.** Write every round check with the generic codec, `run − 2c0 − Σ_{τ≥2} c_τ`
   (`RoundCodec.decode`), and fix the folds and gadgets to use subtraction:
   - `frontStep`, `foldStep`, `foldOnce`, z-lean `foldN`;
   - `eL1`–`eL3`, `PhiLam`, `muBatch`, `Qfront`.

   Most proofs become `ring`.
2. **Masks.** Replace the zero-sum law SM1 with the sent mask sum (§3.3.1). Recompute the
   observation formulas with their powers of 2. Uniformity (M04, M05) carries over.
3. **Remove `[CharP F 2]`** from `Params`, `GenericTargets`, `H00` and every declaration that
   only carries the binder.
4. **Code layer.** Introduce RS parameters over an arbitrary injective evaluation set with a
   degree-triangular basis, producing C01's `Evaluation`. Prove PAD for the monomial basis with
   a low seed block. Keep the additive novel-basis RS as the characteristic-2 producer.
5. **Corollaries.** Replace `card F = 2^e` with size bounds. Keep the GF(2^128) corollary and add
   one for a prime field (P-256).

Steps 1, 3 and 4 are independent. Step 2 follows the decision in §3.3.1.

### 11.1 Status (2026-12-07)

Steps 0–3 are done; steps 4–5 are open. The full build passes, and the capstone uses only Lean's
standard axioms.

- **Signs (step 1).** Done as planned. z-lean's `foldN` (`IOPKnowledge.Folding`) now uses the
  generic form `g c + θ(g (c+half) − g c)` (z-lean PR #37), and Zook uses it directly.
- **Masks (step 2): done as in §3.3.1.** Each level begins with a mask-sum round: the prover
  sends μ̃_s, the verifier draws ε_s (from all of F, not E \ {0}; the error is the same 1/|F|),
  and the level claim becomes μ̃_s + ε_s·run.
  - The stage mask is the zero-sum round polynomials (compressed-message form, `maskBasis`) plus
    μ̃_s·X_1⋯X_μ, so it sums to μ̃_s over the cube in every characteristic. Its coefficients,
    μ̃_s included, are cells of W2, which grows by one cell per level.
  - The new round's soundness error is 1/|F|: under unique decoding, two values of ε cannot both
    make a false claim true (`R00.batch_unique`, `I06.step_stageSum`).
  - The SM-R profiles were recomputed for the larger W2 (smaller W2 radius). The W2 parameters
    changed at every exhibited size, e.g. κ2 = t2 = 132 at 2^24; all sizes still meet 2^-100.
  - The front-end mask keeps its sent sum, as before.
- **`[CharP F 2]` removed (step 3)** from every protocol file. The generic capstone
  `H00.certify` (any field, any code meeting `CodeHyps`, `C07.DC` and the budget) has no
  characteristic premise, and it elaborates at `ZMod 7`.
- **Still characteristic 2:** only the binary additive Reed–Solomon instance (`C00`, `C01`,
  `C07`, `C08`, the `F04` normalizers, `V04`, `V04All`, the RS sections of `C02`, `C03` and
  `S06`, and `H00.rs`). A prime-field corollary needs step 4: an RS code over a general
  evaluation set that meets `CodeHyps`.

## 12. Order of work

1. Done 2026-12-07: §10.1 and §10.2 decided, §3.3.1 (send the mask sum) accepted.
2. Lean steps 0–5; the theorem becomes "Zook over any finite field".
3. Change the P-256 backend: OOD sampling, ledger, and moving it into this repository as a crate.
4. Change the characteristic-2 backend: mask sum, mask form, public-input binding, ledger. Then
   re-measure against Flock, since these changes cost prover time.
5. Conformance tests: one shared test-vector format (statement, profile, transcript, proof). Each
   backend must reproduce the vectors for its own profile.
