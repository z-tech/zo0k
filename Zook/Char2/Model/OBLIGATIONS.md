# Zook.Char2 proof work: verified results and next obligations

Updated 2026-11-19. The remaining work is a list of mathematical constructions
and proofs, not a category of tasks declared impossible to do autonomously.
The full named `Zook.Char2.model` capstone is still open. This file distinguishes
proved components from the protocol that must compose them.

## Keep the two protocols distinct

* `rust/bizook` proves a committed field-vector linear claim, products and
  GF(2^16) membership. `Zook.Char2.Model.Rel` describes this backend relation.
* `Zook.Char2.Relation.Holds` and the existing `ComponentTargets` describe the
  separate packed Boolean-R1CS frontend. This remains the capstone relation.
* Their composition needs a randomized protocol reduction. A single randomly
  batched linear equation does not deterministically encode all R1CS rows;
  `Upstreaming.Lift` is not by itself that reduction.
* The ideal IOP uses fixed field-symbol oracles and explicit `Query.read`.
  Merkle and Fiat–Shamir are later compilation layers, not prerequisites for
  constructing the ideal oracle protocol.

## Newly proved, not just named targets

| Module | Checked mathematical result | Explicit boundary |
|---|---|---|
| `Upstreaming.NovelBasisDegree` | `deg W_j = 2^j`, normalized tensor `deg b_i = i`, message degree < m; characteristic-two additivity and butterfly shift | Normalizers `W_j(beta_j)` must be nonzero; the concrete GF128 construction is separate |
| `Upstreaming.NovelBasisFFT` | Recursive additive FFT equals the existing product-basis `encode`, with exact integer-address reindexing and zero extension for m <= 2^n; affine domain injectivity | Mathematical butterfly algorithm, not a proof of Rust machine instructions |
| `Upstreaming.InterleavedDistance` | Row minimum distance and unique decoding for arbitrary received words, without multiplying by the number of columns | This does not yet prove the protocol's random query test or folding proximity theorem |
| `CommitmentBoundary` | Perfect position binding forces injective commitments; GF128 messages of at least three cells cannot have only 256-bit roots under that interface | Computational collision resistance is a different property; no target is weakened |
| `SumcheckProtocol` | Executable quadratic-sumcheck prover/verifier; whole-loop and terminal completeness; exact top-bit index order and message lengths; two-stage completeness through zero padding and query-form absorption | The two-stage theorem states sampled-evaluation equalities explicitly; it does not assume a security conclusion or prove commitment consistency |
| `ChallengeSoundness` | Actual `IOPContract.prob` and `condProb` bounds for fresh challenges after arbitrary finite prior coins; handles empty conditioning events | Polynomial coefficients are functions of the prior prefix, never the fresh challenge |
| `ChallengeSoundness` frontend corollaries | Product/square error <= 2/(card F - 1), power-batch error <= (n-1)/(card F - 1), with arbitrary malicious auxiliaries | These match the separate frontend's nonzero challenge space |
| `ChallengeSoundness` backend corollaries | Affine product error <= 1/card F, including conditional bad-prefix probability and challenge-dependent responses | Full-field t, including zero, matches `rust/bizook`; aggregation/commitment composition still required |
| `PadPrivacy` | Uniform image of a surjective additive map; joint-view event-distribution equality, including query maps chosen from the already-masked vector and shifts depending on the same pad coins | Does not yet construct the entire adaptive transcript simulator |
| `Upstreaming.NovelBasisRank`, `NovelBasisPad` | Prefix evaluation surjectivity; the actual aligned high-pad factorization; nonvanishing on the shifted binary domain | Nonzero normalizers and the explicit dimension bounds remain hypotheses |
| `NovelPadPrivacy` | Exact event-distribution uniformity for actual novel-basis high pads, including the native affine-domain specialization | Normalizers and size bounds remain explicit; the following module handles repeated queries |
| `NovelPadQueries` | Source-independent joint answer distribution for raw queries with replacement; native affine specialization, without assuming an injective raw tuple | Correctly retains equality/correlation between repeated answers; full transcript composition remains separate |

The original relation, membership, product, fold, mask and budget modules remain
available. The earlier 41 `Zook.Char2.Proofs` component targets remain proved.
All model modules are now imported by the default `Zook.Char2` build; the new
protocol-neutral code modules are imported by `Upstreaming`.

## Corrected transcript shape

The old backend skeleton omitted both the zeta challenge phase and the terminal
vector's following query challenge. `Transcript` and `IOPShape` now include them:
for 3 first-stage and 4 second-stage folds there are 13 ideal prover rounds.
The empty prover barrier separates first-oracle query indices from fresh zeta;
Merkle authentication data is excluded at the ideal-oracle layer.

The backend's query tuples permit repetitions, exactly as independent Rust
`tr.index` calls do. The full-field challenges include zero. The challenge types
are finite and nonempty for nonempty fields and positive domain sizes, and
out-of-range rounds carry a trivial challenge. `ShapeTests` guards these facts.
These are schedule/type corrections, not a claim that the final Query tree is
already built.

## Commitment boundary is now an explicit theorem

`CodeCommit.commit_injective` and `message_card_le_commitment` expose why the
old promise to instantiate perfect binding with a SHA-256 root was untenable.
`impossible_gf128_root256` proves the contradiction for three or more GF128
message cells and a 256-bit root type. This does not invalidate Merkle collision
resistance; it requires stating the computational compiler separately. The
existing interface was not silently weakened, and no SHA-256 binding axiom was
introduced to get the capstone to compile.

## Concrete remaining construction order

1. Instantiate the characteristic-two field and polynomial basis used by Rust,
   including irreducibility, normalizer nonvanishing and coefficient convention.
   The generic degree and FFT proofs can then be specialized.
2. Instantiate the now-proved novel-basis pad rank and distribution results
   in the actual transcript. Preserve repeated/shared positions, the full-vector
   mask, both code commitments, final messages and every dependence between them.
3. Build the honest extended witness, all backend messages and actual verifier
   Query program, preserving the corrected order and field-cell accounting.
   Use `SumcheckProtocol.twoStage_complete` for its folding segment.
4. Discharge codeword-consistency/query-test soundness, then construct the
   shared contract's full round-by-round state function and extractor.
   Apply the conditional fresh-challenge theorems at the corresponding moves.
5. Construct and prove the entire ideal-IOP simulator, not just its marginals.
6. Prove the Boolean-frontend/backend reduction, full query bounds and the
   calibrated budgets, then assemble the unchanged named capstone target.
7. Treat deployed Merkle, Fiat–Shamir/QROM, Rust bytes and machine operations,
   randomness lifecycle and application/ML-DSA statements as separate layers.

No complete security theorem follows merely from these modules building. The
remaining list identifies what to implement next without declaring it off limits.

## Reproduce and inspect

Run `lake build` from the repository root. The new files are imported by its
default targets. Then run:

```sh
lake env lean evidence/bizook-formal-2026-11-19/AxiomAudit.lean
```

The audit prints the proof dependencies of the main results, including the
conditional probability bound, padded FFT identity, interleaved unique decoding,
actual high-pad privacy with repeated queries, and commitment obstruction.
The corresponding build/audit logs and source hashes are saved alongside it.
