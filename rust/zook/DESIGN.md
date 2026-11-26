# Native-q backend: masked zo0k opening

This crate is the zo0k backend from `../../zook_native/backend` with four
changes: a fast field, a fast encoder, a masked-vector opening on top of
zo0k's standard (non-ZK) mode, and a direct final step. The masking layer and
the direct final step are new constructions without a published proof. This
note states what they do and what the argument rests on.

## Why not zo0k's built-in zero-knowledge mode

The backend's analysis of its ZK mode bounds each sumcheck step by
`L·((2/3)·L⁴·ρ + 1)·n / |F|` with the Johnson list size `L = 1/(2η√ρ)`. With
the canonical slack `η = √ρ/20` and the 138-bit field `F_q[X]/(X⁶−7)` this caps
near 97 bits at the credential size, which is why the earlier build was
configured for 80. A target-driven slack (`johnson_for_target`, kept in
`params/regime.rs` behind a per-thread switch that this bridge leaves off)
reaches 110 bits, but the proof grows to 290–380 KB for this domain alone: the
ZK mode reveals a blinded copy of every mask coefficient, and there are
`columns × queries` of them per round.

The standard mode in the unique-decoding regime validates at 110 bits with the
backend's own checks and no proof of work. It needs zero knowledge from
elsewhere, which the masking layer provides.

## Commitment

The frontend witness is `n = 41,312` cells of `F_q⁶`, plus two auxiliary cells
per product triple. Each cell is six base-field coordinates.

- The committed vector has two halves of `N = 2¹⁸` base-field elements:
  the witness half `w` and a uniformly random mask half `r`.
- With first fold 6 the commitment is an interleaved Reed–Solomon code of
  64 columns, each a polynomial of 8,192 coefficients: columns 0–31 hold `w`,
  columns 32–63 hold `r`.
- The top `pad = queries + 2 + 4 = 167` coefficients of every witness column
  are fresh random elements; witness coordinates fill the rest in order.
- One Merkle tree over 33,792 rows (rate 0.2424), 161 queries.

## Opening

1. The prover binds the public claim, receives `t`, and reveals
   `z_j = r_j + t·a_j` for each product `a_j·b_j = c_j` (auxiliary cells
   `r_j` and `r_j·b_j` are committed with the witness).
2. Challenges `β, η, ξ` batch the original linear claim, the product relations
   `r_j + t·a_j = z_j` and `r_j·b_j + t·c_j − z_j·b_j = 0`, and the subfield
   relations (coordinates 1–5 of designated cells are zero) into one form `ā`
   on the witness half with target `b̄`.
3. Challenges `τ` give public coefficients on four dedicated rows of every
   mask column. The prover sends `c_r = ⟨ā + τ, r⟩`.
4. Challenge `λ`. The claim on the committed pair is
   `⟨(λ·ā ‖ ā + τ), (w ‖ r)⟩ = λ·b̄ + c_r`.
5. zo0k's standard-mode protocol proves that claim: a 6-variable sumcheck
   whose first variable selects between the halves, 161 row queries, then one
   more round (3 variables, 8 columns of 1,024, 8,192 rows, 133 queries).
6. Direct final step: the last folded vector (1,024 elements) is sent in the
   clear. The verifier checks every opened row of the previous commitment
   against it and finishes with a 10-variable sumcheck on the public vector.

Soundness of step 4: `c_r` and `ā + τ` are fixed before `λ`, so a false
`⟨ā, w⟩ ≠ b̄` survives for at most one `λ` (error `1/|F|`).

## Zero knowledge (honest verifier, Fiat–Shamir)

Let `g` be the challenge of the first sumcheck variable. After it the protocol
works on `u = (1−g)·w + g·r`, column by column.

1. **Opened rows.** Each query reveals one symbol of every column. For a
   witness column the 163 pad coefficients below the top four map onto any
   161 symbols (a Vandermonde system at distinct nonzero points), so the
   opened witness symbols are uniform and independent of `w`, whatever the top
   four coefficients are. The mask symbols are then determined by `u`.
2. **First sumcheck message.** Its coefficients are functions of `b̄`, `c_r`,
   `λ`, `⟨τ, r⟩` and `⟨τ, w⟩` on the dedicated rows. The last term involves
   only the top four pad coefficients of each witness column.
3. **Everything after the six folds.** Let `γ` be the five column challenges.
   The folded vector is `(1−g)·W + g·R` with `R = Σ_c eq(γ, c)·r_c`. The mask
   columns are base-field vectors, so `R` is uniform over `F⁸¹⁹²` exactly when
   the 32 values `eq(γ, c)` span `F` over `F_q`. They are multilinear monomials
   in five independent challenges; they fail to span with probability about
   `q⁻⁸` (my estimate by counting hyperplanes, not a written proof). All later
   messages, including the cleartext final vector, are functions of that
   folded vector.
4. **Sumcheck messages for the five column variables.** These are linear
   functionals of `r` beyond the folded vector. They are jointly uniform when
   a rank condition on public coefficients holds. The dedicated mask rows
   exist to make that condition depend on fresh random `τ` rather than on the
   structure of the frontend's form. **I have not written this proof out**; it
   is the weakest link of the argument and should be reviewed.
5. Merkle leaves are unsalted. Every unopened leaf contains mask symbols with
   at least 23 bits each of conditional entropy in 32 columns, so leaf hashes
   are hiding in the random-oracle model.

The mask and pads are single-use: a handle opens once.

## Parameters and what the backend certifies

`Config::derive` and `validate` pass for target 110, unique decoding, proof of
work forbidden:

| Step | Analytic bits reported by the backend |
|---|---:|
| Round 0 sumcheck (6 variables) | 122.9 |
| Round 0 code switch (161 queries, rate 0.2424) | 110.6 |
| Round 1 sumcheck (3 variables) | 125.0 |
| Round 1 queries (133 queries, rate 1/8) | 110.4 |
| Final sumcheck (10 variables) | 125.0 |

Adding all five error terms gives about 2⁻¹⁰⁹·⁵. The 110-bit figure is the
round-by-round target, the same convention the backend uses for its own
configurations. Setting `ZQ_SEC=111` raises the query counts to 163 and 135
and the sum to about 2⁻¹¹⁰·³ for roughly 1.5 KB (computed, not measured).

The direct final step is not covered by the backend's derivation. It removes
the last target commitment and its base-case opening. Its error is the query
term already counted for round 1: the fold of the committed word agrees with a
unique codeword on at least a `1−δ` fraction, a different cleartext vector
disagrees with that codeword on at least `1−ρ`, so each query catches a wrong
vector with probability at least `δ`.

## Implementation changes for speed

| Change | Effect |
|---|---|
| `Q6` as six 23-bit coefficients with lazy schoolbook multiplication (`mldsa_q6.rs`) | multiplication about 25 ns → 6 ns |
| Row-wise 32-bit encoder with Shoup twiddles on base-field domains, `Q6` codewords coordinate-wise (`mldsa_ntt.rs`) | witness encoding about 67 ms → 7 ms |
| Query accumulation with base-field powers and unreduced sums | about 140 ms → 4 ms |
| Unreduced inner products in the sumcheck | sumcheck products about 3× faster |
| Lazy public form, no dense copies in the prover | about 15 ms saved |

Environment overrides for experiments: `ZQ_SEC`, `ZQ_FOLD0`, `ZQ_FOLD`,
`ZQ_RATE0`, `ZQ_RATEMAX`, `ZQ_BASE`, `ZQ_DIRECT`. Defaults are the measured
configuration. The layout, pad length, mask rows, security level, base-case
size and the direct-final flag are all bound into the transcript's session.
The early-stop and direct-final options are per-thread and are set at every
bridge entry point, so other users of the crate keep the stock protocol.

## Tests

`cargo test --release --no-default-features --lib`: 268 pass, 29 ignored (the
ignored ones are upstream's). The eight tests specific to this bridge cover
the field against schoolbook arithmetic, the encoder against Horner
evaluation on every domain shape, a real proof, verifier rejection of a false
product and of a non-subfield cell generated with prover checks bypassed, the
full-size configuration, and the C interface including one-use handles.

## Not done

- No written proof for items 3 and 4 of the zero-knowledge argument.
- Secrets are not wiped and the arithmetic is not constant time.
- The verifier still evaluates the public form over all 2¹⁹ positions (16 ms).
