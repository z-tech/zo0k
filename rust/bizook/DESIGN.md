# bizook3: masked-vector opening over GF(2^128)

**Status.** This is a new construction written for this project. It has no
published security proof and has not been reviewed outside this repository.
The zero-knowledge and soundness sections below state the argument and the
error terms the parameters are tuned to; they are a proof sketch, not a
theorem. The code is an experimental single-threaded kernel, not hardened
against side channels, and it does not wipe secrets from memory.

## What it proves

A prover commits to a vector `w` of `n` elements of K = GF(2^128) (16 bytes,
little-endian, polynomial basis modulo x^128+x^7+x^2+x+1). Later, for a public
form `a` in K^n and target `b`, it proves in zero knowledge that

- `<a, w> = b`,
- `w[left] * w[right] = w[output]` for every public triple, and
- `w[m]` lies in GF(2^16) for every public member index `m`.

The triples and members must be known at commitment time. The commitment is
opened once; a second opening is refused.

## Code

Domain of size D = 2^d: `x_i = 2^64 + i`, with the integer `i` read as a field
element. Let `beta_j = x^j` (the element with only bit j set).

    W_0(X) = X,   W_{j+1}(X) = W_j(X) * (W_j(X) + W_j(beta_j)),
    What_j = W_j / W_j(beta_j),   b_i(X) = product of What_j(X) over set bits j of i.

`b_i` has degree `i`, so a coefficient vector of length `m` in this basis is a
polynomial of degree below `m`, and the code is the Reed-Solomon code of that
degree bound on the domain. The basis does not depend on `d`. Encoding is the
LCH14 additive transform: at level `j`, for the block starting at `s`,
`a' = a + What_j(x_s) * b`, `b' = a' + b`. `What_j` is linear over GF(2), so
the constants come from `What_j(2^64)` and `What_j(beta_b)`. Levels above the
smallest power of two that holds all coefficients only copy. `b_i(x)` at an
arbitrary point is a tensor product, computed in `len` multiplications; a
weighted sum of such vectors over many domain points is computed by running
the transform's transpose on the sparse weight vector.

A matrix commitment is a Merkle tree over rows. Leaf `i` is
`SHA256("bz3-leaf" || tree || log2 D || columns || i || all column values at x_i)`,
with no salt; inner nodes are `SHA256("bz3-node" || left || right)`. An opening
carries the 2^7 nodes of level 7 once per tree and, per query, the row and
the siblings below that level.

## Layout

Extended witness `W`, of length `8 * L0`:

    w (n)  |  15 chain cells per member  |  (rho_k, pi_k) per triple with left != right  |  (rho, sigma)  |  zeros

- chain cells of member `x`: `s_1 = x^2, ..., s_15 = s_14^2`;
- `rho_k` random, `pi_k = rho_k * W[right_k]`;
- `rho` random, `sigma = rho^2`.

`L0` is the smallest multiple of 256 with `8 * L0 >= n + 15 * members + 2 * general + 2`.
Witness column `c` (0..8) has coefficients `W[c*L0 .. (c+1)*L0]` followed by
`P0` fresh random coefficients. Eight mask columns `r_c` each have `L0 + P0`
uniformly random coefficients. All 16 columns are encoded on a domain of size
`D0 = 2^ceil(log2(4 * (L0 + 256)))` and committed in one row tree.

Query counts, with `rate = coefficients per column / D`:

    t = ceil(SEC / -log2((1 + rate) / 2)) + 1,       SEC = 110 (BZ3_SEC overrides)
    P0 = t(computed with a 256-coefficient pad) + 8,  t0 = t(L0 + P0, D0)
    L1 = ceil((L0 + P0) / 16),  D1 = 2^ceil(log2(8 * L1)),  t1 = t(L1, D1)

Full-size credential shape (n = 80,724; 138 triples, 120 of them squarings; 64 members):

| Quantity | Value |
|---|---:|
| cells used / committed | 81,722 / 81,920 |
| L0, P0, coefficients per column | 10,240, 150, 10,390 |
| D0, rate, t0 | 65,536, 0.15854, 141 |
| L1, D1, rate, t1 | 650, 8,192, 0.07935, 125 |
| batched squarings | 1,144 (120 + 16 per member) |
| batched linear relations | 39 |

## Opening protocol and transcript order

Fiat-Shamir state: a 32-byte SHA-256 chain. `absorb(label, data)` replaces the
state by `SHA256(state || len || label || len || data)`; a challenge is the
first 16 bytes (or a masked 8 bytes for an index) of
`SHA256(state || "challenge" || len || label || index)`. The initial state binds
the version, SEC, `n`, every layout number, the triples, the members, the
commitment root, SHA-256 of the form, the target and the caller's context.

| Step | Prover sends | Then the verifier derives |
|---|---|---|
| 1 | | `t`; one `mu_j` per squaring |
| 2 | `z_sq = rho + t * sum_j mu_j W[in_j]`; `z_k = rho_k + t * W[left_k]` | `eta_i`, one per relation |
| 3 | `c_r = <abar, r>` | `lambda` |
| 4 | stage-0 sumcheck, 3 rounds of `(c0, c2)` | `gamma_1..3`, one after each round |
| 5 | root of the stage-1 tree | `t0` row indices |
| 6 | level-7 nodes of tree 0; `t0` rows with paths | `zeta_q`, one per query |
| 7 | stage-1 sumcheck, 4 rounds of `(c0, c2)` | `gamma'_1..4` |
| 8 | folded vector `v2` (L1 elements) | `t1` row indices |
| 9 | level-7 nodes of tree 1; `t1` rows with paths | |

Squarings are the triples with `left == right` plus, per member `x`, the 16
pairs `(x, s_1), (s_1, s_2), ..., (s_15, x)`.

**Relations on W** (step 2), batched with the independent `eta_i` into one form
`abar` and target `bbar`:

    R0   <a, W> = b
    R1   W[rho]   + t   * sum_j mu_j   W[in_j]  = z_sq
    R2   W[sigma] + t^2 * sum_j mu_j^2 W[out_j] = z_sq^2
    R3_k W[rho_k] + t * W[left_k]               = z_k
    R4_k W[pi_k]  + t * W[output_k] + z_k * W[right_k] = 0

**Mask** (step 3). `u = r + lambda * W` as 8 columns of `L0 + P0` coefficients,
pads included. The claim becomes `<abar, u> = c_r + lambda * bbar`, with `abar`
zero on pad positions.

**Stage 0** (steps 4-6). Sumcheck over the three column-index bits, top bit
first. Each round sends `c0 = h(0)` and the leading coefficient `c2`; the
middle coefficient is `running + c2` (characteristic two), and after challenge
`g` the vector and the kernel are folded as `v_lo + g * (v_lo + v_hi)`. The
folded vector `v1` (length `L0 + P0`) is laid out as 16 columns of `L1`
coefficients, encoded on `D1` points and committed, with no pads. For each
queried row of tree 0 the verifier forms

    z_q = sum_c eq(gamma)_c * (r_c(x_q) + lambda * W_c(x_q))

and adds `zeta_q * (b_0(x_q), ..., b_{L0+P0-1}(x_q))` to the kernel and
`zeta_q * z_q` to the running claim. No out-of-domain sample is used: the
parameters are in the unique-decoding regime.

**Stage 1** (steps 7-9). Sumcheck over the four column-index bits of `v1`. The
folded vector `v2` is sent in the clear. The verifier checks
`<kernel, v2> = running`, and for each queried row of tree 1 that
`sum_c eq(gamma')_c * row_c = sum_i v2[i] * b_i(x_q)`.

The proof has a fixed length for a given statement; the verifier rejects any
other length. Sections in wire order at full size:

| Section | Bytes |
|---|---:|
| magic `BZ3\x01` | 4 |
| product responses (1 + 18 elements) | 304 |
| `c_r` | 16 |
| stage-0 sumcheck | 96 |
| stage-1 root | 32 |
| tree-0 level-7 nodes | 4,096 |
| stage-0 queries, 141 x (256 + 288) | 76,704 |
| stage-1 sumcheck | 128 |
| `v2` | 10,400 |
| tree-1 level-7 nodes | 4,096 |
| stage-1 queries, 125 x (256 + 192) | 56,000 |
| **total** | **151,876** |

## Zero-knowledge argument (honest verifier, random-oracle hashing)

Claim: the proof can be simulated from the public statement alone.

1. `z_sq` and each `z_k` are one-time pads: `rho` and `rho_k` are uniform,
   used once, and appear nowhere else in the clear.
2. `u = r + lambda * W` is uniform and independent of `W`, because `r` is
   uniform over all `8 * (L0 + P0)` coefficients. Given `u` and `lambda`,
   `c_r = <abar, u> - lambda * bbar` is determined by the statement.
3. Everything sent after `lambda` except the tree-0 rows (both sumchecks, the
   stage-1 tree and its openings, `v2`) is a deterministic function of `u` and
   the challenges, because the code-switching part runs with no further
   randomness.
4. Tree-0 rows at the `t0` queried points reveal `W_c(x_q)` and `r_c(x_q)`.
   Column `c` is `M_c + Pad_c` where `Pad_c = sum_j pad_{c,j} b_{L0+j}`.
   Because `L0` is a multiple of 256 and `j < P0 <= 256`, `b_{L0+j} = b_{L0} * b_j`;
   `b_{L0}` has no zero on the affine domain (its factors vanish only on
   integers below a power of two, and every domain point has bit 64 set), and
   `b_0..b_{P0-1}` span the polynomials of degree below `P0`. So the map from
   the pad to its values at any `t0 <= P0` distinct points is onto, and the
   `W_c(x_q)` are uniform and independent of `W` and of `u`. The simulator
   samples them and sets `r_c(x_q) = u_c(x_q) - lambda * W_c(x_q)`.
   `tests` check this rank condition at the full-size shape.
5. The tree-0 root and paths are simulated in the random-oracle model.
   Unopened leaves are unsalted; each still has at least 128 bits of
   min-entropy given the view, since `P0 - t0 >= 8` pad coefficients remain
   free in every witness column.

What this does not cover: malicious verifiers beyond the Fiat-Shamir
transform, leakage through timing or memory, and reuse of a commitment (the
API refuses a second opening, including after a failed attempt).

## Soundness accounting

Regime: unique decoding. For a Reed-Solomon code of rate `rho` the proximity
bound is `delta = (1 - rho) / 2`; a committed word within `delta` of the
interleaved code has a unique codeword `(W*, r*)`, and relations are about
`W*`.

- **Products** (challenge `t`). If `W*[out] != W*[in]^2` for some squaring,
  `sum_j mu_j^2 (W*[out_j] + W*[in_j]^2)` is nonzero except with probability
  2^-128 over the `mu_j`, and then R1 and R2 hold for one value of `t` only;
  `sigma = rho^2` need not be assumed. A false general product satisfies R3 and
  R4 for one value of `t`. Membership: the 16 chained squarings force
  `x^(2^16) = x`.
- **Batching** (`eta`), **mask** (`lambda`, with `c_r` fixed first) and
  **query batching** (`zeta`): 2^-128 each, the coefficients being independent.
- **Fold rounds** (`lambda` and each `gamma`). Sumcheck: degree 2, 2 / |K|.
  Proximity: correlated agreement for lines in the unique-decoding regime,
  error `D / |K|` (BCIKS20, the unique-decoding case of its correlated-agreement
  theorem for lines; I am quoting the bound `n / q` and the theorem number 4.1
  from memory and have not re-read the paper for this note), applied to
  interleaved words by the row-wise argument below.
- **Query rounds.** If the folded word is `delta`-far from the code, or the
  committed next vector differs from the fold of the unique codeword, a query
  passes with probability at most `rho + delta = (1 + rho) / 2`.

*Interleaved words in the unique-decoding regime.* Let `U_0 + z * U_1` be
`delta`-close to the interleaved code for more than `D` values of `z`. Apply
the line theorem to each row: row `j` of `U_0, U_1` agrees with codewords
`c_0[j], c_1[j]` on some large set. For a good `z`, the codeword close to row
`j` of `U_0 + z * U_1` on the common agreement set `S_z` equals
`c_0[j] + z * c_1[j]` by unique decoding. A coordinate where some row of
`U_0 - C_0` or `U_1 - C_1` is nonzero can belong to `S_z` for at most one `z`.
Counting gives a common agreement set of size above `(1 - delta) * D - 1`. So
no factor for the number of columns is needed. The generic bound (zo0k paper,
Lemma 3.15) multiplies the error by the number of interleaved columns; the
last column of the table shows the values under that weaker bound.

Round-by-round terms at full size, in bits (-log2 of the error):

| Round | Term | Bits | With the generic column factor |
|---|---|---:|---:|
| `t` | 19 product relations / 2^128 | 123.8 | |
| `mu`, `eta`, `zeta` | 2^-128 each | 128.0 | |
| `lambda` | mask 2^-128; proximity 2^16 / 2^128 | 112.0 | 109.0 |
| stage-0 `gamma_1..3` | proximity 2^16 / 2^128 | 112.0 | 110.0, 111.0, 112.0 |
| stage-0 queries | (0.579269)^141 | **111.06** | |
| stage-1 `gamma'_1..4` | proximity 2^13 / 2^128 | 115.0 | 112.0 .. 115.0 |
| stage-1 queries | (0.539673)^125 | 111.23 | |

The largest single round error is 2^-111.06. The parameters use the
round-by-round convention (every round at or above the target); the plain sum
of all round errors is 2^-108.98, and 2^-107.64 under the generic column
factor. GF(2^128) leaves no room to improve the fold terms at this domain
size.

Outside this accounting: collision resistance of SHA-256 (128 bits for
256-bit digests), the Fiat-Shamir transform in the random-oracle model, a
proof of knowledge soundness, and any composition with the frontend that
produces `a`, `b` and the context. Query counts use `f64::log2`; a platform
whose result differed at a rounding boundary would derive a different layout
and reject, not accept, a proof.

## Measurements

Apple M1 Pro, one thread, 18 November 2026, `examples/bench.rs`, medians of
five after one warmup, every proof verified and a changed target rejected. The
machine was shared with other builds during the runs.

| | Result |
|---|---:|
| commit | 20.3 to 21.6 ms |
| prove | 4.1 to 4.3 ms |
| verify | 1.8 to 1.9 ms |
| proof | 151,876 bytes |

The ranges are the medians of separate runs taken at different load levels;
the raw output of the last three is in `results/bench-20261118.txt`.

Commit stages (`examples/stages.rs`, best of seven): encoding 16 columns
8.4 ms, hashing 65,536 rows 8.3 ms, tree above the leaves 2.7 ms, randomness
1.0 ms. The SHA-256 work is 459,000 compressions and runs at the speed of the
CPU's SHA instructions; the butterfly uses five carry-less products. In the
opening, the stage-1 commitment takes 2.0 ms, hashing the public form 0.6 ms
and the kernel update for the 141 query points 0.36 ms (it is computed as the
transpose of the encoder on a sparse vector; point by point it took 2.0 ms).

Randomness: 32 bytes are read from `/dev/urandom` per commitment and expanded
with SHA-256 in counter mode (`SHA256("bz3-drbg" || seed || counter)`).
Reading all 1.35 MB of mask and pad from `/dev/urandom` measured 448 MB/s on
this machine, about 3 ms per commitment.

## Build, test, benchmark

    export CARGO_TARGET_DIR=<scratch>/binary-target
    cargo test --offline --release          # 23 tests
    cargo run  --offline --release --example bench -- 5
    cargo run  --offline --release --example stages
    cargo build --offline --release         # libbizook3.a, header in include/bizook3.h
    cc -O2 -Iinclude examples/smoke.c $CARGO_TARGET_DIR/release/libbizook3.a -o smoke && ./smoke

## References

- BCIKS20: Ben-Sasson, Carmon, Ishai, Kopparty, Saraf. Proximity Gaps for
  Reed-Solomon Codes (unique-decoding regime, error n / q; cited from memory).
- LCH14: Lin, Chung, Han. Novel Polynomial Basis and Its Application to
  Reed-Solomon Erasure Codes.
- Chiesa, Fenzi, Weissenberg. ePrint 2026/391 (code switching; Lemma 3.15 on
  interleaved codes). Its zero-knowledge lemmas need odd characteristic, which
  is why this kernel masks the whole vector instead.


## Optional parallel implementation

The `parallel` Cargo feature schedules independent encoded columns and SHA-256
Merkle leaf/parent chunks on Rayon. The default remains serial. The encoding,
leaf framing, transcript and proof format are unchanged. Large workloads use
indexed disjoint chunks; small jobs remain serial. `RAYON_NUM_THREADS` controls
the pool size. Zlock's fixed-seed full-Keccak proof regression checks the exact
pre-optimization proof digest with this feature enabled and disabled.
