# INTERFACES for the fast implementation of Design Q (DRAFT 0.5, step 1 of 2)

**Status: DRAFT.** Everything about packed Bizook is **unproved**. Where this file and `PROTOCOL_Q.md`
disagree, `PROTOCOL_Q.md` and the reference program `ref_q.py` win; tell the author.

**0.5 is published in two steps.** Step 1 (this text): the interface parts are fixed and can be
implemented now: leaf formats (section 2), `W2` layout (3.4), transcript order with every proof-of-work
site and the out-of-domain step (4, 4.1), proof layout (4.2), profile table format (5.0), the
out-of-domain term of the factored kernel (5.1). Step 2: the three profile tables of section 5 and
`q_profiles.json`, then `PROTOCOL_Q.md` v0.4, `ref_q.py` and its tests. Until step 2 is announced in the
changelog, `PROTOCOL_Q.md` and `ref_q.py` in this directory are still v0.3 (the 0.4 interfaces).

**Changelog**
- **0.5 (2026-11-23)**: three protocol changes after the user's requirement of 2026-11-23 (`../../BAR.md`:
  every proof at most 436,559 bytes, prover no slower, verifier faster). They are `PROTOCOL_Q.md` v0.4.
  - **(A) Merged blinders** (every profile). `G2` is the second column of the `W2` oracle; `G_a` is a 17th
    column of the last level's oracle `O_(S-1)`. No separate roots, openings or salts for `G_a`, `G2`.
  - **(P) Proof-of-work is profile data**: bits before each query round, before each fold challenge of a
    level, and before `gamma`. A site with 0 bits does not exist (no nonce, nothing absorbed).
  - **(B) Hybrid profiles**: level 0 and `W2` stay in unique decoding; a later level may be list-decoded.
    A switch into a list-decoded level has one out-of-domain exchange (`x_s`, `y_s`) and one more challenge
    `zeta^ood_s`; `W2` holds one more private cell per list-decoded level.
  - What changed, message by message (section 4): row 11 (the `W2` root now covers two columns); row 15
    (optional nonce before each fold challenge; the root of `O_(S-1)` covers 17 columns; `x_s`, `y_s`,
    `zeta^ood_s` at a switch into a list-decoded level); row 16 (`mu'` only; the roots of `G_a`, `G2` are
    gone); row 17 (optional nonce before `gamma`); row 20 (no openings of `G_a`, `G2`: they are cells of the
    rows of `O_(S-1)` and `W2`). **Rows 0 to 10 and 12 to 14 (the front end) are unchanged**, and so are
    sections 1, 3.1 to 3.3, 6 (reshape, pad rules), 7.1 and 8.
  - Sections changed: 2 (level-0 domain by profile: first sixteenth 6 or 7; leaves of the merged oracles),
    3.4 (new: `W2` coefficients, blinders, out-of-domain cells), 4 and 4.1, 5 and 5.0 (three profiles from
    `q_profiles.py`, machine-readable in `q_profiles.json`; `q_shape.py` is superseded), 5.1 (the
    out-of-domain term in the factored kernel), 6.1 (INV-7' for both level-0 domains), 7, 9.
  - The out-of-domain form is the **multilinear** one on the row-index bits of the old level
    (`w[i] = eq(x, bits(i))`), not `Bas_s(x)` and not a per-column form: section 4.1 says why.
- **0.4 (2026-11-23)**: six ambiguities reported by the verifier worker resolved. No message, challenge or
  layout changed; the front-end message order of section 4 is untouched.
  1. Section 2 / 6.1: the level-0 domain is stated as a set of field points; SPEC INV-7 ("affine domain") is
     replaced by INV-7' **for level 0 only**; every later oracle keeps INV-7.
  2. Section 6: `rest` is defined for every level, including one that follows a pad-rule-2 level.
  3. Section 5.1: the factor map of the query terms through the reshape is written out (`(phi, tau, w)` terms).
  4. Section 5.1: **the kernel is fully factored for the verifier** (0.3 said the link part must be
     materialised; that was wrong). The link kernel is a sum of 256 K-tensors at Frobenius-conjugate points.
     Materialising `3 * 2^18` rows is the prover's method only. Checked in the reference (test T5).
  5. Section 4: `z_sq` is the 163rd front cell and comes after the `W2` root.
  6. Section 3.1: `sigma1` on the carried coins, `sigma2` on the aux cells and `mu` are **derived** by the
     verifier from absorbed data; they are neither proof fields nor public inputs. Formulas added (3.3).
  - Root count corrected: 8 roots (level 0 has two). Estimate 471,779 bytes in `q_shape.py`; the verifier
    worker's independent analytic count is 471,627.
- **0.3 (2026-11-23)**: no decision changed. Added section 7.1 (how the adapter turns Flock's round messages
  into this protocol's messages). `PROTOCOL_Q.md`, `ref_q.py` and its tests now exist and agree with this file;
  `CHOICES.md` lists the decisions and their reasons.
- **0.2 (2026-11-23)**: answers to the verifier worker's six questions (section 0). Changes against 0.1:
  - level-0 roots are absorbed in ascending ambient order `(root of sixteenths 6-7, root of sixteenths 8-15)`
    (0.1 had the opposite order);
  - **last level uses an aligned pad block** (pad rule 2, section 6): `K_3 = 371`, not 318. Found while
    writing the reference: with body `192 = 3 * 2^6` and 118 pads directly above it the pad lemma fails;
  - `W2` has 129 auxiliary cells (0.1 said 131): `K2 = 274`;
  - profile table regenerated (`q_shape.out`); estimated proof 471,747 bytes.
- 0.1: first draft.

Real parameters are given as `[real: ...]`; where they depend on the profile they are in section 5. The
reference program uses the same formulas at toy sizes.

---

## 0. Decisions asked for by the verifier worker (`rust/bizook-pk/src/qverify_*.rs`)

**0.5:** rows 3, 5 and 6 are superseded where marked; the rest stands.

| # | question | decision | change needed in `qverify_*`? |
|---|---|---|---|
| 1 | Who absorbs the front-end transcript, in what order | The **front end** owns the transcript up to and including the challenge `eta'` (section 4, rows 0 to 14: messages are absorbed one at a time, interleaved with challenges). The opening receives the challenger in that state and starts with the first level-0 fold message. `mu` is **not** absorbed: it is a function of absorbed data. `absorb_front` (roots, front cells, `mu` in one block) is fine for the crate's standalone tests and must not be used in the integrated flow. | none (keep `absorb_front` test-only) |
| 2 | Query draw | **With replacement** (SPEC INV-6), agreed. Indices: one `sample_f128_vec(t)`, index `= lo mod n`; then one `sample_f128_vec(t)` for `zeta`. Agreed as written in `qverify_transcript.rs`. `n_0 = 10 * 2^17` is not a power of two; the bias is at most `n / 2^64` per draw and is ignored. Terminal round: `Q_(S-1)` first (`t_(S-1)` draws over `n_(S-1)`), then `S2` (`t2` draws over `n2`). Only distinct positions are opened, in ascending order. | none |
| 3 | Proof-of-work position | Agreed: after the roots of `O_(s+1)` are absorbed (after `u_a, u2` for the terminal), before the queries; one grind per level, `4 x 16` bits; the nonce is absorbed; Flock's `grind_pow` / `verify_pow`. **0.5: superseded.** The sites and their bits are profile data, with more sites (before fold challenges, before `gamma`) and no site where the bits are 0 (section 4, `PoW(g)`; section 5.0). | 0.5: yes |
| 4 | Level-0 domain and INV-7 | Domain: ambient positions `[6 * 2^17, 2^21)` of the standard additive-NTT domain of dimension 21 (sixteenths 6..15), `n_0 = 1,310,720`, positions numbered ascending. Two Merkle trees: sixteenths 6-7 (`2^18` leaves), then sixteenths 8-15 (`2^20` leaves); roots absorbed in that order. Agreed with `Domain { d: 21, trees: [(6*2^17, 2^18), (8*2^17, 2^20)] }`. **INV-7 is replaced at level 0 by INV-7'** (section 6.1). | none |
| 5 | Leaf hash of one-cell oracles | Agreed: for every oracle the leaf is the non-root BLAKE3 chaining value of the single chunk `row || salt` (`leaf_hash` in `qverify_merkle.rs`), so `W2`, `G2`, `G_a` hash one 32-byte block. Only level 0 (512 + 16 bytes) and levels 1 to 3 (256 + 16 bytes) need the fast kernel. **0.5:** `G2` and `G_a` are no longer oracles: a `W2` leaf holds two cells and a leaf of the last level 17 (section 2). | 0.5: yes |
| 6 | `W2` / `sigma2` layout | `W2 = Enc_2(pads || aux || M_0 || .. || M_(S-1))`, pad-first, agreed. **`n_aux = 129`, not 4**: the aux cells are `rho_sq, s_sq, q_1, .., q_127` (the link chain). The product-gadget cells moved to the carried rows of `O_0`, and SPEC's fourth cell `sigma` is not used (PROTOCOL_Q step 5). `sigma2` is zero on pads and on every mask cell, agreed; on the 129 aux cells it is supplied by the front end (section 3.1). `K2 = 111 + 129 + 34 = 274`, `n2 = 2,048`, `t2 = 107`. **0.5:** one more block at the end of `W2`, the out-of-domain cells; `K2`, `t2` by profile (sections 3.4, 5). | set `n_aux = 129`; take `sigma2` on aux cells as input; 0.5: add `n_ood` cells after the masks |

Two further changes the verifier worker needs (not among the six questions):

- **Reshape map and pad placement** differ from SPEC 3.3 because the bodies are `3 * 2^x` (section 6).
  `validate()`'s `K = B + kappa + C` is wrong for the last level; `C_s = ceil((K_(s-1) - B_(s-1)) / m_s)`.
- **Factored kernel** (its finding that a full-size verifier needs SPEC 12.4): section 5.1 says what the
  verifier computes.

## 1. Notation and index conventions

- `K = GF(2^128)`, Flock's `F128` (two little-endian 64-bit words `lo`, `hi`; 16 bytes on the wire).
  `beta_v` (`v < 128`) is the element with only bit `v` set. A cell `Z` has bits `bit_v(Z)`,
  `Z = sum_v bit_v(Z) beta_v`. `beta*_v` is the trace-dual basis: `Tr(beta_u beta*_v) = [u = v]`.
  `Frob^-k(x) = x^(2^(128-k))` for `1 <= k <= 127`, `Frob^0 = id`.
- **One padded instance.** Bit index `y = j + 2^14 i + 2^30 k'`: `j < 2^14` slot in the block, `i < 2^16`
  block (triple) index, `k' < 4` sub-instance; sub-instance 3 is identically zero and is never stored.
  `j = v + 128 c`, `v < 128` bit in the cell, `c < 128` cell in the block. `v = u + 64 v6`, `u < 64` the
  skip index.
- **Variables** (LSB first): 6 skip bits (univariate, domain `S`), then `L = 26` multilinear variables
  `y'_0..y'_25`: `y'_0` = bit 6 of `v`; `y'_1..y'_7` = `c`; `y'_8..y'_23` = `i`; `y'_24, y'_25` = `k'`.
- **Cell point.** A cell is `(c, i, k')`; a cell point is `x = (x_c[7], x_i[16], x_k[2]) in K^25`,
  `eq(x, cell) = eq(x_c, c) eq(x_i, i) eq(x_k, k')`, with `eq(t, b) = prod_j (1 + t_j + b_j)`.
- **Lanes and rows.** `lane = c mod 32`, `c_hi = c div 32 < 4`. Row inside a sub-instance
  `r = c_hi + 4 i < 2^18`; global body row `R = 2^18 k' + r < B_0 = 3 * 2^18`. This is Flock's packed cell
  order (`cell = c + 128 i = 32 r + lane`), stacked by sub-instance. The row point of a cell point is
  `x_row = (x_c[5], x_c[6], x_i[0..16), x_k[0..2)) in K^20`; the lane point is `x_lane = x_c[0..5)`.
- Circuit: `A = I_(2^16) (x) A_T`, `B = I_(2^16) (x) B_T`, `C = I`, with `A_T, B_T` F2 matrices on the triple
  index `(j, k')` (`3 * 2^14` live rows and columns; rows and columns with `k' = 3` are zero). One pinned
  slot `pin = (j_pin, k'_pin)` holds the constant 1 in every triple.

## 2. Level-0 message, codeword and leaves; leaves of the other oracles

Message matrix `M0`: `K_0 = B_0 + kappa_0 + C_0` rows of 32 cells (`m_0 = 32` columns = lanes).
`[real: B_0 = 786,432; C_0 = 6; kappa_0 = t_0 by profile, section 5]`

| rows | content |
|---|---|
| `[0, B_0)` | body: `M0[2^18 k' + r][lane] = Z^(k')[32 r + lane]`, the packed witness of sub-instance `k'` in Flock's cell order |
| `[B_0, B_0 + kappa_0)` | pad rows: 32 fresh uniform cells each (real randomness, never a fixed seed) |
| `[B_0 + kappa_0, K_0)` | carried rows: the front-end coins, **column-major**: coin `t` sits at lane `t div C_0`, row `B_0 + kappa_0 + (t mod C_0)`; unused cells are zero |

Coin order (`t = 0, 1, ...`; `[real: 163 coins]`):
1. `g_0..g_63` (skip mask);
2. zero-check mask, `3L = 78` coins: `m_(1,2), m_(1,3)`, then `m_(j,1), m_(j,2), m_(j,3)` for `j = 2..L`, then `tail`;
3. `rho1, rho2, pi = rho1 * rho2` (product gadget; `pi` is not a free coin);
4. lincheck mask, `2 L2 = 18` coins (`L2 = 9`): `m^L_1`, then `m^L_(j,1), m^L_(j,2)` for `j = 2..L2`, then `tail^L`.

**Level-0 code and domain.** Column `lane` is the coefficient vector `M0[:, lane]` in the additive-NTT
("novel") basis, basis index = row. Position `x < 2^21` of the **linear** standard domain is the point
`sum_j bit_j(x) beta_j` (`beta_0..beta_20` the transform's basis). The level-0 domain is the set of
positions `[f * 2^17, 2^21)`, where `f` is the profile's `first_sixteenth` **(0.5: 6 or 7)**:

| `f` | profiles | `n_0` | the domain as a union of two cosets | Merkle trees `(first position, leaves)`, in root order |
|---|---|---:|---|---|
| 6 | U06, H06 | 1,310,720 | `(beta_20 + span(beta_0..beta_19))  u  (beta_19 + beta_18 + span(beta_0..beta_17))` | `(6 * 2^17, 2^18)`, `(2^20, 2^20)` |
| 7 | H23 | 1,179,648 | `(beta_20 + span(beta_0..beta_19))  u  (beta_19 + beta_18 + beta_17 + span(beta_0..beta_16))` | `(7 * 2^17, 2^17)`, `(2^20, 2^20)` |

Neither is an affine domain in SPEC's sense: **for level 0 only**, SPEC INV-7 is replaced by INV-7'
(section 6.1). Every later oracle keeps INV-7 unchanged. Query index `q in [0, n_0)` is ambient position
`f * 2^17 + q`. These are `q_commit2.rs` modes `r06` and `r23` with the message extended by the carried rows.

**Later oracles** (`O_s` for `s >= 1`, and `W2`): affine domain `beta_d + span(beta_<d)` of size `n = 2^d`,
i.e. ambient positions `[2^d, 2^(d+1))`; one tree.

**Leaves (0.5: the two blinders are merged into existing oracles).** A leaf is the cells of one position,
in the order below (`lo` then `hi` little-endian, 16 bytes each), followed by a 16-byte uniform salt. The
digest is the non-root BLAKE3 chaining value of the single chunk `cells || salt` (`merkle_tree_leafn` /
`leafn_reference` in `../apple_tree_scratch.patch`; `leaf_hash` in `qverify_merkle.rs`).

| oracle | cells of a leaf, in order | bytes before the salt | leaves `[real]` |
|---|---|---:|---:|
| `O_0` | the 32 lane cells | 512 | `n_0` |
| `O_s`, `1 <= s <= S-2` | the `m_s = 16` column cells | 256 | 262,144; 16,384 |
| `O_(S-1)` | the 16 column cells, then **`G_a[q]`** | 272 | 2,048 |
| `W2` | `W2[x]`, then **`G2[x]`** | 32 | 2,048 |

- `G_a = Enc_(S-1)(g_a)`, `g_a in K^(N_S)` uniform (`N_S = K_(S-1)`), on the domain of `O_(S-1)`. It is drawn
  and committed **when `O_(S-1)` is committed** (at the switch into the last level). It is column 16 of that
  oracle's leaf and nothing else: it is not folded, not reshaped, and not part of `z_q`.
- `G2 = Enc_2(g2)`, `g2 in K^(K2)` uniform, on the domain of `W2`. It is drawn and committed **when `W2` is
  committed** (row 11 of section 4).
- There is no `G_a` oracle and no `G2` oracle any more: no roots, no salts, no Merkle paths of their own.
- The 288-byte leaf of `O_(S-1)` is not a whole number of 64-byte blocks before the salt, so the fast leaf
  kernel does not apply; that oracle and `W2` have 2,048 leaves each and can use the scalar `leaf_hash`.
- Salts are fresh randomness (the benchmark's keyed stream is a stand-in), 16 bytes, one per leaf.

## 3. What the front end hands to the opening

After the front end (`PROTOCOL_Q.md` steps 1 to 9) everything is one hidden linear claim

    <msg1, sigma1> + <msg2, sigma2> = mu                                  (HLC)

on the committed message cells of `O_0` (`msg1`: body cells and carried coins; pads have weight 0) and of
`W2` (`msg2`). The opening proves (HLC) as SPEC v3.4 sections 5 to 7 prove `<f1,sigma1> + <f2,sigma2> = mu`.

### 3.1 Public data (verifier and prover)

- Two **link claims** `iota in {AB, C}`. Each is a cell point `x^iota in K^25` and an F2-linear map
  `Lambda_iota : K -> K` given by 128 coefficients `lam^iota_k`:

      Lambda_iota(X) = sum_(k<128) lam^iota_k * Frob^-k(X)

  (equivalently by the 128 images `Lambda_iota(beta_b)`, from which 16 byte tables are built).
  The kernel on a **body** cell is

      sigma1(c, i, k') = Lambda_AB( eq(x^AB, (c,i,k')) ) + Lambda_C( eq(x^C, (c,i,k')) ).

  `Lambda_iota` is F2-linear, **not** K-linear: `sigma1` is not a sum of two K-tensors. It is never
  materialised over the `3 * 2^23` cells (section 5).
  - `x^C = (r[1..8), r[8..24), r[24..26))` in the numbering of the 26 multilinear variables (`r` is the
    zero-check point; `r[0..7)` are protocol constants). `x^AB = (rL[0..7), rho[8..24), rL[7..9))`:
    lincheck challenges and the zero-check challenges on the block index.
  - `lam^iota_k = chi_k * Frob^-k(c_iota) * sum_v beta*_v Frob^-k(w^iota_v)`, with `chi_0 = 1`,
    `chi_k = eta' mu^k`, `c_C = lambda^2 * prod(rho)`, `c_AB = eta * lambda`, and the bit weights
    `w^C_v = L_(v mod 64)(z) * eq(r[0], v div 64)`, `w^AB_v = sum_(c,k') eq(rL, (c,k')) comb(v + 128 c, k')`
    (`comb`: section 8).
- `sigma1` on the carried coins: `[real: 163]` values, **derived** (section 3.3).
- `sigma2` on the 129 aux cells of `W2`, in order `rho_sq, s_sq, q_1, .., q_127`: `eta'`, `eta'^2`, then for
  `q_k`: `[k = 1] + [k >= 2] eta' mu^(k-1) + eta'^2 mu^(2k)`; zero on every fold-mask coin, every pad and (0.5) every out-of-domain cell (section 3.4).
- `mu in K`, derived (section 3.3).

None of `sigma1`, `sigma2`, `mu` is a proof field or a public input: the verifier computes all three from
the statement and from absorbed data. A standalone opening crate takes them as inputs produced by the
front-end verifier.

### 3.2 Prover-only statistics

For `iota in {AB, C}` the **lane-bank statistic** (32 x 128 values of `K`):

    S^iota[lane][v] = sum over body rows R of  eq(x^iota_row, R) * bit_v( M0[R][lane] ).

- `S^AB` comes from the three z-folds (`zvec^(k')[j] = sum_i eq(rho[8..24), i) z(j, i, k')`, `2^14` values
  each: Flock's `lincheck::prove_padded_capture_z_vec` output, or the stripe fold kernel alone):
  `S^AB[lane][v] = sum_(c_hi, k') eq(rL[5..7), c_hi) eq(rL[7..9), k') zvec^(k')[v + 128 (lane + 32 c_hi)]`.
- `S^C` comes from the zero-check round-1 capture of each sub-instance. Its point is the zero-check point
  `r`, known before round 1 (not the sumcheck challenges), which is why Flock can capture it. Needed per
  sub-instance: the 64-bank capture `bank^(k')[e][v] = sum_(rows of 64) eq(., row) bit_v(cell with c mod 64 = e)`;
  then `S^C[lane][v] = sum_(e_hi<2, k') eq(r[6], e_hi) eq(r[24..26), k') bank^(k')[lane + 32 e_hi][v]`.
  If only the 128-vector `s_hat_v_c` is available, the lane banks need one more pass (open point 9.2).
- Everything else the opening prover needs is the message `M0` itself (one streaming pass, section 7) and
  the coins.

Identity to test against: `V^iota = sum_(lane, v) eq(x^iota_lane, lane) w^iota_v S^iota[lane][v]`, where
`V^C = z~(z, r)` (the witness's bit-level extension at the skip point `z` and the zero-check point) and
`V^AB` is the lincheck's final bit-level claim.

### 3.3 Derivation of `sigma1` on the coins, `sigma2` on the aux cells, and `mu`

Inputs, all public once the transcript has reached `eta'`: the zero-check point `r`; challenges `z`,
`rho[0..26)`, `lambda`, `alpha`, `beta`, `rL[0..9)`, `eta`, `mu`, `eta'`; messages `T`, `U`, `z_sq`; and the two
running values the verifier computes from the round messages,

    run_zc: start Q_skip(z); per round c1 = run + c2 + c3, run = c0 + c1 rho_j + c2 rho_j^2 + c3 rho_j^3;
    run_lc: start beta;      per round c1 = run + c2,      run = c0 + c1 rL_j + c2 rL_j^2.

With `E = prod_j (1 + r[j] + rho[j])`, `P_rho = prod_j rho[j]`, `P_L = prod_j rL[j]`,
`V_S(z) = prod_(s in S) (z + s)`, 1-based round indices `j`:

| coin (order of section 2) | `sigma1` |
|---|---|
| `g_t`, `t < 64` | `lambda^2 P_rho V_S(z) z^t` |
| `m_(1,2)` | `lambda^2 (rho_1^2 + rho_1) prod_(l>1) rho_l` |
| `m_(1,3)` | `lambda^2 (rho_1^3 + rho_1) prod_(l>1) rho_l` |
| `m_(j,e)`, `j = 2..26`, `e = 1..3` | `lambda^2 rho_j^e prod_(l>j) rho_l` |
| `tail` | `lambda^2` |
| `rho1` | `E U + eta P_L alpha` |
| `rho2` | `E T + eta P_L` |
| `pi` | `E` |
| `m^L_1` | `eta lambda (rL_1^2 + rL_1) prod_(l>1) rL_l` |
| `m^L_(j,1)`, `m^L_(j,2)`, `j = 2..9` | `eta lambda rL_j prod_(l>j) rL_l`, `eta lambda rL_j^2 prod_(l>j) rL_l` |
| `tail^L` | `eta lambda` |

`sigma2` on the aux cells: as listed in 3.1 (functions of `mu`, `eta'` only).

    mu_hlc = lambda^2 run_zc + E T U + eta ( lambda run_lc + P_L (alpha T + U) ) + eta' z_sq + eta'^2 z_sq^2.

Executable form: `hlc()` in `ref_q.py`.

### 3.4 `W2` coefficients, blinders and out-of-domain cells (0.5)

`W2` is one column of `K2` coefficients, pad-first as before, with one more block at the end:

| coefficient index | content | `sigma2` when the opening starts |
|---|---|---|
| `[0, kappa2)` | pads `p2` | 0 |
| `[kappa2, kappa2 + 129)` | aux cells `rho_sq, s_sq, q_1, .., q_127` (front end) | section 3.1 |
| `[kappa2 + 129, kappa2 + 129 + 2 sum_s mu_s)` | fold masks `M_0, .., M_(S-1)` | 0 |
| `[kappa2 + 129 + 2 sum_s mu_s, K2)` | **out-of-domain cells**: one fresh uniform cell `c_s` per list-decoded level `s`, in increasing `s` | 0 |

`K2 = kappa2 + 129 + 2 sum_s mu_s + n_ld`, `n_ld` = number of list-decoded levels (0 in profile U06).
`mask_offset(s)` of `qverify_params.rs` is unchanged. The out-of-domain cell of level `s` gets its `sigma2`
coefficient at the switch into level `s` (section 4.1); like every other entry of `sigma2` it is then
multiplied by `prod_j theta_(s',j)` at the `sigma2` update of every later stage `s'`.

The second column of the oracle is `G2 = Enc_2(g2)` (section 2). `u2 = g2 + gamma * f2` has `K2` cells,
`f2` being all `K2` coefficients above.

## 4. Message and challenge order (whole protocol) and proof serialisation

`P:` prover message (absorbed), `V:` challenge (squeezed).

**`PoW(g)`** (0.5): `g` is a number of bits from the profile (section 5.0, `pow`). If `g = 0` the site
**does not exist**: no nonce in the proof, nothing absorbed, and `grind_pow` / `verify_pow` are not called
(this differs from Flock, which absorbs a zero nonce at a zero-bit site). If `g > 0`: the prover finds the
least 8-byte nonce that Flock's `verify_pow(nonce, g)` accepts on the current transcript state; the nonce
is absorbed and is serialised at that place. A site is always **immediately before** the verifier message
it protects and after the prover message that precedes it.

| # | who | what | cells / bytes |
|---|---|---|---|
| 0 | both | bind the statement: circuit id, sizes, profile (a digest of the whole profile: section 5.0) | |
| 1 | P | the two roots of `O_0`, lower tree first (section 2) | 64 B |
| 2 | V | `r_rand in K^19` (zero-check point `r = (7 constants, r_rand)` on `y'_0..y'_25`) | |
| 3 | P | skip message `Q_skip(lambda_i)`, `i < 64` | 64 cells |
| 4 | V | `z` | |
| 5 | P, V | for `j = 1..26`: P `(c0, c2, c3)`; V `rho_j` | 78 cells |
| 6 | V | `lambda` | |
| 7 | P | `T, U` | 2 cells |
| 8 | V | `alpha`, then `beta` | |
| 9 | P, V | for `j = 1..9`: P `(c0, c2)`; V `rL_j` | 18 cells |
| 10 | V | `eta` | |
| 11 | P | root of `W2` **(0.5: the tree over the two-column leaves `W2[x] || G2[x] || salt`)** | 32 B |
| 12 | V | `mu` | |
| 13 | P | `z_sq` (a front cell: the 163rd and last; it follows the `W2` root) | 1 cell |
| 14 | V | `eta'` | |
| 15 | P, V | **(0.5)** for each level `s = 0..S-1`: | |
| 15a | | for `j = 1..mu_s`: P `(c0, c2)`; `PoW(g_f[s])`; V `theta_(s,j)` | 2 cells (+ 8 B) per round |
| 15b | | if `s < S-1`: P root of `O_(s+1)` (17-cell leaves if `s+1 = S-1`) | 32 B |
| 15c | | if `s < S-1` and level `s+1` is list-decoded: V `x_s in K^(d_s)`; P `y_s` | 1 cell |
| 15d | | if `s < S-1`: `PoW(g_q[s])`; V `Q_s` (`t_s` indices), then `zeta_s in K^(t_s)`, then, if level `s+1` is list-decoded, `zeta^ood_s in K` | (8 B) |
| 16 | P | `mu'` **(0.5: no blinder roots here)** | 1 cell |
| 17 | PoW, V | `PoW(g_gamma)`; `gamma` | (8 B) |
| 18 | P | `u_a` (`N_S` cells), `u2` (`K2` cells) | |
| 19 | PoW, V | `PoW(g_q[S-1])`; `Q_(S-1)` (`t_(S-1)` indices), then `S2` (`t2` indices) | (8 B) |
| 20 | P | openings (not absorbed): rows of `O_s` at the distinct positions of `Q_s`, every `s`; rows of `W2` at the distinct positions of `S2` | |

Rows 0 to 14 are the front end and are **unchanged** except for what the root of row 11 covers. Rows 15 to
20 are the opening.

**Draws.** `x_s`: one `sample_f128_vec(d_s)`. `Q_s`: one `sample_f128_vec(t_s)`, index `= lo mod n_s`
(with replacement; only distinct positions are opened, ascending). `zeta_s`: one `sample_f128_vec(t_s)`.
`zeta^ood_s`: one `sample_f128()`, after `zeta_s`. Terminal: `Q_(S-1)` as above, then `S2` from one
`sample_f128_vec(t2)`, index `= lo mod n2`.

### 4.1 The switch into a list-decoded level (0.5; PROTOCOL_Q step 11b, new unproved step N13)

Let level `s+1` be list-decoded. `v in K^(K_s)` is the folded vector of level `s` after its `mu_s` fold
rounds: **all** `K_s` rows of that level (body, pad images, carried cells, unused rows), in row order; `k'`
is the folded kernel of level `s`. The fresh pads of level `s+1` are not part of `v`.

- `d_s = ceil(log2 K_s)`. The verifier's `x_s = (x_(s,0), .., x_(s,d_s - 1))`.
- Weights on the rows of level `s`:  `w_s[i] = prod_(t < d_s) (1 + x_(s,t) + bit_t(i))`, `0 <= i < K_s`
  (the multilinear `eq(x_s, .)` at the binary digits of the row index).
- Answer:  `y_s = sum_(i < K_s) v[i] w_s[i] + c_(s+1)`, with `c_(s+1)` the out-of-domain cell of level
  `s+1` in `W2` (section 3.4).
- After `Q_s, zeta_s, zeta^ood_s`, with `z_q = sum_c eqw_c(theta_s) O_s[Q_q][c]` as before:

      run          +=  sum_q zeta_q z_q  +  zeta^ood_s * y_s
      kernel on v  :=  k' + sum_q zeta_q Bas_s(Q_q) + zeta^ood_s * w_s        (then reshaped, section 6; zero on the fresh pads)
      sigma2[index of c_(s+1)]  +=  zeta^ood_s

  A switch into a unique-decoded level has none of the three `ood` items (it is the 0.4 switch).

**Why this form and not `Bas_s(x)`.** Three forms were considered for the out-of-domain answer:
(a) `<v, Bas_s(x)>` at a field point `x` outside the domain (an ordinary query term in the old level's
basis); (b) the new level's 16 column polynomials at `x`, combined by a second challenge; (c) the
multilinear form above. All three are tensors in the row bits, so all three fit the factored kernel
(section 5.1), and all three cost the prover one pass over `v`. They differ in the collision term of the
ledger, `L^2 / 2 * eps`, which gets **no** proof-of-work credit: `eps = (K_s - 1)/q` for (a) (`2^-108.4` at
the first switch, where `K_0` is about `2^19.6`), `(K_(s+1) - 1)/q` plus `1/q` for (b) (`2^-112.4`), and
`d_s / q` for (c) (`2^-123.7`, `d_0 = 20`). With a list size of 8 to 16 at level 1, (a) would spend 10% to
38% of the whole `2^-100` budget on this one term and so limit the radius of level 1; (b) 0.6% to 2.4%, with
one more challenge; (c) nothing. (c) was chosen. Its term in the factored kernel has the per-bit factor of a
link term, `(1 + x_t + b)`, so the verifier needs no subspace-polynomial evaluation at a point outside
the domain.

### 4.2 Proof serialisation (0.5)

Transcript order, no framing (every length follows from the profile and the derived query sets). Cells 16
bytes, digests 32, salts 16, nonces 8 (little-endian `u64`); a nonce is present only if its site has `g > 0`.

    roots of O_0 (2)
    front cells 1..162:  skip (64), zero-check (78), T, U (2), lincheck (18)
    root of W2
    front cell 163:  z_sq
    for s = 0..S-1:
        for j = 1..mu_s:   c0, c2, [nonce if g_f[s] > 0]
        if s < S-1:
            root of O_(s+1)
            [y_s                     if level s+1 is list-decoded]
            [nonce                   if g_q[s] > 0]
            rows of O_s:  cells (distinct positions ascending, m_s cells each), salts, siblings (tree by tree)
    mu'
    [nonce if g_gamma > 0]
    u_a (N_S cells), u2 (K2 cells)
    [nonce if g_q[S-1] > 0]
    rows of O_(S-1):  cells (17 per position: 16 columns, then G_a), salts, siblings
    rows of W2:       cells (2 per position: W2, then G2), salts, siblings

`S + 2` roots in all `[real: 6]`. Against `qverify_proof.rs` of 0.4: the fields `ga_roots`, `g2_roots`,
`ga_open`, `g2_open` disappear; `open[S-1]` rows have 17 cells and `w2_open` rows 2; new fields: the
out-of-domain answers (one cell per list-decoded level), the fold nonces, the `gamma` nonce.

## 5. Profiles `[real]` (`q_profiles.py` -> `q_profiles.json`, `q_profiles.out`)

**0.5.** Three profiles replace the single profile of 0.4 (`q_shape.py`, kept for the record, is
superseded). All have `S = 4` levels with `mu = (5, 4, 4, 4)`, bodies `B = (786,432; 49,152; 3,072; 192)`,
`C_0 = 6`, pad rule 1 at levels 0 to 2 and pad rule 2 at level 3 (section 6), and merged blinders. The
numbers are computed with an exact rational ledger; the ledger itself is an unproved model
(`PROTOCOL_Q.md` section 7).

| profile | level-0 domain | decoding regime of levels 0..3 | proof-of-work |
|---|---|---|---|
| **U06** | sixteenths 6..15 (rate 0.6) | unique everywhere | least total expected hashes such that the largest simulated proof is at most 432,000 bytes |
| **H06** | sixteenths 6..15 (rate 0.6) | unique, list, list, list | 16 bits before each query round; fold and `gamma` bits by rule |
| **H23** | sixteenths 7..15 (rate 2/3) | unique, list, list, list | least total expected hashes such that the largest simulated proof is at most 432,000 bytes |

*(the three profile tables are being generated; this place is filled from `q_profiles.json`)*

### 5.0 Format of `q_profiles.json` (0.5; the implementers' source of every profile number)

    { "meta": { "generator", "interfaces", "field_bits": 128, "target_bits": 100, "flock_proof_bytes": 436559,
                "flock_pow_hashes": 3202032, "size_trials", ... },
      "profiles": { "U06": PROFILE, "H06": PROFILE, "H23": PROFILE } }

    PROFILE = {
      "name", "first_sixteenth": 6 | 7,
      "regimes": [ "UD" | "LD"  per level ],          "caps": [ null | multiplicity cap  per level ],
      "levels": [ LEVEL per level s = 0..S-1 ],
      "w2": { "kappa", "n_aux": 129, "n_mask", "n_ood", "K2", "n", "first_position", "leaf_cells": 2, "t", "e" },
      "N_S":  K of the last level (cells of u_a),
      "pow": { "query": [ g_q[s] per level ], "fold": [ g_f[s] per level ], "gamma": g_gamma },
      "pow_hashes":  expected hashes of all sites (sum of 2^g over the sites with g > 0),
      "ledger": { "log2_sum", "margin_bits", "log2_sum_without_pow", "terms": [ { "round", "log2", "pow_bits" } ] },
      "size": { "trials", "mean", "max", "min", "sd", "expected", "worst_case_bound", "breakdown": { ... } } }

    LEVEL = {
      "s", "regime", "mu", "m": 2^mu, "leaf_cells": m (m + 1 for the last level: the G_a cell),
      "x", "B": 3 * 2^x, "pad_rule": 1 | 2, "pad_at", "kappa", "carried_at", "C", "K",
      "n", "first_position": ambient position of query index 0, "trees": [ [first ambient position, leaves], .. ],
      "t": queries (= kappa), "e": decoding radius in positions (delta = e / n), "list": list-size bound L (1 if UD),
      "cap": multiplicity cap M of the radius rule (null if UD), "arklib_m", "log2_E0",
      "ood_dim": d_(s-1) = dimension of the out-of-domain point at the switch INTO this level (null if UD or s = 0) }

Rules a reader of the table can rely on:
- rows of level `s`: body `[0, B)`, pads `[pad_at, pad_at + kappa)`, carried `[carried_at, carried_at + C)`,
  `K` rows in all; under pad rule 2 the rows between `carried_at + C` and `pad_at` are unused (zero);
- `t = kappa` at every level and `w2.t = w2.kappa`;
- a level with `"regime": "LD"` has an out-of-domain exchange at the switch into it and one cell in `W2`;
- `pow.query[s]` for `s < S-1` is the site before `(Q_s, zeta_s)`; `pow.query[S-1]` the site before
  `(Q_(S-1), S2)`; `pow.fold[s]` the site before every fold challenge of level `s`; `pow.gamma` the site
  before `gamma`; a value 0 means no site;
- the verifier takes the profile from its own configuration, never from the proof; row 0 of section 4
  binds a digest of the profile (all of `levels`, `w2`, `pow`, `first_sixteenth`).

### 5.1 What a full-size verifier computes: the kernel is fully factored

**Which statement holds.** SPEC 12.4 holds for Design Q: the verifier never builds a vector indexed by
body rows of level 0, 1 or 2. Draft 0.3 said the link part had to be materialised over `3 * 2^18` rows; that
is true of the *prover's* method (section 7, step 17) and not needed by the verifier. Reason: `eq` has
coefficients in F2, so `Frob^-k( eq(x, cell) ) = eq( Frob^-k(x), cell )` coordinate-wise, and therefore

    sigma1(cell) = sum_(iota in {AB, C}) sum_(k < 128) lam^iota_k * eq( x^(iota,k), cell ),     x^(iota,k) := Frob^-k( x^iota )

is a sum of **256 K-tensors** (rank 256, not 2). Each is handled like any tensor term of SPEC 12.4. This is
checked against the byte-table form in `test_ref_q.py` (T5).

**Factored terms.** At every level `s` the kernel on the body rows `i = top * 2^(x_s) + low` (`top < 3`,
`low < 2^(x_s)`) is kept as a list of terms `(phi, tau, f)`, `phi in K`, `tau in K^3`, and one pair
`f_t = (f_t(0), f_t(1))` per row bit `t < x_s`, meaning

    term[i] = phi * tau[top] * prod_(t < x_s) f_t( bit_t(low) ).

Three kinds of term, which differ only in the per-bit factors and in `tau`:
- *link term* `(iota, k)`: `f_t = (1 + x_t, x_t)`, i.e. `eq(x_t, b)`, with `x_t` the conjugate point's
  coordinate for that row bit; `tau[top] = eq(x_k', top)`; `phi = lam^iota_k` times the lane factor of
  step 2 below.
- *query term* `(s', q)` created at the switch after level `s'`: `f_t = (1, What_t(P))`;
  `tau = (1, What_(x_s')(P), What_(x_s' + 1)(P))`; `phi = zeta_q`, with `P` the field point of the queried
  position `Q_q` of `O_s'` and `What_t` the normalised subspace polynomials of the novel basis
  (`b_i = prod over set bits t of i of What_t`).
- **(0.5)** *out-of-domain term* `(s')` created at a switch after level `s'` into a list-decoded level:
  `f_t = (1 + x_t, x_t)` with `x = x_s'` the out-of-domain point (so it has the form of a link term);
  `tau[top] = (1 + x_a + (top mod 2)) (1 + x_(a+1) + (top div 2)) * prod_(a+2 <= t < d_s') (1 + x_t)` with
  `a = x_s'` (the two digits of `top` are row bits `a` and `a + 1`; row bits from `a + 2` up are 0 on the
  body); `phi = zeta^ood_s'`.

**Row bits.** Level-0 body row `R = k' * 2^18 + c_hi + 4 i`: row bit 0, 1 = bits 5, 6 of `c`; row bit `2 + t` =
bit `t` of the block index; `top = k'`. The reshape (section 6) makes the column index of level `s + 1`
the top `mu_(s+1)` row bits of level `s` and leaves `top` and the lower row bits as the new row.

Verifier procedure:

1. `comb` (section 8), the coefficients `lam^iota_k`, the conjugate points `x^(iota,k)` (25 coordinates,
   127 squarings each, per claim).
2. **Level 0, lane fold** (5 challenges `theta_(0,1..5)`, `theta_(0,1)` binds lane bit 4): each link term
   gets `phi = lam^iota_k * prod_(t<5) ( (1 + th_t)(1 + x_t) + th_t x_t )` with `th_t = theta_(0, 5 - t)` and `x_t`
   the conjugate point's coordinate of lane bit `t`. The carried rows hold the lane fold of the explicit
   coin coefficients (dense, `C_0` values); pad rows are 0.
3. **Switch after level `s`**: add one query term per draw `q` of `Q_s` (with its `zeta_q`; repeats are
   separate terms) and, **(0.5)** if level `s + 1` is list-decoded, the out-of-domain term. The rows of
   level `s` above its body (`K_s - B_s` of them) are **dense**: entry `e` is
   `dense_s[e] + sum_q zeta_q b_(B_s + e)(P_q)` **`+ zeta^ood_s * w_s[B_s + e]`**; they become the carried
   cells of level `s + 1` (column `e div C_(s+1)`, section 6). Also `run` and `sigma2` as in section 4.1.
4. **Fold of level `s + 1`** (`mu` challenges, `theta_1` binds the top column bit): for every term, with
   `x' = x_s - mu` and `f_t` the term's per-bit factors of row bit `x' + t`:

       phi := phi * prod_(t < mu) ( (1 + theta_(mu - t)) * f_t(0) + theta_(mu - t) * f_t(1) ),

   `tau` unchanged, the factors of the lowest `x'` row bits kept. The dense carried cells are folded as a
   `C_(s+1) x 2^mu` matrix; fresh pad rows and unused rows are 0.
5. **End**: expand all terms on the last body (`3 * 2^6 = 192` rows) and add the dense rows: this is `k'`
   (`N_S` entries) of the final check. The final checks 5 and 6 read `G_a[q]` from the opened row of
   `O_(S-1)` and `G2[x]` from the opened row of `W2`.

Cost `[real]`: 256 link terms, `t_0 + t_1 + t_2` query terms and at most 3 out-of-domain terms; per term at
most 18 fold factors and one expansion over 192 rows (`3 x 64` outer product); dense parts
`(K_s - B_s) x t_s` basis values at the three switches. About `2 * 25 * 127` squarings and a few `10^5`
multiplications, plus `nnz(A_T) + nnz(B_T)` for `comb`; counts per profile are in section 5. Independent of
the number of body rows (SPEC's FC-7 holds). Against 0.4 the verifier also has two Merkle multiproofs fewer
(`G_a`, `G2`).

## 6. Reshape map and pad placement (differs from SPEC 3.3; needed because `B_s = 3 * 2^x`)

**Reshape.** The folded vector `v` of level `s-1` has that level's row layout. With `B_(s-1) = 3 * 2^x`
and `m_s = 2^mu` columns, `B_s = 3 * 2^(x-mu)`:

    body index  i = top * 2^x + col * 2^(x-mu) + low     (top < 3, col < 2^mu, low < 2^(x-mu))
        ->  column col, row  top * 2^(x-mu) + low  of O_s;
    rest[e] = v[B_(s-1) + e], 0 <= e < K_(s-1) - B_(s-1)  ->  column e div C_s, row (carried offset) + (e mod C_s).

`rest` is **every row of level `s-1` above its body, in index order, whatever its pad rule**: under rule 1
the pad images then the carried cells; under rule 2 the carried cells, then the unused rows up to `2^p`
(zero in an honest message, but carried like any other cell), then the pad images. So a level that follows
a rule-2 level has `C_s = ceil((2^p + kappa_(s-1) - B_(s-1)) / m_s)`. The same map applies to the kernel,
whose `rest` entries are the dense values of section 5.1 step 3 (zero plus query terms on pad and unused
rows). At the real parameters only the last level uses rule 2, so this case does not occur.

So the column bits of level `s` are the top `mu` bits **below** the sub-instance digit, and
`C_s = ceil((K_(s-1) - B_(s-1)) / m_s)`. The basis factor `b_i = b_(top * 2^x) * b_(col * 2^(x-mu)) * b_low`
keeps the query terms factored. (SPEC's `body_c = v[c B_s, (c+1) B_s)` would mix the digit 3 into the
column index and destroy the factorisation.) Columns fold top bit first:
`fold_theta(cols)[a] = cols[a] + theta (cols[a] + cols[a + m/2])`.

**Pads.** Level `s` has body `[0, B_s)`, `B_s = 3 * 2^x`.
- **Rule 1** (if `kappa_s <= 2^x`): pads at `[B_s, B_s + kappa_s)`, carried at `[B_s + kappa_s, K_s)`,
  `K_s = B_s + kappa_s + C_s`. Pad basis functions are `b_(B_s + j) = What_(x+1) * What_x * b_j`.
- **Rule 2** (otherwise; `[real]` only the last level): carried at `[B_s, B_s + C_s)`, pads at
  `[2^p, 2^p + kappa_s)` with `2^p >= max(B_s + C_s, kappa_s)` minimal, `K_s = 2^p + kappa_s`; rows in
  between are zero. Pad basis functions are `b_(2^p + j) = What_p * b_j`: this is SPEC's proved lemma
  (`affine_highPad_uniform` with `r = p`).

The kernel is zero on pad rows and on the unused rows of rule 2.

### 6.1 INV-7' (replaces SPEC INV-7 at level 0; **new, unproved**; numerical check in `GRIND_PAD_CHECK.md` (b))

> (Level 0 only.) The level-0 domain is the set of positions `[f * 2^17, 2^21)` of the linear standard
> domain of dimension 21, with `f = 6` or `f = 7` (section 2). The pad multiplier of rule 1,
> `What_19 * What_18`, vanishes exactly on the positions `< 2^19` (sixteenths 0..3) and therefore nowhere on
> either domain. With `kappa_0 <= 2^18`, for every set of at most `kappa_0` distinct domain points the map
> from one column's pads to its codeword values at those points is onto.

`GRIND_PAD_CHECK.md` (b) checked the two-factor statement numerically (small fields) for sixteenths 8..15,
7..15, 6..15 and 4..15, so both domains used here are covered by that check, and by nothing stronger.
Levels `s >= 1` keep INV-7 (affine domain); under rule 1 they need the same two-factor statement with
`What_(x+1) * What_x`, which vanishes only on positions `< 2^(x+1) <= 2^d`, outside the affine domain.
The level-0 code is Reed-Solomon on `n_0` distinct points (distance `n_0 - K_0 + 1`), but `n_0` is not a
power of two, which the Lean `RSLevel` does not cover.

## 7. Prover computations in order, with sizes `[real]`

Counts are operations in `K` unless stated. "Flock kernel" = unchanged code of the Apple tree run at
`m = 30` per sub-instance.

| # | step | size |
|---|---|---|
| 1 | witness generation for the 4-in-3 circuit: `z, a, b` per sub-instance, lincheck stripes | 3 x 2^30 bits |
| 2 | sample coins: 163 front coins (162 free), `32 * kappa_0` pad cells, one salt per leaf | by profile; `n_0` salts (19 to 21 MB) |
| 3 | level-0 encode: 32 columns, ambient dimension 21, sixteenths `f`..15 (`f` = 6 or 7 by profile) | `32 * 2^21`-cell buffer; transform on `(16 - f)/16` of it |
| 4 | level-0 leaves and two Merkle trees | `n_0` leaves of 528 bytes |
| 5 | zero-check round 1 (Flock kernel x 3), combine with `eq(tau_hi, k')`, add skip mask `V_S * g` | 3 runs; 64 values out; mask `64 x 64` mult |
| 6 | zero-check rounds 1..24 (Flock kernel x 3 in lockstep), combine, convert `(G(1), G(inf))` to cubic coefficients, add the mask in closed form | 24 rounds; O(1) extra per round |
| 7 | two rounds over `k'` from the three final `(a, b)` pairs | O(1) |
| 8 | capture `S^C` (inside step 5) | 3 x 64 x 128 values |
| 9 | three z-folds at `rho[8..24)` (Flock stripe kernel) | 3 x 2^14 values out, from 3 x 2^30 bits |
| 10 | `comb` (section 8) | `nnz(A_T) + nnz(B_T)` additions; `3 * 2^14` mult |
| 11 | lincheck: 9 masked quadratic rounds on `384 x 128` values | about `3 * 2^15` mult |
| 12 | `S^AB`, `s_hat^iota_v`, `D_k` (128 values), chain `q_k` (127 squarings) | about `4 * 128 * 128` mult and as many Frobenius maps |
| 13 | `W2` **(0.5)**: draw `g2`; encode the `K2` coefficients and `g2` (two columns) on 2,048 points; one tree of 48-byte leaves | 2 x 2,048 cells |
| 14 | `Lambda_iota` byte tables; pair statistics for the level-0 lane rounds: `Pi^iota[l][l'] = sum_b A^iota[b][l] * Lambda_iota(beta_b * eq(x^iota_lane, l'))`, `A^iota` = bit transpose of `S^iota` | `2 * 128 * 32 * 32` mult; transposes `2 * 32 * 128 * 128` bit operations |
| 15 | level-0 lane rounds (5) from `Pi^iota`, the carried rows and the mask | `5 * 2 * 32 * 32` mult |
| 16 | folded message `F[R] = sum_lane eqw_lane(theta_0) M0[R][lane]`, all `K_0` rows | `32 * K_0` multiply-adds; reads 403 MB |
| 17 | folded kernel on the body rows, **materialised** (prover only): `k'[R] = sum_iota Lbar_(iota, c_hi)( eq(x^iota_i, i) eq(x^iota_k, k') )`, `Lbar_(iota, c_hi)(E) = sum_lane eqw_lane(theta_0) Lambda_iota( eq(x^iota_lane, lane) eq(x^iota_c[5..7), c_hi) E )`: four F2-linear maps per claim, 16 byte tables each | `2 * 2^16` tensor mult + `2 * 3 * 2^18 * 16` lookups |
| 18 | level 1: reshape, encode 16 columns on `2^18` points, Merkle. **(0.5)** If level 1 is list-decoded: `y_0 = <v, w_0> + c_1` (one pass over the `K_0` entries of `v`; `w_0[i]` is a product of two half-table entries, `2 * 2^10` values) and `kernel += zeta^ood_0 * w_0` (`K_0` multiply-adds). `PoW(g_q[0])`, queries; add `sum_q zeta_q Bas_0(Q_q)` to the kernel by one transposed transform | `16 * 2^18` cells; `2 K_0` multiplications for the out-of-domain step; `2^(g_q[0])` hashes expected |
| 19 | 4 fold rounds on `16 x K_1` cells (message and kernel), **(0.5)** `PoW(g_f[1])` before each challenge; levels 2, 3 the same at `16 x K_2` and `16 x K_3`, each with its switch (out-of-domain step on `K_1`, `K_2` entries). **(0.5)** The last level's oracle has the `G_a` column: draw `g_a`, encode 17 columns on 2,048 points | about `4 * 2 * 16 * K_1` mult at level 1; `mu_s * 2^(g_f[s])` hashes per level |
| 20 | terminal **(0.5)**: `mu'`, `PoW(g_gamma)`, `u_a`, `u2`, `PoW(g_q[3])`, openings (no blinder oracle is built here any more) | `N_S + K2` cells |

In step 15 the per-pair weights matter: the pairing of two lanes is diagonal only in the lane bits not yet
bound (`REVIEW_OPENSIDE.md` section 1, T4). A dense reference for all of 14 to 17 is `ref_q.py`.

### 7.1 From Flock's kernel outputs to this protocol's front-end messages (the adapter)

Per sub-instance `k' < 3` the Flock run (at `m = 30`, point `r^(30) = (7 constants, r_rand[0..17))`, shared
`z` and `rho_1..rho_24`) yields `P^AB,(k')` and `P^C,(k')` on `Lambda`, per round `(G^(k')_j(1), G^(k')_j(inf))`
with its own running value `c^(k')`, and the final `a^(k'), b^(k')`. With `e_k' = eq(tau_hi, k')`,
`tau_hi = r_rand[17..19)`:

- skip message: `Q_skip(lambda_i) = sum_k' e_k' (P^AB,(k') + P^C,(k'))(lambda_i) + V_S(lambda_i) g(lambda_i)`;
- round `j <= 24`: `G_j(1), G_j(inf) = sum_k' e_k' (...)`, `G_j(0) = sum_k' e_k' (c^(k') + r_j G^(k')_j(1)) / (1 + r_j)`,
  with `r_j` the zero-check point coordinate of the round (Flock's own reconstruction, `zerocheck.rs:1828-1843`);
  `G_j(Y) = G_j(0)(1 + Y) + G_j(1) Y + G_j(inf) Y (1 + Y)`; the unmasked cubic is
  `p(Y) = Epre_j * (1 + r_j + Y) * G_j(Y)`, `Epre_j = prod_(i<j) (1 + r_i + rho_i)`; then add the mask terms
  of PROTOCOL_Q step 4 to its coefficients `(p0, p2, p3)`;
- rounds 25, 26 (over `k'`): the table is `(a^(k'), b^(k'))` for `k' < 3` and `(0, 0)` for `k' = 3`, with
  weights `eq(tau_hi, .)`; a two-variable cubic sumcheck computed directly;
- nothing else of Flock's proof objects is sent: not `round1_c`, not the final evaluations, not the lincheck
  proof.

## 8. Verifier computations about the circuit

Exactly one object, the vector `comb in K^(3 * 2^14)`:

    comb(j, k') = sum_(j', k'') (alpha A_T + B_T)[(j',k''), (j,k')] * eqq(j', k'')  + beta * [(j,k') = pin],
    eqq(j', k'') = L_(j' mod 64)(z) * eq(rho[0..8), j' div 64) * eq(rho[24..26), k''),

i.e. the **transposes of `A_T` and `B_T`** applied to one tensor vector (`L_u` = Lagrange basis of the skip
domain `S`, `rho` = the 26 zero-check challenges). The verifier folds `comb` with the nine lincheck
challenges (`c` bits first, then `k'` bits) to get `w^AB_v` (128 values). It reads the circuit nowhere else.

## 9. Open points

1. **Pinned constants and the skip domain** are Flock's (`zerocheck.rs:1757-1770`: `small_challenges_ghash`,
   `medium_challenges_ghash`; the `phi_8` points). The adapter hands each sub-instance
   `r = (r_skip unused, 7 constants, r_rand[0..17))` and keeps `r_rand[17..19) = tau_hi`.
2. Whether the 64-bank C capture is exposed by `prove_fast_core` at `m = 30` (today it returns the
   128-vector `s_hat_v_c`); if not, the lane banks cost one extra pass or a change in the capture.
3. The ledger of `q_profiles.py` is exact arithmetic on an **unproved** list of terms
   (`PROTOCOL_Q.md` section 7); no independent re-computation of the three profiles exists yet.
4. Flock's zero-check binds its variables in address order (assumed: `y'_0` first); the lincheck order here
   (`c` bits low to high, then `k'`) is ours and free.
5. INV-7' and the two-factor pad statement are unproved (section 6.1), now for two level-0 domains.
6. **(0.5)** Everything about list decoding at later levels is unproved for this protocol (`PROTOCOL_Q.md`
   N13): the composed argument of `evidence/LD_STUDY/gaps/L3_COMPOSED_GAPS.md` has not been written out.
7. **(0.5)** "Every proof at most 436,559 bytes" is met by every one of the simulated query draws, not by
   a worst-case bound over all query sets (section 5 gives both numbers). A prover that must never exceed
   the limit can continue a grind to the next valid nonce, which redraws the queries.
8. **(0.5)** The statement must bind the profile (regimes, radii, query counts, proof-of-work bits): a
   verifier that took any of them from the proof would be unsound.
