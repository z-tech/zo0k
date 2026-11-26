# PROTOCOL_Q: the zero-knowledge protocol for Design Q, message by message (v0.3, 2026-11-23)

**Status.** A specification with an executable reference (`ref_q.py`, tests `test_ref_q.py`). **Nothing
here is proved.** The back end follows the proved protocol of `evidence/G03/SPEC.md` (v3.4) in kind, but on
a profile and a layout that the SPEC and the Lean do not cover. The front end is new. Every step carries
one of three labels:

- **[SPEC n]**: taken from SPEC v3.4 section n, used as written;
- **[Flock file:line]**: taken from Flock as implemented (Apple tree `Layr-Labs/flock-challenge@13f9c4b2`,
  paths under `crates/`), not proved by us;
- **[NEW]**: designed here, unproved; an argument and the open risks follow in section 5.

Conventions and index maps are in `INTERFACES.md` sections 1, 2 and 6 and are not repeated in full.
`[real: ...]` gives the value at 2^18 compressions. The reference runs the same formulas at toy sizes.

---

## 0. Summary

**Statement.** Public: the triple matrices `A_T, B_T` over F2 (on `3 * 2^14` slots `(j, k')`), one pinned
slot, the number `2^16` of triples. Witness: bits `z(j, i, k')`. Relation: for every triple `i` and every
row, `(A_T z_i)(row) * (B_T z_i)(row) = z_i(row)`, and the pinned slot is 1.

**Shape.** Seven phases, one transcript:

1. Commit `O_0` (packed witness, 32 lanes, rows stacked by sub-instance, pad rows, and 163 coin cells).
2. Masked zero-check: Flock's zero-check with univariate skip on **one** instance of `2^18` blocks whose
   last quarter is zero; the C claim stays at the zero-check point; all messages masked; no evaluation is
   revealed.
3. Product gadget: two masked values `T, U`.
4. Masked lincheck: a 9-round quadratic sumcheck over the cell index of a triple, masked like a SPEC fold
   stage. No vector `z_partial` is sent.
5. Link from bit-level claims to the packed cells: a Horner chain of 127 squares in the auxiliary word
   `W2`, certified by one batched squaring check that reveals one masked value `z_sq`.
6. One hidden linear claim `<msg1, sigma1> + <msg2, sigma2> = mu`.
7. SPEC's back end: masked level-0 fold over the 32 lanes, code switch, three more levels, blinded terminal;
   16 bits of proof-of-work before each of the four query rounds.

**Verifier checks, in full** (section 3): shape checks; four proof-of-work checks; Merkle openings of every
opened row; and three equations at the end (final linear check, `u_a` against `G_a`, `u2` against `G2`).
Everything else is recomputation of public values.

**New unproved steps** (section 5): N1 packed relation and layout; N2 masked skip round; N3 sum-zero cubic
mask with a hidden constant; N4 the three-cell product gadget; N5 masked lincheck on triples with the pin;
N6 trace-dual Horner link; N7 the batched squaring check; N8 the F2-linear kernel in the back end; N9 pads
above a body `3 * 2^x` and the level-0 union domain; N10 reshape map; N11 the profile (rate 0.6, carried
coins, proof-of-work accounting); N12 the prover's split into three sub-instance runs.

---

## 1. Parameters

| symbol | meaning | `[real]` | reference default |
|---|---|---|---|
| `KS` | skip bits; `S` = skip domain, `Lambda` = second domain, `|S| = |Lambda| = 2^KS` | 6 | 2 or 3 |
| `VH = 7 - KS` | multilinear variables inside a cell | 1 | 5 or 4 |
| `CB` | cell-index bits per block (`2^CB` cells, `128 * 2^CB` slots) | 7 | 2 or 3 |
| `NB` | block (triple) index bits | 16 | 1 or 2 |
| `L = VH + CB + NB + 2` | multilinear zero-check rounds | 26 | 10 to 12 |
| `NPIN` | pinned (constant) coordinates of the zero-check point | 7 | 7 |
| `L2 = CB + 2` | lincheck rounds | 9 | 4 or 5 |
| `LB` | lane bits, `m_0 = 2^LB` columns | 5 | 1 or 2 |
| levels | INTERFACES section 5 | 4 | 2 or 3 |

`S` and `Lambda`: Flock's `phi_8` points `0..63` and `64..127` **[Flock flock-core/src/zerocheck.rs:1783-1809,
zerocheck/multilinear.rs:615,638]**; the reference uses the field elements with integer value `0..2^KS - 1` and
`2^KS..2^(KS+1) - 1`. Pinned constants: Flock's **[Flock flock-core/src/zerocheck/univariate_skip_optimized.rs:281,317]**;
the reference finds seven constants by a seeded search and checks that the 128 values `eq(pins, w)` are an
F2-basis of `K`.

Multilinear variables, LSB first: `VH` bits of the bit index inside the cell, `CB` cell bits, `NB` block
bits, 2 sub-instance bits. `L_u` denotes the Lagrange basis of `S`; `V_S(X) = prod_(s in S) (X - s)`. For a
table `f` on bit indices, `f^(lambda, y')` is its extension, univariate of degree `< 2^KS` in the skip
index and multilinear in `y'`.

Derived tables of a witness: `a = A z`, `b = B z` (bits). Sub-instance 3 is zero in `z, a, b`.

## 2. The protocol

Prover randomness is listed where it is drawn. All coins are uniform in `K` and independent. Challenges
are uniform in `K` (zero allowed), drawn by Fiat-Shamir from everything absorbed before.

### Step 1. Commit `O_0`  **[SPEC 3.3, 6 round 1; layout NEW N1, N9]**

Coins: `g_0..g_(2^KS - 1)`; zero-check mask coins (`3L`); `rho1, rho2`; lincheck mask coins (`2 L2`);
pads `p_0` (`kappa_0` rows of `m_0` cells); one 16-byte salt per leaf.
Message: the roots of `O_0 = Enc_0(M0)`, with `M0` = body (packed witness) | pad rows | carried rows
holding the coins and `pi = rho1 * rho2` (INTERFACES section 2). The level-0 code is evaluated on a union of
two cosets of the linear standard domain, so SPEC INV-7 is replaced by INV-7' at this level only (N9). `[real: 786,709 rows x 32]`

### Step 2. Zero-check point  **[Flock zerocheck.rs:1757-1770]**

Challenge `r_rand in K^(L - NPIN)`. The zero-check point is `r = (pins, r_rand) in K^L`. (Flock also draws
six values `r_skip` that its protocol does not use; they are not drawn here.)

### Step 3. Masked skip round  **[Flock zerocheck.rs:1772-1809 for the unmasked round; mask NEW N2]**

Define, for `lambda in K`,

    Comb(lambda) = sum_(y') eq(r, y') * [ a^(lambda, y') b^(lambda, y') + z^(lambda, y') ].

For a satisfying witness `Comb` vanishes on `S`; its degree is at most `2^(KS+1) - 2`.
Message: `Q_skip(lambda_i) = Comb(lambda_i) + V_S(lambda_i) g(lambda_i)` for the `2^KS` points `lambda_i`
of `Lambda`, where `g(X) = sum_t g_t X^t`. `[real: 64 cells]`
Challenge `z`.
Verifier: `run := Q_skip(z)`, the value at `z` of the polynomial of degree `< 2^(KS+1)` that is zero on `S`
and takes the sent values on `Lambda`.

Flock sends `P^AB` and `P^C` on `Lambda` separately and derives `c^(z, r)` from `P^C`. Here only the sum is
sent, masked, and the C value `V^C := z^(z, r) = P^C(z)` stays hidden.

### Step 4. `L` masked cubic rounds  **[Flock zerocheck.rs:1811-1857 for the unmasked rounds; mask NEW N3]**

The polynomial being summed over `y' in {0,1}^L` is

    Q(Y) = eq(r, Y) a^(z, Y) b^(z, Y) + M(Y) + H * Y_1 Y_2 ... Y_L,
    M(Y) = tail + sum_(j=1..L) s_j(Y_j) prod_(l>j) Y_l,
    s_1(Y) = m_(1,2) (Y^2 + Y) + m_(1,3) (Y^3 + Y),    s_j(Y) = m_(j,1) Y + m_(j,2) Y^2 + m_(j,3) Y^3  (j >= 2),
    H = V^C + V_S(z) g(z)        (hidden; never sent).

`sum_(y') M(y') = 0` for every value of the coins (characteristic 2 and `s_1(1) = 0`), and
`sum_(y') Q(y') = P^AB(z) + H = Comb(z) + V_S(z) g(z) = Q_skip(z)`.

Round `j = 1..L` (binds `Y_j`; challenges so far `rho_1..rho_(j-1)`): the round polynomial is
`h_j(Y) = sum_(b in {0,1}^(L-j)) Q(rho_<j, Y, b) = c0 + c1 Y + c2 Y^2 + c3 Y^3`.
Message: `(c0, c2, c3)`. In terms of the unmasked coefficients `(p0, p1, p2, p3)` of
`sum_b eq * a^ * b^`:

    c0 = p0 + ( s_(j+1)(1) if j < L, tail if j = L ),     c2 = p2 + coefficient of Y^2 in s_j,     c3 = p3 + coefficient of Y^3 in s_j.

The hidden constant `H` and the earlier masks enter only `c1`, which is not sent.
Challenge `rho_j`. Verifier: `c1 := run + c2 + c3`; `run := c0 + c1 rho_j + c2 rho_j^2 + c3 rho_j^3`.

After round `L`: `run_zc := run`. Honest values `a := a^(z, rho)`, `b := b^(z, rho)`, and

    E a b + M(rho) + P_rho * ( V^C + V_S(z) g(z) ) = run_zc,        E = eq(r, rho),  P_rho = prod_j rho_j.      (*)

Flock sends `a, b` (and `c`) in the clear here **[Flock zerocheck.rs:1846-1866]**; this protocol sends nothing.

### Step 5. Product gadget  **[SPEC 4 "Product gadget", modified: NEW N4]**

Challenge `lambda`. Message: `T = rho1 + lambda a`, `U = rho2 + lambda b`. `[2 cells]`

Since `(T + rho1)(U + rho2) = lambda^2 a b`, relation (*) times `lambda^2` is linear in the committed cells:

    R1:  E pi + E U rho1 + E T rho2 + lambda^2 M(rho) + lambda^2 P_rho V_S(z) g(z) + lambda^2 P_rho V^C  =  lambda^2 run_zc + E T U.

SPEC's fourth gadget cell `sigma = rho1 b + rho2 a` is not needed in characteristic 2 (`T rho2 + U rho1`
plays its part), so no oracle has to be sent between the zero-check and `lambda`. `rho1, rho2, pi` sit in
`O_0`.

### Step 6. Masked lincheck on triples  **[Flock flock-core/src/lincheck.rs:2212-2262 for the unmasked reduction; SPEC 5 for the mask; NEW N5]**

Challenges `alpha`, then `beta`.
Public vector, for a triple slot `(j, k')`:

    comb(j, k') = sum_(j', k'') (alpha A_T + B_T)[(j', k''), (j, k')] eqq(j', k'') + beta [ (j, k') = pin ],
    eqq(j', k'') = L_(j' mod 2^KS)(z) * eq(rho[0..VH+CB), j' div 2^KS) * eq(rho[L-2..L), k'').

With `zv(j, k') = sum_i eq(rho_blk, i) z(j, i, k')` (`rho_blk` = the `NB` zero-check challenges on the
block index): `sum_(j,k') comb zv = alpha a + b + beta`, the last term because the pinned slot is 1 in every
triple.

Write `(j, k') = (v, x)` with `v < 128` the bit in the cell and `x = c + 2^CB k'`. The sumcheck runs over
the `L2` bits of `x` (cell bits low to high, then sub-instance bits), on

    G(X) = sum_v comb(v, X) zv(v, X) + M^L(X) + H^L * X_1 ... X_L2,       H^L = alpha a + b   (hidden),
    M^L = tail^L + sum_j s^L_j(X_j) prod_(l>j) X_l,   s^L_1 = m^L_1 (Y^2 + Y),   s^L_j = m^L_(j,1) Y + m^L_(j,2) Y^2.

`sum_x G(x) = beta`. Verifier: `run := beta`.
Round `j = 1..L2`: message `(c0, c2)` of the round polynomial, with
`c0 = f0 + ( s^L_(j+1)(1) or tail^L )`, `c2 = f2 + ( m^L_1 or m^L_(j,2) )` (**[SPEC 5 SM2, SM3]**).
Challenge `rL_j`. Verifier: `c1 := run + c2`; `run := c0 + c1 rL_j + c2 rL_j^2`.

After round `L2`: `run_lc := run`; `w^AB_v := comb(v, rL)` (public, 128 values); the hidden bit-level value
`V^AB := sum_v w^AB_v zv(v, rL)`; and, times `lambda`,

    R2:  lambda V^AB + lambda M^L(rL) + P_L alpha rho1 + P_L rho2  =  lambda run_lc + P_L (alpha T + U),      P_L = prod_j rL_j.

Flock's `z_partial` (64 evaluations) and its extra challenge `r_inner_skip` **[Flock lincheck.rs:2272-2294]**
are not used: the link of step 7 accepts any bit weights `w_v`.

### Step 7. Batching, link chain, `W2`  **[NEW N6; W2 as SPEC 3.2, 3.3 with other contents]**

Challenge `eta`. The two relations are batched as `R1 + eta R2`. Its bit-level part is

    V_tot = c_C V^C + c_AB V^AB,      c_C = lambda^2 P_rho,   c_AB = eta lambda,
    V^iota = sum_(cell, v) w^iota_v eq(x^iota, cell) bit_v(Z_cell)        (iota in {C, AB}),

with `x^C` = the coordinates of `r` on (cell, block, sub-instance), `w^C_v = L_(v mod 2^KS)(z) eq(r[0..VH), v div 2^KS)`,
`x^AB = (rL[0..CB), rho_blk, rL[CB..CB+2))`.

**Trace-dual identity.** With `bit_v(Z) = Tr(beta*_v Z)` and `W(cell, v) := sum_iota c_iota w^iota_v eq(x^iota, cell)`:

    V_tot = sum_(k=0..127) D_k^(2^k),      D_k := sum_cell kappa_k(cell) Z_cell,      kappa_k(cell) := sum_v beta*_v Frob^-k( W(cell, v) ).

Each `D_k` is **K-linear** in the committed cells. Horner chain, for `k = 127, 126, .., 1` (with `q_128 := 0`):

    h_k := q_(k+1) + D_k,      q_k := h_k^2;        then  V_tot = q_1 + D_0.

Coins: `rho_sq`; fold-mask coins `M_s` (`2 mu_s` per level); pads `p2` (`kappa2`); salts.
Message: the root of `W2 = Enc_2( p2 | rho_sq, s_sq, q_1, .., q_127 | M_0 | .. | M_(S-1) )`, `s_sq = rho_sq^2`,
pad-first. `[real: K2 = 274 coefficients, 2,048 points]`

### Step 8. Batched squaring check  **[NEW N7; the squaring identity is Lean Q01-Q05 / A01-A03 per PACKING_STUDY section 2]**

Challenge `mu`. Message: `z_sq = rho_sq + sum_(k=1..127) mu^k h_k`. `[1 cell]`
Challenge `eta'`. Two more hidden linear relations:

    BL:  rho_sq + sum_(k=1..127) mu^k ( q_(k+1) + D_k )  =  z_sq
    BS:  s_sq  + sum_(k=1..127) mu^(2k) q_k              =  z_sq^2

### Step 9. The hidden linear claim  **[SPEC 4 "Batched claim" in form; contents NEW]**

`Main := (R1 + eta R2 with V_tot replaced by q_1 + D_0)`. The claim is `Main + eta' BL + eta'^2 BS`:

    <msg1, sigma1> + <msg2, sigma2> = mu_hlc.

- `sigma1` on a body cell: `sum_(k=0..127) chi_k kappa_k(cell)`, `chi_0 = 1`, `chi_k = eta' mu^k`. Equivalently
  `Lambda_C(eq(x^C, cell)) + Lambda_AB(eq(x^AB, cell))` with the F2-linear maps
  `Lambda_iota(X) = sum_k chi_k Frob^-k(c_iota X) * sum_v beta*_v Frob^-k(w^iota_v)`.
- `sigma1` on the coins:

  | coin | coefficient |
  |---|---|
  | `g_t` | `lambda^2 P_rho V_S(z) z^t` |
  | `m_(1,2)` | `lambda^2 (rho_1^2 + rho_1) prod_(l>1) rho_l` |
  | `m_(1,3)` | `lambda^2 (rho_1^3 + rho_1) prod_(l>1) rho_l` |
  | `m_(j,e)`, `j >= 2` | `lambda^2 rho_j^e prod_(l>j) rho_l` |
  | `tail` | `lambda^2` |
  | `rho1` | `E U + eta P_L alpha` |
  | `rho2` | `E T + eta P_L` |
  | `pi` | `E` |
  | `m^L_1` | `eta lambda (rL_1^2 + rL_1) prod_(l>1) rL_l` |
  | `m^L_(j,1)`, `m^L_(j,2)`, `j >= 2` | `eta lambda rL_j prod_(l>j) rL_l`, `eta lambda rL_j^2 prod_(l>j) rL_l` |
  | `tail^L` | `eta lambda` |

- `sigma1 = 0` on pad rows and unused cells.
- `sigma2`: `rho_sq -> eta'`; `s_sq -> eta'^2`; `q_k -> [k = 1] + [k >= 2] eta' mu^(k-1) + eta'^2 mu^(2k)`;
  **zero on every fold-mask coin and on every pad** (SPEC INV-1).
- `mu_hlc = lambda^2 run_zc + E T U + eta ( lambda run_lc + P_L (alpha T + U) ) + eta' z_sq + eta'^2 z_sq^2`.

This is `hlc()` in `ref_q.py`; the prover asserts the identity on honest runs.

### Steps 10 to 12. Levels  **[SPEC 5, 6, 7.1; N8 to N11 for what differs]**

`run := mu_hlc`, `F := M0`, `k := sigma1` (as a `K_0 x m_0` matrix), `sigma2` as above. For `s = 0..S-1`:

- **Fold rounds** `j = 1..mu_s` **[SPEC 5 stage polynomial, SM1-SM3]**: message `(c0, c2)` of
  `h_j(Y) = sum_(a < m/2) <F_a + Y(F_a + F_(a+m/2)), k_a + Y(k_a + k_(a+m/2))>` plus the mask terms
  (`c0 += s_(j+1)(1)` or `tail`; `c2 += m_1` or `m_(j,2)`) with the stage's coins `M_s` from `W2`; the hidden
  constant `<f2, sigma2> * prod theta * Y` enters only `c1`. Challenge `theta_(s,j)`. Verifier:
  `c1 := run + c2`; `run := c0 + c1 theta + c2 theta^2`. Both sides fold `k`; the prover folds `F`.
  Level 0 binds the lane bits, top bit first `[real: 5 rounds]`.
- **`sigma2` update** **[SPEC 5 "After the stage's folds"]**: `sigma2 := (prod_j theta_j) sigma2 + coeff(M_s(theta))`.
  `v := F` (one column, `K_s` entries), `k' := k`.
- **Switch** (`s < S-1`) **[SPEC 5 "Switch"; reshape N10]**: coins `p_(s+1)`, salts. Message: root of
  `O_(s+1) = Enc_(s+1)(reshape(v) with fresh pads)`. **Proof-of-work** `[16 bits]`. Challenge
  `Q_s` (`t_s` positions, with replacement), then `zeta_s in K^(t_s)`.
  `z_q := sum_c eqw_c(theta_s) O_s[Q_q][c]`; `run += sum_q zeta_q z_q`;
  `k := reshape( k' + sum_q zeta_q Bas_s(Q_q) )` with zero on the fresh pads.

### Step 13. Blinded terminal  **[SPEC 5 "Blinded terminal", 7.1, 7.2]**

Coins `g_a in K^(N_S)`, `g2 in K^(K2)`. Message: roots of `G_a = Enc_(S-1)(g_a)`, `G2 = Enc_2(g2)`, and
`mu' = <g_a, k'> + <g2, sigma2>`. Challenge `gamma`. Message: `u_a = g_a + gamma v`, `u2 = g2 + gamma f2`
(`f2` = all `K2` coefficients of `W2`, pads included). **Proof-of-work.** Challenge `Q_(S-1)`, then `S2`
(`t2` positions of the `W2` domain). Openings: rows of `O_s` at the distinct positions of `Q_s` for every
`s`; `G_a` at `Q_(S-1)`; `W2` and `G2` at `S2`; salts and Merkle paths.

## 3. The verifier, in full

Input: the statement, the proof. It replays the transcript (INTERFACES section 4) and rejects on:

1. **Shape**: a message of the wrong length, a cell that is not a 16-byte field element, opened positions
   that are not exactly the distinct positions of the derived query sets.
2. **Proof-of-work**: each of the `S` nonces, at its transcript position.
3. **Merkle**: every opened row of `O_s` against the root(s) of `O_s`; `G_a`, `W2`, `G2` cells against
   their roots; leaves are `row || salt`.
4. **Final linear check** **[SPEC 7.2]**: `<u_a, k'> + <u2, sigma2> = mu' + gamma * run`.
5. **Terminal consistency of `u_a`**: for every `q in Q_(S-1)`: `<u_a, Bas_(S-1)(q)> = G_a[q] + gamma z_q`.
6. **Terminal consistency of `u2`**: for every `x in S2`: `<u2, Bas_2(x)> = G2[x] + gamma W2[x]`.

Recomputed along the way (no check attached): `Q_skip(z)`; `run_zc` from the `L` cubic rounds; `run_lc`
from `beta` and the `L2` quadratic rounds; `comb` and `w^AB`; `w^C`, the points, `Lambda_iota`; `sigma1`,
`sigma2`, `mu_hlc`; per level: `run`, the folded kernel, `sigma2`, `z_q`, the next kernel.

There is deliberately **no** separate check of the zero-check end value, of the lincheck end value or of
the squaring identity: all three are inside the single linear claim, because their inputs are hidden.

**What the verifier computes about the circuit:** only `comb`, i.e. `A_T^T eqq` and `B_T^T eqq` for the one
tensor vector `eqq` (step 6), plus `beta` at the pinned slot. Cost `nnz(A_T) + nnz(B_T)`.

## 4. Completeness

`ref_q.py` asserts on every honest run: `sum_v w^C_v s^C_v = z^(z, r)`; the chain identity
`q_1 + D_0 = c_C V^C + c_AB V^AB`; and the hidden linear claim of step 9. The back end is complete by
SPEC 11 once the claim holds. Tests T1 (section 8).

## 5. The new steps: argument for soundness, for zero knowledge, and open risks

Throughout, `D1` is the unique decoding of `O_0` (cells and coins), `D2` that of `W2`; "decoded" values may
be malicious. Soundness arguments are sketches in the round-by-round style of SPEC 8.

**N1. Packed relation and layout.** The witness extracted is the bit decomposition of the decoded body
cells (every cell is the packing of 128 bits: Lean K08 `coordinate_complete` per PACKING_STUDY 1.1).
`a, b` are not committed: they are *defined* as `A z, B z`, so the zero-check is a statement about `z`
alone and no "a = A z" consistency can fail. Sub-instance 3 is defined as zero and has empty rows.
*Risk:* the statement, the extractor's `wpart` and `sigma1` must share one index map (SPEC 8.4); the packed
capstone does not exist (PACKING_STUDY section 0: "new theorem").

**N2. Masked skip round.** *Soundness.* For a non-satisfying `z`, some `Comb(s)`, `s in S`, is a non-zero
multilinear polynomial in `r_rand` (this uses that the 128 values `eq(pins, .)` are F2-independent and that
`a b + z` is a bit; Flock paper App. A, not proved by us), so `Comb` does not vanish on `S` except with
probability `(L - NPIN)/|K|`. The sent values and the decoded `g'` define `Qhat + V_S g'`, of degree
`< 2^(KS+1)` and vanishing on `S` for **every** `g'`; it differs from `Comb` and agrees with it at no more
than `2^(KS+1) - 1` points `z`. No extra challenge (`epsilon` of SPEC 4) is needed because the mask
vanishes on `S` structurally. *Zero knowledge.* `g -> (V_S(lambda_i) g(lambda_i))_i` is a bijection of
`K^(2^KS)` (`V_S != 0` on `Lambda`), so the message is uniform; `g(z)` is never revealed. *Risks:* relies
on Flock's pinned-constant lemma; `C_0` dense carried cells in `O_0`.

**N3. Sum-zero cubic mask with hidden constant.** *Soundness.* `sum_b M'(b) = 0` for every decoded coin
vector (the same computation as SPEC SM1 with one more monomial; the constraint `s_1(1) = 0` is built into
the parametrisation), so the claim after `z` is the unmasked one plus the fixed hidden `H'`; each round is
a degree-3 polynomial identity test, `3/|K|`. The hidden constant is handled as SPEC 5 handles `c_s`:
it is a function of `D1` and earlier challenges, fixed before the round's challenge. *Zero knowledge.*
The sent `(c0, c2, c3)` are translations of `(s_(j+1)(1) or tail, m_(j,2), m_(j,3))`, a bijection of the
`3L` coins that does not depend on the challenges (SM3 with one more column); `H` and the earlier masks
touch only the unsent `c1`. *Risk:* the proved front mask of SPEC 4 is the non-sum-zero one with `mu~`
and `epsilon`; this variant is new. The fallback is SPEC's mask (one more message and challenge).

**N4. Three-cell product gadget.** *Soundness.* Let `Delta` be the defect of (*) computed from decoded
data and `d = rho1' rho2' + pi'`. If `T, U` are consistent with `a, b` (enforced by N5, where `a, b` enter
through `T + rho1'`, `U + rho2'`), then R1 is `lambda^2 Delta + E d = 0`. `Delta, E, d` are fixed before
`lambda`, so a false (*) survives for at most one value of `lambda^2`, plus `lambda = 0`: `2/|K|`.
*Zero knowledge.* `T, U` are translations of `rho1, rho2`; `pi` is never opened except through pad-masked
rows and blinded terminal values, like any other cell. *Risks:* differs from the proved gadget (which
commits `sigma` in `W2` before `lambda` and proves `T = rho1 + lambda a` as its own linear claim); here
`a, b` are tied to `T, U` only through the lincheck that follows, so the order `lambda`, `(T, U)`,
`alpha` is load-bearing. Fallback: SPEC's gadget with a second auxiliary word sent before `lambda`
(about 35 KB more proof; choice C3).

**N5. Masked lincheck on triples with the pin.** *Soundness.* Before the rounds the claim is
`alpha (a + a*) + (b + b*) + beta (pinval + 1) = 0` with `a* = (T + rho1')/lambda` etc. and
`pinval = z^(pin; rho_blk)`: a non-zero linear form in `(alpha, beta)` holds with probability `1/|K|`.
`pinval != 1` unless all pinned slots are 1, up to one bad value per block-index challenge of step 4 (so
those `NB` rounds are charged `4/|K|`). The rounds are a degree-2 sumcheck with a sum-zero mask and a
hidden constant, exactly the shape of a SPEC fold stage (SM1, Theorem F^sm without the code part):
`2/|K|` each. *Zero knowledge.* SM3 bijection on the `2 L2` coins. *Risks:* the pin handles one constant
slot per triple; a circuit with several constants needs `beta` powers. The all-zero triple satisfies every
product row, so the pin is the only thing that excludes it (test T2).

**N6. Trace-dual Horner link.** The identity `V_tot = sum_k D_k^(2^k)` is exact algebra for arbitrary cells
(additivity of Frobenius; checked on every honest run, and in the toy checks T5 to T7 of PACKING_STUDY for
the unbatched form). It needs no tensor structure of the weights, which is why the lincheck can stop at the
cell boundary. *Soundness* comes from N7. *Zero knowledge.* The `q_k` and `D_k` are never revealed.
*Risks:* PACKING_STUDY's design O2 used 128 masked responses; this variant (hidden `D_k`, 127 committed
squares, one revealed value) is new and unreviewed. The kernel becomes F2-linear in `eq` (N8).

**N7. Batched squaring check.** *Soundness.* Decoded `x_0 = rho_sq'`, `y_0 = s_sq'`, `x_k = q'_(k+1) + D'_k`,
`y_k = q'_k` are fixed before `mu`. If BL and BS both hold then `sum_(k=0..127) mu^(2k) (y_k + x_k^2) = 0`;
`mu -> mu^2` is a bijection, so a wrong square survives for at most 127 values of `mu`. With all squares
right, `q'_1 + D'_0 = V_tot` exactly. The three relations are then batched by `(1, eta', eta'^2)`:
`2/|K|`. *Zero knowledge.* `z_sq` is a translation of `rho_sq`. *Risk:* `rho_sq` must be used nowhere else;
it is not.

**N8. F2-linear kernel in the back end.** The back end needs only a public vector `sigma1`; its soundness
and privacy blocks do not use any structure of the kernel. `Lambda_iota` is not K-linear, but because `eq`
has F2 coefficients, `Frob^-k(eq(x, cell)) = eq(Frob^-k(x), cell)`, so
`sigma1(cell) = sum_iota sum_(k<128) lam^iota_k eq(Frob^-k(x^iota), cell)`: a sum of 256 K-tensors. The
verifier's factored path (SPEC 12.4) therefore applies with 256 link terms (INTERFACES 5.1; test T5), and
its work does not grow with the number of body rows. The prover materialises the kernel after the lane
fold instead. (v0.2 of this note said the verifier had to materialise it; corrected.) *Risk:* the factored
verifier is specified but only its identity, not its fold bookkeeping, is exercised by the reference,
which is dense.

**N9. Pads above a body `3 * 2^x`; level-0 union domain.** Rule 1 puts the pads at `B_s + j`; their basis
functions are `What_(x+1) What_x b_j` (`j < 2^x`), so the pad map is `diag(multiplier) * (b_j(point))`, and
it is onto for at most `kappa_s <= 2^x` distinct points on which the multiplier does not vanish. The
multiplier vanishes exactly on ambient positions `< 2^(x+1)`: outside the affine domain at levels `>= 1`,
and outside sixteenths 6..15 at level 0. Numerical check for the level-0 union domains:
`DESIGN_Q_CHECK/GRIND_PAD_CHECK.md` (b). Rule 2 (aligned block `2^p + j`) is SPEC's proved lemma and is
used where `kappa_s > 2^x`. *Risks:* (i) the two-factor statement and INV-7' are unproved; (ii) `n_0` is
not a power of two (Lean `RSLevel` does not cover it); (iii) **the shape in `q_sizes2.py` put 118 pads
above a body of 192 at the last level, where the two-factor argument fails; corrected here to rule 2
(`K_3 = 371`)**.

**N10. Reshape map.** A bijection of message positions (INTERFACES section 6), chosen so that the basis
factorises along the column bits. Correctness needs only that prover, verifier and extractor use the same
map. *Risk:* differs from the Lean LAY-DP map; `basis_block_factor` must be restated with the digit
`top < 3`.

**N11. Profile and proof-of-work.** Level-0 rate 0.6, `mu_0 = 5`, `C_0 = 6` carried rows, unique decoding,
`lambda_q = 87` with 16 bits of proof-of-work credited to each of the four query terms and to nothing else
(`q_shape.py`). *Risks:* not a SPEC profile; the ledger is hand-assembled (section 7); soundness of
proof-of-work is a statement about the compiled protocol; margin 0.81 bit.

**N12. Three sub-instance runs.** The prover obtains every unmasked message of the padded instance as the
`eq(tau_hi, k')`-weighted sum of the three sub-instances' messages (`tau_hi` = last two coordinates of `r`),
then two rounds over `k'` from the three final `(a, b)` pairs. This is a way to compute the honest
messages, so it cannot affect soundness or zero knowledge **if** it is exact. The reference does not
implement the split (it runs the padded instance directly). *Risk:* an implementation error here is a
completeness bug, not a security bug; the lockstep adapter is measured only without masks (`DESIGN_Q.md` 3b).

## 6. Zero knowledge (honest verifier), assembled

Core vector, in triangular order of the coins that make each block uniform:

| block of the view | coins | map |
|---|---|---|
| skip message | `g` | bijection (N2) |
| zero-check `(c0, c2, c3)` | zero-check mask | bijection (N3) |
| `T, U` | `rho1, rho2` | translation (N4) |
| lincheck `(c0, c2)` | lincheck mask | bijection (N5, SM3) |
| `z_sq` | `rho_sq` | translation (N7) |
| rows of `O_s` at the distinct `Q_s` | `p_s` | onto (PAD(s): SPEC 3.3 for rule 2, N9 for rule 1) |
| fold `(c0, c2)` of stage `s` | `M_s` | bijection (SPEC SM3) |
| `W2` at the distinct `S2` | `p2` | onto (SPEC 3.3, pad-first) |
| `u_a`, `u2` | `g_a`, `g2` | translation |

Every other cell the verifier reads (`G_a` at `Q_(S-1)`, `G2` at `S2`, `mu'`) is a function of the core
vector and the challenges (SPEC 7.4, 9). Budgets: `|set Q_s| <= kappa_s`, `|set S2| <= kappa2`. The
simulator samples the core vector uniformly and computes the rest with the verifier's code (`simulate()` in
`ref_q.py`). `pi = rho1 rho2` and `s_sq = rho_sq^2` are not coins; they are cells whose only exposure is
through pad-masked rows and blinded terminal values. Tests T4.

**Not zero knowledge without:** salted leaves at every oracle (SPEC 17); fresh pads and coins; queries
confined to the listed sets. Compiled (Fiat-Shamir, Merkle) privacy is not claimed.

## 7. Error ledger (per round, numerators over `|K| = 2^128`)

| round | numerator | source |
|---|---:|---|
| `r_rand` | `L - NPIN` = 19 | N2 / Flock App. A (also pays for extraction) |
| `z` | `2^(KS+1) - 1` = 127 | N2 |
| `rho_j` | 3 each, 4 on the `NB` block rounds: 78 + 16 | N3, N5 |
| `lambda` | 2 | N4 |
| `alpha`, `beta` | 1 each | N5 |
| `rL_j` | 2 each: 18 | N5 |
| `eta` | 1 | batching |
| `mu` | 127 | N7 |
| `eta'` | 2 | N7 |
| fold, switch, `gamma`, terminal | as SPEC 8.3 | FOLD, SWITCH, GAMMA, TERM |

Front end total `392 / 2^128`, about `2^-119.4`: negligible against the query terms. The whole ledger is in
`q_shape.py` (an estimate).

## 8. Reference implementation and tests

`ref_q.py`: exact `GF(2^128)` (polynomial basis, modulus `x^128 + x^7 + x^2 + x + 1`), all steps above with
masks on, dense kernels, SHA-256 transcript and Merkle trees, toy query counts and proof-of-work.
`test_ref_q.py`: T1 honest proofs (two shapes, both pad rules), T2 false witnesses, T3 tampered messages,
T4 zero-knowledge smoke tests (simulator accepted; rank test; negative controls). Results: `test_ref_q.out`.

Differences between the reference and the real protocol (none changes a formula): toy sizes; the skip
domain and pinned constants are stand-ins for Flock's; SHA-256 instead of BLAKE3; full Merkle paths, one
tree per oracle (level 0 has two trees in the real layout); index sampling by 64 bits mod `n` from separate
squeezes; the three-run split of N12 is not exercised; no decoder or extractor is implemented.
