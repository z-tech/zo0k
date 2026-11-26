# OPENSIDE_DESIGN: Bizook's open-side kernels on the T44 layout (design for independent review; no code)

Date 2026-11-23. **Design only.** Nothing here is implemented; nothing is proved. Packed Bizook (`B^pk`), the tight layout, the zero-column commitment, the masked-C claim, the trace-dual link and every shortcut below are **UNPROVED** and must be reviewed before any code is written. Labels: **[S]** read in a source (file:line), **[M]** measured here, **[C]** SPEC generator, **[N]** counted work, **[E]** estimate, **[D]** derived in this note (the review targets), **[U]** unverified or open.
Scratch (reading and micro-measurements only): `/private/tmp/flock_apple` (Apple-silicon tree `Layr-Labs/flock-challenge@13f9c4b2`), `/private/tmp/bpk_apple` (scratch copy of the prototype crate with that tree's `flock-core`). New files: this note, `openside_proofsize.py` + `.out`.
Context to keep in mind: the track's trusted verifier only accepts Flock proofs, so "beating Flock on the Apple track" is a comparison on this machine, not a submission; the 500,000-byte limit is therefore a reference constraint (section 6).

## 0. Summary and what the peer hints turned out to be

- **(i) sigma1 is a sum of tensors: partly true.** The value-type claims (AB and masked C) have kernels `eq(x_blk) (x) u_cell`, rank 1 each. The link-type operand is `Lambda(eq(x_blk) * u_cell)` with `Lambda` only F2-linear, which is **not** low-rank over K (Frobenius twists, rank up to 128). It still never needs a 2^25-position vector: by F2-linearity `Lambda(eq_blk * u_j) = sum_b eps_b(blk) * W[b][j]` with `eps_b(blk)` the b-th bit of `eq_blk` and `W[b][j] = Lambda(beta_b * u_j)` a **128 x 88 table**. Level-0 messages then depend on the witness only through the 128 x 88 statistics `A[b][j] = sum_blk eps_b(blk) Z[blk][j]`, which are **transposes of the ring-switch statistics the front end already produces** (lincheck's `z_vec`, zero-check's captured `s_hat_v`). This is exactly what the Apple tree does (section 1).
- **(ii) the fold cost `4 K0 (m-1)` disappears**: the six column rounds' messages come from the small statistics; the witness is streamed **once** with fixed scalars (44 mul-adds per row, 0.042 s [E]) to produce the folded vector for level 1. Caution [M]: the Apple tree's NEON constant-multiplier kernel (`ghash_mul_const_vec2_neon`) is **slower** than plain `operator*` in a naive mul-add loop here (3.05 vs 1.82 ns/cell); only the dot-product shape matters.
- **(iii)** read, cited in section 1: the Apple opening never builds the dense basis at 2^25; it binds the six lane coordinates on 64 x 128 bit-major states and materializes the folded basis once at N/64.
- **Result [E]:** Bizook's open-side rows fall from about 0.43 to 0.53 s (generic mul-add) to about **0.17 s**, *provided* the per-cell ring-switch statistics for AB and for the masked C come from the front-end passes (lincheck `z_vec`, a forked zero-check round-1 capture). If the C statistic must be computed standalone it costs **0.32 s** [M] and the gain is lost (section 2, option C3). That dependency is the largest open item.

## 1. What Flock's open side does (Apple tree), and what is ZK-specific in Bizook

### 1.1 Flock (Apple tree), single thread, 2^18 compressions, M1 Pro [M]

Entry `open_claims_with_precomputed_ligerito` (`flock-prover/src/prover.rs:298`) -> `pcs::open_batch_mixed_ligerito_with_owned_canonical_fold8` (`flock-core/src/pcs.rs:133`). Steps:
1. **Claims**: two evaluation claims on the packed witness `z~` (2^25 cells): AB at `(r_inner_skip, r_inner_rest, x_outer)` from lincheck, C at `(z_skip, r_rest)` from zero-check (`prover.rs:280`, `quirky_x_outer_full`).
2. **Ring switching** (`ring_switch::prove_batched_padded_with_owned_canonical_fold8`, `pcs.rs:1173` `compute_combined_basis_and_target`): per claim a 128-vector `s_hat_v` (`s_hat_v[v] = sum_cell E(cell) bit_v(cell)`), **not recomputed**: C's comes captured from zero-check round 1 (`CapturedSHatVC`, `zerocheck.rs:~350`), AB's from lincheck's `z_vec` via `s_hat_v_from_z_vec` (`ring_switch.rs:1295`, "128 * 2^(k_log-7) mul-adds"). Measured: `ring_switch::prove_batched x2` = **0.4 to 0.9 ms** [M, `FLOCK_OPEN_TIMING`]. A standalone statistic would be the four-Russians pass `fold_1b_rows_1way_mfr_16wide_padded` (`ring_switch.rs:799`): **13.9 ns/cell = 0.23 s per statistic at 2^24 cells, 0.46 s at 2^25** [M, `ck_fold1b`]; that is why Flock captures.
3. **No dense `rs_eq_ind`**: "direct-fold8". Bundle `DirectFold8Factors { eq_lo, eq_hi, a_state, w_state, round0 }` (`ring_switch.rs:2671`), built at `ring_switch.rs:3597`: `A[b][e] = transpose(s_hat_v_fold8[e])[b]` (64 lane banks x 128 bits) and `W[b][d] = Phi(low_eq[d] * x^b)` (`ring_switch.rs:3490-3560`, `fold_one_slot` with a gamma-baked byte table). The operand of cell `(h,e)` is `sum_b bit_b(eq_hi(h)) * W[b][e]`, the same bit-slice identity as section 0. `ligerito.rs:10130-10172`: "The first six transcript messages come from the factorized sixty-four-bank state; after six sequential FS samples the state is materialized at N/64 = 2^19 in ONE pass"; the fold kernels are `f128_slice::fold_two_and_msg_in_place` (`ligerito.rs:7436`). Requires `initial_k = 6`: the six retained coordinates **are** the interleave-lane coordinates of the commitment (64 lanes x 2^19 rows).
4. **Recursive Ligerito** (5 levels, Merkle per level, queries, fold grinding).
5. Cost: whole open phase **0.097 s** [M, `FLOCK_TMARK` marks, `step1c_parse.py`, Secure, 1 thread]; 0.16 to 0.18 s on the contended re-run (`FLOCK_OPEN_TIMING`), so the stable value is the 0.097 s. For comparison the x86-track tree spent 0.52 s here (dense combine kernel 0.32 s + recursive 0.21 s).
So the Apple tree is cheap because (a) its statistics are produced inside passes it needs anyway, (b) the first six sumcheck rounds run on 64 x 128 states, (c) the dense basis exists only at N/64.

### 1.2 What is ZK-specific in Bizook (SPEC v3.4 `evidence/G03/SPEC.md`, `PACKING_STUDY/STUDY.md` section 7)

| item | where | open-side consequence |
|---|---|---|
| fresh pads, `kappa_s` per column at every level, high block `[B_s, B_s+kappa_s)` | SPEC section 3.3 LAY-DP, PAD(s), INV-4, INV-7 | encode inputs; **kernel zero on pads**; pad images ride into the next level's carried region |
| carried cells `C_s` (level 0: overflow of msg1, here the mask/link coins) | section 3.3 | the only places the level-0 kernel is dense |
| auxiliary word `W2 = Enc_2(p2 ‖ rho1, rho2, rho1 rho2, rho1 b + rho2 a ‖ M_0..M_{S-1})` | sections 3.2, 6, INV-1 | `sigma2` is zero on mask cells and pads; tiny oracle (n2 = 1024) |
| fold masks `M_s(X) = tail + sum s_j(X_j) prod_{l>j} X_l`, `s_1(Y) = m_1(Y^2+Y)`, `s_j(Y) = m_{j,1}Y + m_{j,2}Y^2` | section 5, INV-2, SM1-SM3 | added to each message in closed form; hidden constant `c_s X_1..X_mu` |
| per-leaf salts on every oracle | section 17 | commit/open side (section 4 of PROTO), not the fold |
| blinded terminal `G_a, G2, mu', gamma, u_a, u2` | sections 6, 7.1, INV-3 | O(N_S + K2) work, negligible |
| hidden product gadget, front masks, skip-round mask | PACKING_STUDY section 7 | produce the claims L1-L3 whose kernels this note factors |
| trace-dual link: 128 masked responses `nu_k`, 127-square Horner chain, bridge | PACKING_STUDY sections 2, 7 | the link-type kernel (rank-128 in bit slices) |
| masked-C claim (c table = `z` with input rows zeroed) | STEP1B.md section 2 | rank-1 kernel with a masked cell vector; mask boundary in cell 81 |

## 2. Bizook open side on T44, step by step

### 2.1 Geometry and notation [D]

- `B = 2^18` blocks, 88 committed cells per block (cell index `j in [0,88)`), `Z[blk][j] in K = GF(2^128)`, bits `z[blk][j][v]` with `Z = sum_v z_v beta_v` (basis `beta_v`).
- Commitment layout (PROTO `commit0.rs`): level-0 rows `r = 2 blk + h`, `h = floor(j/44)`; columns `c = j mod 44` (44 live of 64; columns 44..63 identically zero, not encoded). `R = 2^19` body rows `B_0`; pads `kappa_0 = 249`, carried `C_0` cells per column, `K_0 = 2^19 + 249 + C_0`, `n_0 = 2^20` (rate 1/2). The profile used here is the generator's 64-column shape (`lambda_q = 103`, `t_0 = 249`, later `t = 125, 126, 125`) [C]. `C_0` is not 1: the coins that live in msg1 (front mask 3l+1 = 97, skip mask 63, lincheck coins, `nu` 128, squares 127, `rho_sq`, `rho_sq^2`; about 500 cells) need `C_0 = 12` per column, so `K_0 = 524,549`; regenerate the shape (expected change in `t_0` at most 1) [U].
- Claims `iota in {AB, C}` (after eta-batching inside the gadget): the claim value is `sum_{blk,j,v} eq(x^iota, blk) u^iota_j w^iota_{j,v} z[blk][j][v]` with public `x^iota in K^18` (outer point; **different** for AB and C: AB uses lincheck's `x_ab.x_outer`, C uses the zero-check challenge suffix `r_rest`), public `u^iota_j = eq(x^iota_cell, j)` (times, for C, the row mask), public bit weights `w_{j,v}` (`nu_phi8` Lagrange weights on the 6 skip bits times `eq` on bit 6; for C at `j = 81` the weights are multiplied by `[v < 64]`, which is the mid-cell mask boundary: row 162 carries, row 163 is input).
- Per-cell **statistics** (K-valued): `S^iota[j][v] = sum_blk eq(x^iota, blk) z[blk][j][v]`. Claim value `= sum_{j,v} u_j w_{j,v} S[j][v]`. `S^AB[j][.]` is **lincheck's z-fold** `z_vec[128 j + v]` (the fold of the witness by the outer eq) and costs nothing extra; `S^C[j][.]` is zero-check round 1's fold of the masked c table by `eq(r_rest, .)` over blocks.
- Bit-slice transposes: `A^iota[b][j] = sum_blk eps^iota_b(blk) Z[blk][j]` where `eps^iota_b(blk) in F2` is the b-th coordinate of `eq(x^iota, blk) in K`. **[D] identity (tensor-algebra transpose, as Flock's `A[b][e] = transpose(s_hat_v_fold8[e])[b]`, `ring_switch.rs:2674`)**: `A^iota[.][j] = T(S^iota[j][.])` for the fixed F2-linear transposition `T` of K^128; cost 128 x 128 x 88 x 2 = 2.9M ops. This is the identity the reviewer must check hardest (section 3, L2).
- Value-type sums `V^iota[j] = sum_blk eq(x^iota, blk) Z[blk][j] = sum_v beta_v S^iota[j][v]`.

### 2.2 Kernel structure [D]

The level-0 kernel on message cell `(blk, j)` (row `r = 2 blk + h`, column `c`) is
`sigma1(blk, j) = sum_iota gamma_iota [ eq(x^iota, blk) * U^iota_j  +  Lambda^iota( eq(x^iota, blk) * u^iota_j ) ]`
plus the carried-region coin cells. The first bracket term is the **bridge** claim (rank 1), the second the **link** claim (`Lambda^iota` F2-linear, built from the link challenges, section 2.3). By F2-linearity (**Lemma A**, exact):
`Lambda(eq_blk u_j) = sum_b eps_b(blk) W[b][j]`, `W[b][j] := Lambda(beta_b u_j)` (128 x 88 per claim).
No `2^25`-long vector exists. The only dense objects at level 0 are `F(theta)` and `k'` of length `R = 2^19` after the column folds.

### 2.3 Algorithm (prover) and counted work

Unit costs [M] on this M1 Pro (Apple tree code): `operator*` mul-add 1.82 ns; transposed/forward NTT butterfly 1.3 to 1.6 ns; BLAKE3 32 ns per 64-byte block; stream copy 0.36 ns/cell. Totals are [E].

| step | what | formula | work | seconds [E] |
|---|---|---|---|---:|
| S0 | front end produces `S^AB` (lincheck `z_vec`), `S^C` (zero-check round-1 capture on the masked c table), 128 conjugate evaluations | inside zero-check / lincheck passes | included in those kernels (option C1) | 0 here |
| S1 | `V^iota[j]`, `A^iota[b][j]` | 2 x 88 x (128 mul-adds + 128 x 128 F2 transposition) | 3M ops | 0.006 |
| S2 | link algebra: `nu`-masked responses, Horner chain, bridge, `Lambda` tables `W[b][j]` | 128^2 + 2 x 128 x 88 `Lambda` evaluations (16 byte-table lookups each) | 0.3M ops | 0.001 |
| S3 | level-0 front hooks: `mu~`, eta batching, gadget cells `(rho1, rho2, rho1 rho2, rho1 b + rho2 a)` into `W2` (SPEC section 4) | O(1) | tens | 0 |
| S4 | six column rounds j = 1..6: message `(c0, c2)` = `sum_{j',b} p_{j'}(theta) Wbar[b][h(j')] A[b][j']` + `sum_{j'} p_{j'} Ubar_h V[j']` + SM2 mask terms + hidden constant `c prod theta Y`; `Wbar`, `p` are the fixed-scalar folds of `W` and the column weights | per round 88 x 128 x 2 claims x ~3 mults | 6 x 70k = 0.4M mul-adds | 0.001 |
| S5 | folded witness `F_r(theta) = sum_{c<44} eqw_c(theta) Z[blk][44h + c]`, rows `r`; pads/carried images added | `44 x 2^19` mul-adds, 370 MB streamed, fixed scalars | 2.3e7 | **0.042** |
| S6 | folded kernel `k'_r = sum_iota gamma_iota [ eq(x^iota, blk) Ubar^iota_h(theta) + Lambdabar^iota_h( eq(x^iota, blk) ) ]` with `Lambdabar_h(y) = sum_b y_b Wbar[b][h]` via 16 byte tables per `h` | per block 2 eq tensor mults (eq from lo/hi split) per iota; per row 16 lookups + XOR per iota | 2^18 x 4 + 2^19 x 32 lookups | **0.02** |
| S7 | switch at level 0: queries `Q_0` (249 rows), `z_q = sum_c eqw_c O_0[Q_q][c]`; `k_1 = LAY-DP(k' + sum_q zeta_q Bas_0(Q_q), 0 pads)` by one transposed encode | `(n_0/2) ceil(log2 K_0) = 2^19 x 20` butterflies | 1.05e7 | 0.015 |
| S8 | levels >= 1: encode (16 x 2^18 at level 1), Merkle with salts, folds `4 K_s (m_s - 1)`, kernel updates | STEP1B counted rows for T44 (0.110 s at x86-tree NTT units; the NTT share roughly halves at Apple units, Merkle unchanged) | counted in STEP1B, not re-derived here | 0.08 |
| S9 | blinders `G_a, G2, mu'`, `u_a, u2`, terminal queries, W2 encode | O(N_S + K2) | ~1e5 | 0.001 |
| | **open side without the statistics (C1)** | | | **about 0.17** |

Option C for the statistic `S^C` (the large dependency):
- **C1** fuse the capture into the forked zero-check round 1 (the Apple zero-check does this for Flock's 64-lane layout, `CapturedSHatVC` with retained banks, private NEON producers). Cost: inside the zero-check kernel; the extra over the basic zero-check is unmeasured [U]. The tight layout needs per-cell (88) retention instead of 64 lane banks.
- **C2** make C a third matrix of lincheck with the shared outer point (drop Flock's `extract_c`); then `S^C = z_vec` restricted by the mask and no extra pass is needed, at the price of folding the C table through the sumcheck rounds (zero-check +20 to 25% [E, unmeasured]).
- **C3** standalone pass `fold_1b_rows_1way_mfr_16wide_padded`: **0.32 s** at 23.07M cells [M, 13.9 ns/cell]. Gives the old picture: open side about 0.5 s.
Recommendation for review: C1 first (it is the fork the build order needs anyway), C2 as the fallback.

Memory/bytes: S5 reads 370 MB (the committed vector) and writes `F` (2^19 x 16 B = 8 MB); S6 writes `k'` (8 MB); nothing of size 2^25 is allocated by this side.

### 2.4 What the verifier recomputes [D]

The verifier is linear-time by design (B01 `V_in = nnz + 5 N`; SPEC 12.4). Per claim it computes `eq(x^iota, blk)` factors, `u^iota_j`, `w^iota_{j,v}`, the `Lambda` image constants `lambda_b = Lambda(beta_b)`, then `sigma1` in **factored form**: the dense part only on the carried region; the body kernel as `sum_iota gamma_iota [eq_blk (x) U + sum_b eps_b (x) W]` folded through the same six column challenges (the identical small `Wbar`, `Ubar`), then through the later levels with SPEC 12.4's `basis_block_factor` recurrence. Verifier work for the body is `O(2^19 x 16)` lookups (S6 repeated) plus `O(128 x 88)`; all SPEC checks (section 7.2 final equations, `sigma2` update, `mu` identity) unchanged.

## 3. Correctness arguments and what must match the proved statement

### 3.1 Lemmas to review ([D], each with a dense reference test in 3.3)

- **L1 (bit-slice factorization)**: for any F2-linear `Lambda: K -> K`, any `E in K`, `u in K`: `Lambda(E u) = sum_b E_b Lambda(beta_b u)`, with `E = sum_b E_b beta_b`, `E_b in F2`. Immediate from F2-linearity of `Lambda` and distributivity. Consequence: the dense kernel entry equals the factored entry exactly, for every `(blk, j)`.
- **L2 (statistic transposition)**: `sum_blk eps_b(blk) Z[blk][j] = T(S[j])_b` where `S[j][v] = sum_blk eq(x, blk) z[blk][j][v]`. Both are F2-bilinear in `(eq_blk bits, z bits)`; the identity is the statement that the K-weighted sum of bit-coordinates and the F2-weighted sum of K-cells are related by the tensor-algebra transpose (cite Flock's use at `ring_switch.rs:2674`; DP24 Construction 3.1). Must be proved or tested exhaustively on small K = GF(2^8) analogues before relying on it.
- **L3 (message from statistics)**: round-j message of the level-0 stage `h_j(Y) = sum_{rows} <F_i + Y dF_i, k_i + Y dk_i>` equals `sum_{j',b} p_{j'}(theta) Wbar[b][h(j')] A[b][j']` (link part) `+ sum_{j'} p_{j'} Ubar_h V[j']` (bridge part), for every partial challenge prefix, because `F` is linear in `Z`, `k` is linear in the bit slices `eps`, and `sum_blk eps_b(blk) Z[blk][j] = A[b][j]` (L2). Pads contribute 0 (kernel zero on pads, INV-4); carried coin cells are added explicitly; zero columns contribute 0.
- **L4 (folded witness/kernel)**: `F_r(theta)` and `k'_r` computed in S5/S6 equal the dense folds `fold_theta` of the dense columns and dense kernel (pad and carried regions folded as SPEC 7.1 `v := F_0`, `k' := k_0`), including `theta in {0, 1}` (challenges may be zero, INV-6).
- **L5 (masks enter unchanged)**: `h_j` gets the SM2 closed form `s_j(Y) + Y R_{j-1} + [j<mu] s_{j+1}(1) + [j=mu] tail` and the hidden constant `c_s prod_{i<j} theta_i Y`; transmitted `(c0, c2)` are the SM3 bijection; `sigma2 := (prod theta) sigma2 + coeff(M_s(theta))` as in SPEC section 5. Our change affects only how the unmasked inner product is computed, not the mask terms.
- **L6 (masked C)**: the c table has zeros on rows 163..175 (inputs) and the claim weights `u^C_j w^C_{j,v}` carry the same row mask, including the bit-level mask in cell 81 (`v < 64`); `S^C` is computed from the masked table so statistic and weights are consistent by construction. A mismatch is exactly the failure the false-witness tests must catch.

### 3.2 Statements of the SPEC/Lean capstone the implementation must match, and what lies outside it

Must match (SPEC v3.4; Lean `Bizook/Capstone`): section 3.3 LAY-DP (body/pad/carried placement, kernel zero on pads, dense on carried); section 5 stage polynomial, messages `(c0, c2)`, SM1 (sum-zero at the stage start), SM2 (partial sums), SM3 (observation bijection), the `sigma2` update; INV-1 (`sigma2` zero on mask cells and pads), INV-2 (mask shape exactly `s_1 = m_1(Y^2+Y)`, `s_j = m_{j,1}Y + m_{j,2}Y^2`), INV-3 (message order: `W2` before every fold challenge, `O_{s+1}` before `(Q_s, zeta_s)`, blinders before `gamma`), INV-4 (padded `K_s`, A-radius), INV-5 (every stage binds all its column bits: 6 rounds on 64 columns), INV-6 (queries with replacement, zero challenges allowed), INV-7 (affine domain, O1); section 6 round table; section 7.1 prover and 7.2 verifier equations; blinded terminal (GAMMA, TERM bounds, `Sigma kappa <= 2^-100` ledger). Lean names for the privacy-load-bearing pad lemmas: `Bizook.Model.NovelPadPrivacy.affine_highPad_uniform`, `NovelPadQueries.affine_raw_queries_source_independent`, `Pad.basis_eval_affine_ne_zero` (SPEC section 3.3).

**Outside the proved capstone (each needs its own argument; none is covered by H00/H04):**
1. the packed relation, bit-level zero-check with skip and masks, hidden product gadget in char 2, masked lincheck, trace-dual link (PACKING_STUDY section 0: "new theorem");
2. **row-major interleaved layout** (msg1 index `<->` (row, column) relabeling): Lean's LAY-DP takes `body_c = msg1[c B_0, (c+1) B_0)`; ours is `msg1[(2 blk + h) * 44 + c]`. It is a relabeling of msg1 positions, valid if `sigma1`, the witness map and the extractor's `wpart` use the same map [U: needs the relabeling lemma; the Lean theorems are "code-generic, not layout-generic" per PACKING_STUDY 1.3(b)];
3. **zero columns** (20 of 64 columns absent): Lean's columns beyond `N_1` are zero-filled message columns **with pads**; ours carry neither message nor pads and are not committed. Privacy: their cells are deterministic, nothing to hide; soundness: fewer codeword constraints; the ledger terms depend on `n_s` not on the number of live columns (REVIEW: the full-width profile is a conservative bound). Needs a one-line lemma on removing deterministic columns [U];
4. **level 0 at rate 1/2 with 44 live columns** is a generator-only profile (not a SPEC v3.4 row; margins 0.60 bit column-union) [C];
5. **INV-7 affine domain**: the vendored NTT evaluates on `span(beta)`; PAD(s) privacy is proved only for the coset `beta_d + span(beta_{<d})` (basis(B_s) vanishes at point 0 on a linear domain). The prototype must either implement the coset (LCH additive FFT with an offset) or exclude the zero point from `Q_s`/the codeword (changes the sampling space and the ledger). **Do not ship the linear domain with the privacy claim.** [U, high priority];
6. the masked-C claim and cell-81 boundary; the link operand `Lambda`.

### 3.3 Test plan

Differential tests against a **dense reference** implementation (the literal SPEC section 7.1 prover on explicit `sigma1`, dense columns, dense folds), on toy instances (K = GF(2^128) but B = 2^3..2^6 blocks, 4 to 6 cells per block, 4 to 6 live columns of 8, `kappa` and `C` small, `m_0 = 8`):
- L1 on random `Lambda` (random 128 images), random `E`, `u`; all of S1..S6 against dense: equal messages `(c0, c2)` for every round, equal `F`, `k'`, `k_1`; with `theta in {0, 1, random}` and repeated query rows (INV-6).
- L2 exhaustively on GF(2^8) analogues (all `eq` vectors of a small block count) and randomly in GF(2^128).
- adversarial: malicious masks/coins (SM1 must still hold: stage start claim equals the unmasked claim), `sigma2` non-zero on a mask cell (must be rejected by the verifier's INV-1 recomputation, or detected), a `S^C` computed from the unmasked table (must break the c claim), cell-81 boundary with all 64+64 split patterns, a flipped input bit under the masked c table (must not be caught by the zero-check but must still change `z~`), claims with `x^AB = x^C` (degenerate rank), pads of weight 0 in K, `K_0 = n_0/2 + 1`.
- end-to-end at 2^3..2^8 blocks: honest accepts; false witness (flip a carry/input/mask cell, flip an aux cell), tampered proof at every proof position class, wrong block count, non-Boolean cell.
- statistical sanity (labelled **sanity, not proof**): on a toy instance with K = GF(2^8)-sized fields, the transmitted fold messages and opened rows are uniform over their range when masks/pads are sampled (chi-square on the exhaustive law).
- performance regression: S5 within 1.3x of 44 mul-adds/row, S6 within 1.5x of the counted lookups.

## 4. Threading and portability

- **NEON now**: S5 is a dot product of 44 cells with 44 fixed K-scalars per row: use the generic `F128 * F128` (PMULL) with 4 to 8 rows in flight; do not assume the const-multiplier kernel is faster (measured slower in a naive loop, 3.05 vs 1.82 ns); S6 uses 16 byte tables per `h` (L1-resident, 64 KB) and XOR accumulation; S7 uses the vendored transposed-NTT / `induce` machinery for `sum_q zeta_q Bas(Q_q)` (same additive basis as `ligerito.rs`'s induced sumcheck polynomial; verify the basis normalisation).
- **x86 later**: S5 with VPCLMULQDQ (4 mults per instruction), S6 byte tables via `vpshufb`/GFNI as the x86 tree does; `ChunkPadding`-style dead-chunk skipping is not needed at this side (rows are dense).
- **Threads**: S1..S4 serial (microseconds); S5/S6 are embarrassingly parallel over row ranges with per-thread partial sums only in S4's statistics (none: S4 uses the precomputed A); S7 parallel over transform blocks. S0 (the zero-check capture) is the only cross-thread reduction (per-cell accumulators merged at the end). The six column rounds are sequential FS steps. Structure the code as `fn stage0_fold(rows: Range, ...)` over disjoint row ranges so rayon can drive it; keep scalars in a small immutable struct.
- **Portability of the statistics**: do not rely on NEON-only intrinsics for `T`; provide a scalar bit-matrix transpose with a NEON/AVX2 fast path.

## 5. Build-order fit

1. **NEON tight witness generator** (0.09 s target): writes `z` compact, `a`, `b`, masked `c`; no dependence on this note.
2. **Fused AB arm with dead-line skipping, maskable from the start**: the fork of the zero-check round 1 must (a) skip dead lines, (b) accept the front/skip masks, (c) **emit `S^C[j][v]` per committed cell (88 retained banks)** for the masked c table, and the lincheck must expose `z_vec` per cell. This note's S0 is the interface: `S^iota[j][v]`, 88 x 128 K-values per claim.
3. **Open-side kernels** S1..S9 with the differential tests of 3.3 (reference prover first).
4. **Rate 2/3 on three cosets last** (it changes `n_0`, `t_0`, the encode shape, the leaf count and the proof; section 6).
Dependencies to settle before 2 and 3: the affine-domain decision (3.2 item 5), the msg1 relabeling lemma (item 2), and regeneration of the exact T44 shape with `C_0 = 12`.

## 6. Proof size and the 500,000-byte limit (`openside_proofsize.py`) [C]/[E]

Byte model: opened cells x 16 B + 16-byte salt per opened leaf + simulated Merkle multi-proof siblings x 32 B + explicit cells; only the 44 live cells of a level-0 row are serialized. Generator shape: `lambda_q = 103`, `t_0 = 249`, later `t = 125, 126, 125`, reads 22,897.
- **T44 at rate 1/2 is already over the limit: 502,224 B (2,224 B over)**, with 32-byte hashes and 16-byte salts.
- **Rate 2/3 (delta = 1/6, three cosets, n_0 = 3 x 2^18): `t_0` = 392 instead of 249, 649,248 B (+147,024 B, not the +100 KB assumed)**.
- Hash/salt sizes: 24-byte hashes (96-bit collision resistance, below the 2^-100 target) 452,408 B (rate 1/2) / 588,416 B (rate 2/3); 24 B + 8-byte salts 444,264 / 579,128; 16 B + 8 B (64-bit collisions, not acceptable) 394,448 / 518,296. With a 25-byte hash (about 200-bit collision resistance, the smallest compatible with 2^-100 binding) the figures are about 458,600 B (rate 1/2) and 596,000 B (rate 2/3): **rate 2/3 cannot meet 500,000 B under unique decoding at 100 bits** unless the layout or regime changes (fewer opened cells per row, Johnson regime = a different security target, a smaller leaf), and rate 1/2 needs the truncated-hash saving (about 44 KB) to fit.
- Reminder: the limit is binding only for a ranked submission, which the track's Flock-only verifier does not allow for Bizook; for the on-machine comparison the size is reported next to the time.

## 7. What the reviewer should attack, in order

1. L2 (statistic transposition) and its use for the masked-C and link operands; the exact definition of `Lambda^iota` in the trace-dual link (the design above is generic over any F2-linear `Lambda`, but the link algebra itself is [D] from PACKING_STUDY toy checks, not proved).
2. That `S^C` from the zero-check capture is the statistic of the **masked** table with the **same** eq as the c claim's block weights, and that the AB statistic (`z_vec`) uses the same outer point as the AB claim (two different outer points: rank 2 bridge terms, not 1).
3. The relabeling lemma for the row-major interleaved layout and the zero-columns lemma.
4. The affine-domain requirement vs the linear-domain NTT.
5. Whether `C_0 = 12` (coins in the carried region) keeps the profile valid, and that the extractor's `wpart` can recover coins/inputs from the 44 live columns.
6. The cost model: S5/S6 are cheap only if S0's statistics are free (C1/C2); under C3 the saving vanishes.
