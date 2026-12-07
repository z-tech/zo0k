# AG skip in Zook: integration design (2026-11-30)

Status: **design only**. No code was changed, built, run or timed for this document. Measured numbers are quoted
from `X86_TASKS/T1-ag-skip.md` (stage screen) and `X86_FULL/CHECKPOINT.md`; everything else is code reading
(file:line), algebra checked by small local Python scripts (noted), or an explicit **estimate**/**inference**.
Paper: Dalal, Bünz, Hemo, Rothblum, "Speeding up Sumcheck using Algebraic Geometry", ePrint 2026/2494, open copy
`agrepo/repo/F2_human_audit/paper.pdf` (dated October 15, 2026; `paper_instance.json` revision `ddfdf4bc`).

Paths. `fe` = `mirror/src/qe2e_fe_x86.rs`, `zf` = `mirror/src/zfront.rs`, `e2e` = `mirror/src/qe2e_x86.rs`,
`q4` = `mirror/src/q4_triple.rs`, `zc` = `mirror/src/zc.rs`, `ZC` = `mirror/tree/crates/flock-core/src/zerocheck.rs`,
`USO` = `.../zerocheck/univariate_skip_optimized.rs`, `ML` = `.../zerocheck/multilinear.rs`,
`GF` = `.../field/gf2_128.rs`, `cert` = `agrepo/repo/F2_human_audit/`. `mirror` = the scratchpad copy of `~/zx6`.

Summary of the answer to the central question: **yes**. Replacing Flock's seven pinned coordinates (3 in GF(2^8),
4 powers of gamma) by seven coordinates `r_i = X^(2^i) / (1 + X^(2^i))`, i = 0..6, makes the eq weight of word `j`
(0..127) of every 128-word group equal to `X^j / D7` times one group weight, with `D7 = 0xffff...ff` (all 128 bits
set). Packing the 128 suffix bits of a group into an `F128` is then exactly the reinterpretation that `ag_screen.rs`
uses. Verified numerically (script `scratchpad/agcalc/chk.py`): `eq(pins, b) = X^b / D7` for all 128 `b`; the seven
new pin constants have F2-rank 7.

---------------------------------------------------------------------------------------------------------------------

## 1. Current round one, as implemented

### 1.1 Variables and layout

Parameters `real_par()` (fe:875-879): `ks = 6, cb = 7, nb = LG = 16, lb = 5`, `vh = 7 - ks = 1` (fe:101),
`l = vh + cb + nb + 2 = 26` (fe:102), stacked instance `m = MS = 32` (zf:65). Skip domain
`S = PHI_8_TABLE[0..64)`, extension domain `Lambda = PHI_8_TABLE[64..128)` (fe:878).

Stacked buffers `a, b, z: &[F128]`, `4 * 2^23` cells (zf:67-68); cell `k*2^23 + i*2^7 + c` (sub-instance `k`, block
`i`, cell-in-block `c`; cf. `dense_hlc` fe:673-677); bit `v` of a cell (`lo` = bits 0..63, `hi` = 64..127, GF:12).
Global constraint index `G = 128*cell + v`; as u64 words: word `G >> 6`, bit `G & 63`, byte `(G & 63) >> 3`.

| G bits | meaning | Zook `r` index | Flock `r` index | value at round one |
|---|---|---|---|---|
| 0..5 | skip variables (S node `s = v & 63`) | none | `r[0..6]` (sampled by Flock, answered with zeros, never used: zf:45-46) | univariate skip |
| 6 | `v >> 6` (lo/hi u64 of a cell) | `r[0]` | `r[6]` | pin `phi8(0xF7)` |
| 7, 8 | cell bits 0, 1 | `r[1], r[2]` | `r[7], r[8]` | pins `phi8(0x53), phi8(0xB5)` |
| 9..12 | cell bits 2..5 | `r[3..7)` | `r[9..13)` | pins `beta_i = g^(2^i)/(1+g^(2^i))`, `g = X` (`F128{lo:2}`), i = 0..3 |
| 13 | cell bit 6 | `r[7]` | `r[13]` (`inner_tail[6]`) | sampled |
| 14..29 | block `i` | `r[8..24)` | `r[14..30)` | sampled |
| 30, 31 | sub-instance `k` (quarter 3 = dummy) | `r[24..26)` | `r[30..32)` | sampled |

Pins: `SMALL_CHAL_F8 = [0xF7, 0x53, 0xB5]` (USO:136, 198-204), medium constants (USO:209-235); Zook copies them
into `Par.pins` (fe:876-877) and `Zc::start` sets `r = pins || 19 transcript samples`, `ek = eqtab(r[24..26))`
(fe:204-211). Flock writes the same constants into its own `r` (ZC:574-583). Resulting eq structure over the
seven pinned bits (USO:7-25): `eq = C_s * alpha^K * gamma^b / D`, `K` = G bits 6..8 (alpha in the AES subfield),
`b` = G bits 9..12, `D = prod(1+gamma^(2^i))`, `C_s = phi8(0x1C)`. The URM drops `C_s`; ZC:867-869 restores it.

### 1.2 Messages, masks, transcript (stacked x86 path)

1. Front end entry `front_stacked` (zf:64-107). Round-one AB projection `Round1AbInner` is taken during witness
   generation (e2e:396-415: `generate_stacked_fast_source(.., Some(ab.as_bytes_mut()), ..)`, a `1 << 29`-byte buffer)
   or computed by `zc::precompute_ab` (zf:73, zc:20-22 ->
   `USO::precompute_round1_ab_inner_packed_padded`, USO:1066).
2. `zc::prove_zc` (zc:26-31) -> `ZC::prove_packed_padded_capture_s_hat_v_c_with_precomputed_ab_and_identity_c`
   (ZC:475) -> `prove_packed_padded_inner` (ZC:539). Flock's challenger is Zook's adapter `StackCh` (zf:39-60):
   - stage 0: Flock's `r_skip` (6 values) -> zeros, nothing drawn (zf:46);
   - stage 1: Flock's `r_outer` (19 values) -> `drv.start()` draws 19 values from the real transcript (zf:47, fe:207);
   - round one (ZC:636-735): AB arm `round1_shift_reduce_ab_packed_padded_with_precomputed_idle` (USO:4591) in
     parallel with the identity-C arm `round1_c_fold4_from_block_major_z_with_canon_side` (USO:5304); SMT pools
     9 AB / 7 C workers (ZC:690-735 comment). Outputs `round1_ab[64]` = `P^AB(lambda)`, `round1_c[64]` =
     `P^C(lambda)` on Lambda (after `C_s` restore, ZC:867-869), plus the C capture `fold8` (64 banks x 128 F128)
     and `s_hat_v_c` (128 F128).
   - Flock observes `round1_ab` then `round1_c` (ZC:880-881) into `StackCh.pend`; stage 2 (zf:48) calls
     `Zc::skip1(ab, c)` (zf:8-23).
3. `skip1` (zf:8-23): `comb[i] = ab[i] + c[i]`; message `skip[i] = comb[i] + V_S(lambda_i) * g(lambda_i)`
   (zf:12), `g` = first 64 coins as a degree-<64 polynomial (`Coins::g`, fe:138; `horner`). **64 F128 = 1024 B.**
   Observed into the real transcript (zf:13); `z = sample_f128()` (zf:14) and returned to Flock (ZC:882).
   Prover-side values: `run = <skip, lag_comb(z)>` (= masked `P~(z)`, interpolation of the degree-<128 polynomial
   that vanishes on S from its Lambda values, fe:131), `vc = <c, lag_l(z)> = sum_x eq(r,x) c^(z,x)`,
   `cc = <comb, lag_comb(z)> + vc` (unmasked AB claim), `vsg = V_S(z) g(z)` (zf:16-21).
   Mask rationale: `V_S != 0` on Lambda and 64 uniform coefficients give 64 uniform values, so the message is uniform.
4. Verifier (`verify_front_with_dummy`, fe:599-648): shape `skip.len() == 64` (fe:601); `r = pins || 19 samples`
   (fe:602-603); observe skip, sample z (fe:604-605); `run = <skip, lag_comb(z)>` (fe:606). **No check in round one**
   (the zero prefix on S is built into the interpolation). The claim handed on is the running value `run`; rounds
   2..27 are masked cubics (fe:608-614). All hidden terms (`vc`, `vsg`, mask polynomials) are discharged at the end
   through the hidden linear claim: coin coefficients for `g`: `coef[t] = lam^2 * prod(rho) * V_S(z) * z^t`
   (fe:310-312); `vc` through the statistics/link chain with C weights `bit_weights_c` (fe:417-421, 548-556).
   Prover self-checks: `star_ok: e a b + M(rho) + prod(rho) (vc + vsg) == run_zc` (fe:447), `r1_ok` (fe:504),
   `stat_ok: <w_c, s_c128> == vc` (fe:543).
5. Rounds 2.. (zf:25-37): Flock's `(G(1), G(inf))` -> masked cubic using `cc`, `epre`, `r[j-1]`; `r[0]` is the
   first bound variable (G bit 6).

### 1.3 C arm and the dummy quarter

- C = z (identity; `q4` comment "a AND b == z", zc:28-30). The C arm folds z with eq over Flock `r[14..32)` and
  binds `inner_tail[6] = r[13]`, leaving 64 banks (G bits 7..12, i.e. the six cell pins) x 128 lanes (G bits 0..6)
  (`fold8`, USO:5345-5392). **This capture does not depend on the pin values.** From it Flock derives
  `s_hat_v_c` (all pins folded with `build_eq`, USO:5456-5478) and `P^C` on Lambda (S values via `prefix = r[6]`,
  then `ntt_extend_f128_vec_ghash`, USO:5511-5536).
- Zook reads `fold8` as `banks` (zf:103-104) for the statistics `s_c`, `s_c128` (fe:525-541) and checks
  `<w_c, s_c128> == vc` with `w_c[v] = L^S_(v&63)(z) * eq(r[0], v>>6)` (fe:417-421, 542-543).
- c-claim is at `(z, r_rest)`: `vc` (zf:19); later rounds are AB-only.
- Dummy quarter (quarter 3): honest witness has A = z = 0 and a block-uniform public B; `ZOOK_LIVE_QUARTERS = 3`
  makes the big passes skip it (zf:79-83, e2e:425-435). False-witness tests use `live3 = false` and a B derived
  from the actual pinned slots (e2e:425-433). The verifier accounts for dummy B rows in the lincheck comb table via
  `canonical_dummy_coefficient` = `sum_word eq(rho[0..8), word) * sum_{bit in mask(word)} L^S_bit(z) * eq(rho[24..26), 3)`
  (fe:364-383, 389).
- Other uses of `L^S(z)`: lincheck weights `eqq(j', k'') = L_(j' mod 64)(z) * eq(rho[0..8), j' div 64) * eq(rho[24..26), k'')`
  (fe:343-355, used by `comb_table_with_dummy` fe:384-391 in prover tail fe:460 and verifier fe:636).

### 1.4 The fold table

`interpolate_lambda_and_fold_table(round1_c, 6, z)` (ZC:896-897; ML:430-507) returns `c_eval` (unused by Zook)
and `UniSkipFoldTable::from_weights(8, L^S(z))` (ML:757-776): `data[j*256 + v] = sum_{b : bit b of v} w[8j+b]`,
8 x 256 F128 = 32 KiB; byte `j` bit `b` of a 64-bit row is skip node `s = 8j+b` (LSB-first packing). Consumers:
round two (`uni_skip_round_pair_lookahead_nomat_packed_padded_with_eq`, ZC:966-1010), the composed rounds-3+4(+5)
passes (ZC:1326, 1344, 1374, e.g. `three_var::fold3_from_packed_and_round_pair_lookahead_casc`), GFNI row-fold
matrices `r2_gfni_mats` (ML:726-728, reads `table.data` only) and the canonical-window deltas (ML:2011-2030, reads
the 64 basis columns `data[(s/8)*256 + (1 << s%8)]`). **Nothing reads `z` itself; any 64 weights are accepted.**
`from_weights` is `pub(crate)`, but `UniSkipFoldTable { pub n_chunks, pub data }` (ML:744-747) can be built
outside the crate. Pin-dependent preconditions in rounds 2+: only nonzero tests (`r[k_skip+1]`, `r[k_skip+3]`,
`r[k_skip+4] != 0`, ZC:925-962) and `lookahead_inv_factors(r)` inversions; no kernel in ML/three_var uses the pin
constants (grep: `small_challenges` occurs only in ML tests, ML:5740-5783).

---------------------------------------------------------------------------------------------------------------------

## 2. AG replacement specification

### 2.1 The code (paper App. A; certificate files)

- Base code `C: F^64 -> F^n`, product code `C*: F^222 -> F^n`, `C(v) = C*(R v)`, evaluation set
  `Y = {Q in U(F) : eta(x(Q)) != 0}` on the affine model (A.2): `y^4 + (x+1)y^2 + (x^3+x)y + x^7 + x^3 = 0`,
  `z_i^2 + z_i = g_i(x, y)` (i = 1..3, `g_i` in paper (A.1) / `cert/check_F2_product_properties.sage:211-234`),
  `tau d(x) = 1`, `d = (x+1)(x^10+x^4+1)`.
- `R = (I_64; R_0)`, 222 x 64 over F2, rows as u64 (bit j = column j = point `P_(j+1)`), `paper_instance.json`
  (already transcribed in `X86_TASKS/src/ag_screen.rs:13-70`). Row blocks: 64 values, 64 first, 64 second Hasse
  derivatives, 30 third derivatives (first 30 points).
- Product (block convolution, paper (4.3), `product_rule` in `cert/check_F2_product_properties.sage:274-296`):
  `u = R a, v = R b` split `u0,u1,u2 (64 each), u3 (30)`; `a x b = (u0v0 | u0v1+u1v0 | u0v2+u1v1+u2v0 |
  (u0v3+u1v2+u2v1+u3v0)[0..30))`. Prefix `= a o b`; **suffix = 158 bits** (binary preserving).
- Product evaluator: `psi_i(P) = E_i(P)/eta(x)`, `E_i = sum_{j<4, a<8} E_ija(x) y^j m_a`,
  `m = (1, z3, z2, z2z3, z1, z1z3, z1z2, z1z2z3)`, `deg_x E_ija <= 49`; **storage order `[i][a][j]`** (cert README).
  `eta = x^49+x^47+x^45+x^37+x^35+x^31+x^23+x^21+x^9+x^7+x^5+x`. 7,104 nonzero `E_ija`, about 1.5e5 coefficient
  bits in total (local count, approximate).
- Base evaluator: `phi_j(P) = C(e_j)(P) = sum_i R_ij psi_i(P)` (definition). The optional direct evaluator
  (`F2_genus95_candidate_base_evaluator_polynomials.sage`, own denominator of degree 31) is certified to agree and to
  have no roots on Y (`certify.py:check_direct_base_evaluator`); use it only as a test oracle.
- Distance: certificate (equation level) `n >= 2^128 - 2^92`, `1 - delta* <= 2248/n < 2^-116`. The 2^-119 figure
  needs the geometric (divisor) argument the certificate does **not** establish (cert README). Use **2^-116**.
- Sampler (paper §3.5, A.4; `random_curve_point`, sage:638-676): sample x, reject `d(x) eta(x) = 0`, order the <=4
  y-roots, pick one of FOUR slots uniformly (reject missing), each z_i: AS equation, reject if unsolvable, pick one of
  two roots uniformly. Uniform on Y; expected attempts `<= 32 q / n ~= 32`.
  Quartic in closed form (derived here, verified on 20 random x by `scratchpad/agcalc/q.py`): with `L(y) =
  y^4+(x+1)y^2+(x^3+x)y = M(N(y))`, `N(y) = y^2 + (x+1)y`, `M(w) = w^2 + x(x+1)w`: solve `a^2 + a = c / (x(x+1))^2`
  (`c = x^7+x^3`), `w = x(x+1) a`, then `b^2 + b = w/(x+1)^2`, `y = (x+1) b`. x = 0 and x = 1 are already rejected
  (eta(0) = 0, d(1) = 0). Every step is an Artin-Schreier solve: `Tr(alpha) = 0` test (Zook already has the trace
  mask, fe:57-60) plus a precomputed 128x128 F2 right inverse of `a -> a^2 + a`.

### 2.2 The protocol for one skip round (paper §2.3, specialised)

Zero-check of `a o b + c = 0` (`a, b, c` bits; `x in {0,1}^26`, skip block of 64):
1. Verifier fixes `r` (7 pins + 19 sampled).
2. Prover sends the suffix `S in F^158` of `P = sum_x eq(x, r) (a(x) x b(x) + iota(c(x)))`, where
   `iota(c) = (c, 0^158)` (choice C1, §2.3(c)). The prefix is zero for a satisfying witness and is not sent.
3. Verifier samples `P` uniform on Y and computes `psi(P)` (222), `phi(P)` (64);
   claim `v = C*((0, S))(P) = sum_{t<158} S_t psi_(64+t)(P)`.
4. Reduced claim: `sum_x eq(x, r) [a'(x) b'(x) + c''(x)] = v`, with `a'(x) = sum_s a(x,s) phi_s(P)`,
   `b'` likewise, `c''(x) = sum_s c(x,s) psi_s(P)`. Rounds 2.. run on `a', b'` unchanged.
Soundness of this round (paper §2.3, adapted to pins): `eps_1 <= 19/|F| + 2248/n < 2^-116 + 2^-123.7`.
The pin term needs the 128 values `eq(pins, b)` to be F2-independent (they are `X^b / D7`, a scaled basis), so
`G(x') = sum_b eq(pins,b) h(b,x')` is nonzero for some `x'` when some `h(.,.) = (a o b + c)(.,.,s) != 0`.
Compare the current RS round, about `(126 + 19)/2^128 ~ 2^-120.8`: AG costs about 5 bits on this round.

### 2.3 Mapping onto Zook

**(a) Weights and pins.** New pins (Zook `r[0..7)`, Flock `r[6..13)`):
`r_i = X^(2^i) / (1 + X^(2^i))`, i = 0..6, `X = F128{lo: 2, hi: 0}` (polynomial basis, GHASH modulus
`x^128 + x^7 + x^2 + x + 1`, GF:10-12, `mul_by_x` GF:176-184). Then `1 + r_i = 1/(1 + X^(2^i))`,
`eq(r_[0..7), j) = X^j / D7`, `D7 = prod_{i<7} (1 + X^(2^i)) = sum_{t<128} X^t = F128{lo: !0, hi: !0}`.
Word `j` of a group (G bits 6..12 = u64 index mod 128: bit 0 = lo/hi half, bits 1..6 = cell bits 0..5) has weight
`X^j / D7`. A group = 128 consecutive u64 words = 64 cells = 1 KiB per arm; group index `g` = G bits 13..31 =
Zook `r[7..26)`, `2^19` groups, 393,216 live (three quarters) - exactly the T1 shape. Group weight
`w_g = eq(r[7..26), g) / D7` (tensor of a block-level and in-block part; `D7^-1` may be applied once to the 158
accumulators instead). Message: `S_t = sum_g w_g * V_g[t]`, `V_g[t] = sum_j suffixbit_t(a_j, b_j) X^j` (bit j of
`V.lo` for j < 64, of `V.hi` for j >= 64; `ag_screen.rs:115-130`). The old pins cannot be used: their eq values
`C_s phi8(alpha)^K X^b / D` are not of the form `c * X^j`, so packing would need a 128x128 F2 matrix per group
and suffix coordinate.
Other code that sees the pins: Zook `Par.pins` (fe:876-877) and `profile_digest` (e2e:106-111); Flock's
`r` assembly (ZC:574-583) in the new entry; nothing in `pk/` (grep). The seven constants are F2-independent (rank 7,
computed) as `USO:126-135` demands for Flock's own analyses.

**(b) Challenge-dependent fold.** `fold_table = UniSkipFoldTable::from_weights(8, phi(P))` with
`weights[s] = phi_s(P)`, `s = 8*byte + bit` = R column `s`. Confirmed above (§1.4): the table, round two, the
rounds 3-5 composed pass, the GFNI matrices and the canonical deltas are weight-agnostic. The Flock claim's `z`
is not consumed by Zook except through `drv.z` (zf:21, fe:443), which this design replaces.

**(c) C arm.** Keep the identity-C fold (`fold8`, `s_hat_v_c`); drop its `P^C`-on-Lambda tail (`res_c_s`,
`ntt_extend`, USO:5511-5536). Choice **C1** (prefix embedding `iota(c) = (c, 0)`): C contributes nothing to the
suffix, and the c-claim becomes `vc = sum_{v<128} psi_(v&63)(P) * eq(r[0], v>>6) * s_c128[v]`, i.e.
`bit_weights_c` with `psi_(0..63)(P)` replacing `L^S(z)` (fe:417-421). `s_c128` is computed from `fold8` exactly
as fe:526-541 (combined-bank branch) right after round one and reused by the tail. Alternative **C2**
(`c x 1 = R c`, since `R*1 = (1, 0)` - checked: every suffix row of R has even weight) adds
`R_suffix * cvec` (158 x 64 XORs on `cvec = s_hat` folded over `r[0]`) to the message and uses `phi` for C; it
forces the C fold to finish before the message. C1 is recommended: no added work, and the C fold no longer gates
the message (it gates only the first round-two conversion, which needs `cc = run + vc`, zf:28).

**(d) Zero-knowledge masks.** Replace the 64-coin `V_S * g` mask by an additive mask
`S~ = S + M`, `M = coins[0..158)` uniform, committed in the level-0 carried rows before `r` is drawn.
- Prover: `vsg := sum_t M_t psi_(64+t)(P)` (replaces `V_S(z) g(z)`, zf:21); `run = <S~, psi_(64..222)(P)>`;
  `cc = <S, psi_(64..)> + vc` (unmasked AB claim). `star_ok`, `r1_ok` unchanged in form (fe:447, 504).
- Hidden linear claim: `coef[t] = lam^2 * prod(rho) * psi_(64+t)(P)`, t < 158 (replaces fe:310-312).
- Counts: `Par::ncoins` = `158 + 3l + 3 + 2 l2 = 257` (was 163, fe:105); `Coins::g` slice length 158 (fe:138)
  and every coin offset after it (`zcm`, `gad`, `lcm`, fe:139-141; `coin_side` `o`, fe:315); front cells 257
  (e2e:63 `NCOIN`; `qverify_params.rs:100` `front_cells`); carried rows `C0ROWS` 6 -> **9** (`9*32 = 288 >= 257`,
  e2e:61-62; `qopen_params.rs:107` and `qverify_params.rs:93` level-0 `c`). Level-1 carried rows stay 21
  (`ceil((320+9)/16) = 21`; inference from the `reduced_a` comment, `qopen_params.rs:121-124`).
- Simulatability argument (same template as today, not a proof): `S~` is uniform and independent of the witness
  because `M` is; `P` is public coin; the only other place `M` appears is the single hidden linear claim, whose
  coefficient vector on the coins is public, so the simulator samples `S~` uniformly and the HLC is consistent by
  construction. Soundness with the mask: `M` is fixed by the commitment before `r`, so `S~ - M` is a message fixed
  before `P`, and the distance argument applies to `(0, S~ - M)`.
  **Open obligation O-ZK** in §4.

**(e) Verifier changes and cost.** `verify_front_with_dummy` (fe:599-648): shape `skip.len() == 158`; pins;
sampler loop on the transcript (per attempt: `x = sample_f128()`, `sel = sample_f128()`, slot = `sel & 3`, root
bits `(sel >> 2) & 7`; y-roots ordered as u128 integers; AS roots `{z0, z0+1}` ordered as u128; cap 4096 attempts,
failure probability `(31/32)^4096 ~ 2^-187`; on exhaustion abort); `psi` (222), `phi` (64); `run` as above;
`eqq`, `canonical_dummy_coefficient`, `comb_table_with_dummy` with `phi` (fe:343-391); `bit_weights_c` with `psi`
(fe:417-421); `coin_side` coefficients (fe:310-312) with `psi_(64+t)`; `Pub.z` replaced by the evaluator
values; `parse_front` `ns = 158` (e2e:529-545); `profile_digest` binds an AG code digest (R rows, E table, eta,
`g_i`, sampler spec, pins) instead of `dom.s, dom.lam` (e2e:109).
Cost (**estimate**, not measured): `psi`: precompute `x^k y^j m_a` for k <= 49 (about 1,600 F128 products),
then about 1.5e5 u128 XORs, one inversion of `eta(x)`, 222 products; `phi = R^T psi`: about 5,100 XORs (R has
64 + 158 x 31.8 ones). Sampler: about 32 attempts x (one batched inversion of `x(x+1)(x^10+x^4+1)`, about 100-150
products, 5 AS solves of <= 128 u128 XORs each). Total about 0.1-0.3 ms against a 4.3 ms verifier
(CHECKPOINT.md); the removed Lagrange work is a few microseconds. Same code runs in the prover (critical path,
single thread).

**(f) Proof size.** Front cells 163 -> 257: **+94 x 16 = +1,504 B** (message 1,024 -> 2,528 B). Opening rows are
`lv.m()` = 32 cells per query (e2e:570), independent of K0, so +3 carried rows add no opened bytes
(inference from the parser). The serializer model maximum 496,192 B (`qverify_params.rs:90`) becomes 497,696 B,
leaving 2,304 B below the 500,000 B bar; measured proofs (472-478 KB, CHECKPOINT.md) become about 474-480 KB.

**(g) Displaced and added prover work.**

| item | today | AG | source |
|---|---|---|---|
| AB projection inside witness generation (writes the 512 MiB `Round1AbInner`) | 31.6-32.1 ms (W2-W3, T1 control) | removed (`ab_out = None`) | measured, T1 |
| round-one AB arm (URM) | 12.3 ms wall, counted as 9/16 x 12.3 = 6.9 ms | removed | measured X; 9/16 assumed |
| AG suffix kernel (GFNI, 16 thr, random weights) | none | 25.6-26.6 ms | measured, T1 |
| eq weights for 2^19 groups | none | about 0.1 ms (one product per group, tensor) | estimate |
| sampler + psi + phi + fold table | Lagrange + table about 0.01 ms | about 0.1-0.3 ms serial | estimate |
| C arm `P^C` lift (`res_c_s`, NTT extend of 64) | small | removed | inference |
| `vc` from `fold8` (8,192 products) | in tail | moved earlier, reused | estimate 0.05 ms |
| skipping dead words 241..255 of each block | n/a | about -6% of kernel (-1.5 ms) | estimate, not in T1 |
| coins +94, carried rows +3, serialization +1.5 KB | n/a | negligible | inference |

Net, **best count: about -12 ms** (range -10 to -14 ms; T1's screen gives -12.4 to -13.0 ms before the estimated
items) on the 0.1847 s baseline (about -6.5%). Uncertain: co-scheduling of the core-bound AG kernel with the
memory-bound C fold (today the C arm overlaps the AB arm on 7 of 16 threads; its standalone time is not in T1),
and the 9/16 factor. This does not reach the session target 0.0954 s by itself.

---------------------------------------------------------------------------------------------------------------------

## 3. Implementation plan (experimental copy `~/zx6-ag`; never in the baseline tree)

Step 0 - constants and scalar algebra (new `src/ag_code.rs`, included by `qe2e_x86.rs` like zfront.rs).
- Generator script (Python, run locally, `-I`) parsing `cert/*.sage` and `paper_instance.json` into Rust consts:
  `R: [u64; 222]`, `E: [[[u64; 4]; 8]; 222]` (bit k = coefficient of x^k; deg <= 49 fits), `ETA: u64`,
  `g_i` numerators (4 per i, by y-power) and denominators, `D`. Record SHA-256 of each source file and the repo
  commit (T1 used `84f045a0`) in the header.
- Functions: `as_solve(alpha) -> Option<F128>`, `quartic_roots(x) -> Vec<F128>`, `sample_point(ch) -> Pt`,
  `psi(&Pt) -> [F128; 222]`, `phi(&psi) -> [F128; 64]`, `ag_product(a, b) -> [u64; 3]` (from ag_screen.rs:94-113).
- Oracles: (T0.1) `R` equals `paper_instance.json`; (T0.2) for 64 sampled points and random `u, v in F2^64`:
  `C(u)(P) * C(v)(P) == C*(B(Ru, Rv))(P)` and the same for random `u, v in F128^64` (bilinear product rule,
  mirrors sage:692-706); (T0.3) `phi` via `R^T psi` equals the direct base evaluator (cross-multiplied);
  (T0.4) sampled points satisfy all four equations and `d eta != 0`; (T0.5) sampler histogram sanity on a small
  subfield is impossible (curve over F2 only) - instead check that slot/root bits are consumed exactly as specified
  by a transcript replay test; (T0.6) closed-form quartic roots satisfy the quartic and their count matches the
  F2 kernel dimension of `L_x`.

Step 1 - scalar reference of the whole new round one (`ag_ref` mode, small instance).
- Toy stacked instance: `ks = 6`, `cb = 7`, `nb` small (e.g. 3), three live quarters + dummy, random satisfying
  bits `a, b`, `c = a AND b`. Reference computes, directly from the definitions: `S` (per-x products, eq weights
  from the full `r`), the prefix (must be 0), the grouped value via `X^j / D7` packing (must equal `S`), and after
  sampling `P`: both sides of `sum_x eq(x,r)[a'(x) b'(x) + c''(x)] == <S, psi_(64..)(P)>`.
- False-witness: flip one bit of `c` (prefix nonzero for random `r`; the identity at `P` must fail), flip a bit of
  `a` in quarter 3 (with `live3 = false`).

Step 2 - flock-core refactor (copy of the x86 tree in `~/zx6-ag/tree`).
- Extract ZC:896-1640 (after the round-one transcript) into
  `pub fn prove_after_skip<C>(a, b, m, padding, r: &[F128], fold_table: &UniSkipFoldTable,
  r2_canon_rows: Option<Vec<F128>>, peq_early: Option<SplitEqGhash>, ch: &mut C) -> (ZerocheckProof-like, ZerocheckClaim)`;
  the old entry calls it. Oracle: proof bytes of the unchanged Zook build are bit-identical before/after
  (fixed-input SHA-256 `be7d5df7...`, CHECKPOINT.md).
- Make `UniSkipFoldTable::from_weights` `pub`; expose `round1_c_fold4_from_block_major_z_with_canon_side` (or use
  the `pub` `round1_c_fold4_from_block_major_z`, USO:5224) for the C capture without the AB arm.

Step 3 - Zook AG round one (`zfront.rs`, new `fn front_stacked_ag` and `Zc::skip_ag`).
- `drv.start()` with AG pins; `rayon::join(AG kernel, C fold)`; AG kernel = ag_screen's `streamed_gfni`
  (`ag_screen.rs:342-357`) over quarters `0..ZOOK_LIVE_QUARTERS`, real group weights from the eq tensor, dead words
  skipped; returns `S` (158).
- `skip_ag(S, s_c128)`: mask, observe 158 cells, sample `P`, `psi`, `phi`, `run`, `vc`, `cc`, `vsg`; build the fold
  table; call `prove_after_skip` with `StackCh` starting at stage 3 (adjust the stage count check zf:86).
- Witness: `ab_out = None` in `generate_stacked_fast_source` (e2e:404-408); remove `ab_pre`.
- Unit oracle: at full size, the AG kernel's `S` equals a sampled-group scalar recomputation (1,000 random groups
  with their real weights, plus the sum over all groups in a slow pass in `check` mode).

Step 4 - front end / verifier / opening shape (`qe2e_fe_x86.rs`, `qe2e_x86.rs`, `pk/`).
- `Dom` -> `AgEval { psi, phi }` in `tail_with_dummy`, `eqq`, `canonical_dummy_coefficient`, `bit_weights_c`,
  `coin_side`, `verify_front_with_dummy`; `Msgs.skip` 158; `Par::ncoins`; `NCOIN = 257`, `C0ROWS = 9`;
  `qopen_params::design_q` and `qverify_params::design_q` level-0 `c = 9`, `front_cells = 257`; re-run
  `params.validate()` and the ledger model for the new K0; `profile_digest`.
- Leave the toy and Hub (three-instance lockstep, fe:905-960) paths on RS or gate them off.

Step 5 - end-to-end tests (`e2e` modes).
- `test`: honest proof verifies, all six self-checks true (`star/r1/r2/chain/stat/hlc`), dense HLC cross-check,
  existing tamper suite, plus new tampers: one suffix cell, one sampler-relevant transcript cell (forces another
  point), fold table built from `L^S`-style wrong weights, C weights `phi` instead of `psi`, mask coin cell.
- `false`: the four false witnesses (e2e false mode) are rejected; they run with `live3 = false`.
- Both `ZC_CANONICAL=1` (brand: `r2_canon_rows` path) and `ZC_CANONICAL_GENERIC=1`.
- Fixed-input determinism (same proof bytes twice).

Step 6 - timing (only with task authorization): fresh same-session control (`time 7`, `FLOCK_ZC_TIMING=1`) vs
AG build; report prover, proof size, verifier, security level for both (comparison-metrics rule).

---------------------------------------------------------------------------------------------------------------------

## 4. Open questions that block correctness or security

- **O1 (C embedding).** C1 is my design choice; the paper treats only `a o b` (its §2.3 has no C term). Needed: a
  written soundness proof of the round with `iota(c) = (c, 0)` and the hidden `vc` discharged by the statistics/HLC
  with weights `psi_(0..63)(P) eq(r[0], .)`; and confirmation that every consumer of the C claim
  (fe:417-421, 542-556, link chain) is weight-agnostic.
- **O-ZK (masking).** Zook's front-end ZK is unproved (fe:2). The AG change keeps the template (uniform message,
  one linear relation on coins through the HLC) but needs (i) the simulator statement with 158 coins, (ii) that the
  opening reveals no further linear functional of `M`, (iii) that coins remain independent of opening masks after
  `C0ROWS` 6 -> 9.
- **O2 (soundness ledger).** Insert `eps_1 < 2^-116 + 19/2^128` for this round into the Fiat-Shamir/state-restoration
  accounting of the 100-bit profile. The 2^-116 bound needs `python3 verify.py` (SageMath 10.8) on the pinned repo
  commit; not re-run here or in T1. The 119-bit bound is not certified and must not be claimed.
- **O3 (sampler under Fiat-Shamir).** Uniformity assumes uniform 128-bit challenger outputs and uses exactly the
  slot/root-bit rule of §2.3(e); prover and verifier must agree bit-for-bit (ordering of roots, attempt cap,
  abort behaviour). Decide whether to reject `x` with `d(x) eta(x) = 0` before or after drawing `sel` (either is
  uniform; must be fixed).
- **O4 (pins).** New pins change the zero-check point. Check every analysis that assumed Flock's constants: Zook
  docs (PROTOCOL_Q), the Lean model of the capstone (whether it models pinned coordinates), and any opening argument
  using `(m - 7)/|F|`. The F2-independence facts used here are computed, not proved in Lean.
- **O5 (level-0 shape).** `C0ROWS` 6 -> 9 changes K0 by 3: re-validate the code dimension/rate constraint and the
  100.784662653-bit UD ledger (`qopen_params.rs:103`), and confirm the level-1 carried count (21) by running
  `params.validate()`.
- **O6 (proof-size budget).** Model maximum 497,696 B leaves 2,304 B; any later message growth must be counted.
- **O7 (canonical brand).** `round2_canonical_window_deltas` (ML:2011-2030) reads table columns generically; its
  derivation (ML:1983-2000) relies on witness structure (`B = 1`, `A = z` in rows 0..16), not on Lagrange weights.
  Believed weight-agnostic; must be covered by the `ZC_CANONICAL=1` test.
- **O8 (scheduling).** The net gain depends on running the AG kernel beside the C fold; the C arm's standalone
  time and the 9/16 factor were not measured. If the two arms contend, consider fusing the AG kernel into witness
  generation (where the projection ran) - not designed here.
