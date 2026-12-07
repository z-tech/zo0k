# AG skip, Step 0: code constants, sampler, evaluators (2026-11-30)

Status: **built and all oracles PASS** on the benchmark host (`~/zx6-ag`, docker `bench`, `cargo +1.97.0`,
`--profile challenge`, `-C target-cpu=native`, run under `~/bench-run`). Experimental copy only; nothing is integrated
into the prover yet (Steps 1-6 of [AG_DESIGN.md](AG_DESIGN.md) section 3 remain).

## Files

| file | role |
|---|---|
| [src/gen_ag_code.py](src/gen_ag_code.py) | generator, `python3 -I gen_ag_code.py <F2_human_audit dir> [out.rs]`; parses the certificate files, checks them against each other, emits the consts file |
| [src/ag_code_consts.rs](src/ag_code_consts.rs) | generated (226,545 B, SHA-256 `8d75195d...0e5830`); header records source commit and per-file SHA-256 |
| [src/ag_code.rs](src/ag_code.rs) | module; depends only on `flock_core::field::F128` and `std`; `include!("ag_code_consts.rs")` (resolved next to ag_code.rs) |
| [src/ag_code_test.rs](src/ag_code_test.rs) | oracle program; on the host at `tree/crates/flock-prover/examples/ag_code_test.rs` |

On the host: `~/zx6-ag/src/ag_code.rs`, `~/zx6-ag/src/ag_code_consts.rs`, `~/zx6-ag/src/ag_cert/paper_instance.json`
(copy of the certificate file, read by oracle (a)). Hashes on host and local copy agree (ag_code.rs `63da8970...`,
test `4d1b995d...`). No other files in `~/zx6-ag` were touched.

Source: succinctlabs/AG-skip-Verification-Certificate, `F2_human_audit/`, commit
`84f045a08292b4a3dadc0cbf257f391fe9641fc5`. SHA-256:

```
6675f6f74af854a59818e920e4c29bf25bd76415d62ee97525b2a3bb5479055e  paper_instance.json
8240089c308de2011307b38df192e37884c892da16b1912971a86f5a1cf08461  R_matrix_F2_genus95_candidate.sage
3bb834b5fa4b124e2e3a795e01d555959b95899a3954c6423b9ac80d6a81681e  F2_genus95_candidate_product_evaluator_polynomials.sage
6b3ebdda59215f90b14ccf34f10f3d265aa4fc02c66fc4b205c8a65e7417cf80  F2_genus95_candidate_base_evaluator_polynomials.sage
97d3907824769ccc041dac40f47e7919eb23f7d0a77b191ec130e4bcf738ea33  check_F2_product_properties.sage
1d2df97b09b247609b1794c1434437d44e2b8fb8d6af7062cc22c0ed0cd32ecb  README.md
```

## Constants (names prefixed `AG_` to avoid clashes if the file is `include!`d)

`AG_R: [u64; 222]`, `AG_ETA`, `AG_D` (= (x+1)(x^10+x^4+1)), `AG_H2` (= x^10+x^4+1),
`AG_E: [[[u64; 4]; 8]; 222]` (storage order `[i][a][j]`, bit k = coefficient of x^k; 7,104 nonzero entries,
152,564 coefficient bits), `AG_G_NUM_RAW / AG_G_DEN_RAW: [[u64; 4]; 3]` (g_i as printed, per y-power),
`AG_G_NUM: [[u64; 4]; 3]` (over the common denominator d), `AG_BASE_DEN`, `AG_BASE_E: [[[u64; 4]; 8]; 64]` (test
oracle only), `AG_TR_MASK: [u64; 2]`, `AG_AS_RINV: [[u64; 2]; 128]`, `AG_SRC_COMMIT`, `AG_SRC_SHA256`.
Generator checks: R (sage 0/1 lists) == `R_rows_u64` (json); identity prefix; `row_profile` = 64 values + 64 first +
64 second + 30 third jets; eta equal in json, README and evaluator file; cover order `(1,z3,z2,z2z3,z1,z1z3,z1z2,z1z2z3)`
(confirmed from `cover_basis_exponents` (z1,z2,z3) and the file comment); base curve string in both evaluator files;
`deg E[i][a][j] <= 49 - 2j`; each g_i denominator divides d; the AS right inverse satisfies `G(t)^2 + G(t) = t` for trace-0
t, with bit 0 of `G(t)` clear. The GF(2^128) basis matters only for the trace mask and AS inverse (curve over GF(2)).

## Public API (ag_code.rs)

```rust
pub struct Pt { pub x: F128, pub y: F128, pub z1: F128, pub z2: F128, pub z3: F128 }
pub const AG_SAMPLER_MAX_ATTEMPTS: usize = 4096;
pub fn trace(a: F128) -> u64;
pub fn as_solve(alpha: F128) -> Option<F128>;          // lowest-u128 root; other root = +1
pub fn quartic_roots(x: F128) -> Vec<F128>;             // sorted ascending as u128
pub fn sample_attempt(x: F128, sel: F128) -> Option<Pt>;
pub fn sample_point(next: &mut impl FnMut() -> F128) -> Pt;
pub fn psi_numerators(p: &Pt) -> [F128; 222];           // E_i(P), before / eta
pub fn eta_at(x: F128) -> F128;
pub fn psi(p: &Pt) -> [F128; 222];
pub fn phi(psi: &[F128; 222]) -> [F128; 64];
pub fn ag_extend(a: u64) -> [u64; 4];                   // R a as blocks 64/64/64/30
pub fn ag_product(a: u64, b: u64) -> [u64; 3];          // 158-bit suffix of B(Ra, Rb) (from ag_screen.rs)
pub fn ag_full_product(a: u64, b: u64) -> [u64; 4];     // [a & b, suffix...]
pub fn as_u128(a: F128) -> u128;
```

Include with `#[path = "/work/zx6-ag/src/ag_code.rs"] mod ag_code;` (the file has `//!` docs and a `use`, so the module
form is the supported one; `include!` into a file that already imports `F128` would clash).

## Sampler rule (Fiat-Shamir; prover and verifier must match bit for bit)

At most 4096 attempts, then `panic!("sampler exhausted")`. One attempt:
1. `x = next()`, `sel = next()` - **both always drawn**, before any rejection test (settles the O3 ordering question:
   two challenger outputs per attempt).
2. Reject if `d(x) * eta(x) == 0`.
3. `roots` = distinct quartic roots, sorted ascending as u128 `(hi << 64) | lo`.
4. `slot = sel.lo & 3`; reject if `slot >= roots.len()`; `y = roots[slot]`.
5. For i = 1, 2, 3: `alpha_i = g_i(x, y)` (computed as `(sum_j AG_G_NUM[i][j](x) y^j) / d(x)`; a vanishing denominator
   rejects, impossible after step 2); reject if `Tr(alpha_i) = 1`; `z_i` = lower root (bit 0 of lo clear);
   if `(sel.lo >> (1 + i)) & 1 == 1` then `z_i += 1` (bits 2, 3, 4).
6. Return `(x, y, z1, z2, z3)`.

Agreement with the paper (App. A.4, Section 3.5; certificate `random_curve_point`): uniform x, reject d*eta = 0, order
the fiber, uniform one of **four** slots (reject missing), uniform one of the eight z-triples (reject if any AS equation
is unsolvable). Proposal probability 1/(32 |F|) per point, so uniform on Y. Deviations, none affecting the distribution:
the paper leaves the fiber order unspecified (Sage sorts by its own element order) - ours is u128 order in the GHASH
basis; one draw `sel` supplies slot and the three root bits (equivalent to independent choices); `sel` is drawn even
when x is rejected. Measured mean attempts 34-35 (design estimate about 32).

Implementation: one inversion per attempt (`1/d(x)`, giving `1/(x+1) = h2(x)/d(x)`), closed-form quartic
(`a^2 + a = x(x+1)^2` - note `c/(x(x+1))^2` simplifies to this since `c = x^3(x+1)^4` - then
`b^2 + b = x a / (x+1)`, `y = (x+1) b`), three AS solves for the z_i. AS solve = trace test + 16 byte-table lookups of
the precomputed right inverse (tables built once via `OnceLock`, 64 KiB).

## Evaluators

`psi`: powers x^0..55, seven byte tables of x-power sums (1,540 entries) evaluate each `AG_E[i][a][j](x)` with 7 lookups;
32 basis values `y^j m_a`; 7,104 F128 products; one inversion of eta and 222 products. `phi = R^T psi` by XOR over
the set bits of rows 64..221.

## Oracle results (host output, 2026-11-30)

```
ag_code_test: source commit 84f045a08292b4a3dadc0cbf257f391fe9641fc5
  sha256 ... (six files, as above)
(a) constants
  [ok] R == paper_instance.json R_rows_u64 (222 rows, /work/zx6-ag/src/ag_cert/paper_instance.json)
  [ok] eta == paper_instance.json eta_nonzero_powers
  [ok] rows 0..63 identity
  [ok] eta == README exponents
  [ok] d == (x+1)(x^10+x^4+1), h2
  [ok] suffix rows of R even weight (R*1 = (1,0))
  [ok] deg E[i][a][j] <= 49-2j
  [ok] g_i: hand transcription == raw tables == common-denominator tables (64 random x,y)
  [ok] ag_full_product == B(Ra,Rb) bitwise; prefix a&b (200 pairs)
(e) trace / Artin-Schreier / quartic
  [ok] trace mask == sum of Frobenius powers (128 basis + 2000 random)
  [ok] as_solve: None iff Tr=1; root valid; lowest u128 (2000 random)
  [ok] as_solve == linear-algebra solution set (16 random)
  [ok] quartic_roots == kernel/coset of L_x, count 0|1|2|4 == 2^dimker (402 x; histogram 0:242 1:1 2:109 4:50)
(b) sampler
  [ok] 64 points: quartic + 3 AS equations hold, d*eta != 0; replay == reference sampler (mean attempts 35.0)
(c) product rule / (d) evaluators
  [ok] product rule C(u)C(v) == C*(B(Ru,Rv)), u,v in F2^64 (64 points x 4 pairs)
  [ok] product rule, u,v in F128^64, field block convolution (64 points)
  [ok] negative control: random non-curve point breaks the identity
  [ok] psi == naive evaluation E_i/eta (64 points x 222)
  [ok] phi = R^T psi == direct base evaluator, cross-multiplied; base denominator != 0 (64 x 64)
(f) timing, median of 1000 (single thread)
  sample_point 8.21 us (mean attempts 34.0), psi 26.27 us, phi 2.44 us, total 37.12 us
RESULT ag_code_test: PASS
```

Independence of the oracles: (a) parses the json at run time; g_i are hand-transcribed from the human-readable equation
block of `check_F2_product_properties.sage` and compared with both generated g tables. (e) quartic and AS roots are
recomputed by Gaussian elimination on the F2-linear maps (`L_x`, `a -> a^2 + a`), trace by 127 Frobenius squarings.
(b) every attempt of each transcript is replayed by a reference sampler built from those independent pieces (rejected
attempts must reject, the last must return the identical point), and `sample_attempt` must agree on every attempt.
(c) is the certificate's product identity (B.1) at sampled points, F2 and F128 messages, with an independent field block
convolution; the negative control shows the check is not vacuous. (d) compares `psi` against a naive bitwise evaluator
and `phi` against the certificate's direct base evaluator (own denominator, degree 31), cross-multiplied.
x = 0 and x = 1 are included in the quartic test (2 roots and 1 root; never reached by the sampler).

## Timing

Measured (host, single thread, median of 1000, timed inside `~/bench-run`): sampler 8.2 us, psi 26.3 us, phi 2.4 us,
total 37.1 us. Target was psi + phi under about 0.2 ms; the design estimate for sampler + psi + phi was 0.1-0.3 ms.

## Open items

- O3 is settled for this code (two draws per attempt, u128 fiber order, bits 2..4 for roots, cap 4096 then panic);
  the verifier entry must call the same `sample_point` on its challenger (`sample_f128`) - Step 4.
- Not covered here: soundness ledger (O2: the 2^-116 bound needs `python3 verify.py` with SageMath on this commit, not
  run), C embedding (O1), masking (O-ZK), pins (O4). The profile digest (Step 4) should bind `AG_SRC_SHA256` / a hash of
  the consts file and this sampler rule.
- `psi` could drop the 7,104 products by folding `y^j m_a` into per-(a,j) tables; not needed at 26 us.
- The oracle reads `paper_instance.json` from `/work/zx6-ag/src/ag_cert/` (path argument overrides).
