# CALLING: the Design Q opening prover (`qopen_*`) and verifier (`qverify_*`)

Everything here is an UNPROVED prototype of packed Bizook / Design Q. Conforms to `DESIGN_Q/protocol/INTERFACES.md` draft 0.4
(message order, shapes, pad rules, reshape map, PoW placement, leaf hash). Crate: `rust/bizook-pk`.

## Build and test
```
cd rust/bizook-pk
export CARGO_TARGET_DIR=/private/tmp/<scratch>  RAYON_NUM_THREADS=1
source ../../evidence/FLOCK_COMPARE/DESIGN_Q/raw/env1t.sh          # single-thread / no-GPU switches for timing
cargo build --release --offline --lib --examples
cargo test  --release --offline --lib qopen      # 22 tests (21 prover/stand-ins/dense reference/bridge + 1 qopen_front_adapter)
cargo test  --release --offline --lib qverify    # 28 tests (the verifier worker's suite, plus the bridge test whose name matches)
examples/qopen_bench   [reps] [claims]   # prover timing, full size          -> PROTO/qopen_bench.txt
examples/qopen_check   [dense]           # full-size self checks + dense reference verifier -> PROTO/qopen_check_full.txt
examples/qopen_e2e                       # prover -> REAL qverify verifier, 19 tamperings    -> PROTO/qopen_e2e_full.txt
```

## Prover (`qopen_prover.rs`)
```
let shape = OpenShape::design_q();                       // qopen_params.rs (Design Q, INTERFACES 5)
let mut pr = QOpenProver::new(shape, QRand::from_os(), &aux_f2);   // samples fold-mask coins + W2 pads, builds W2
let w2_root = pr.w2_root();                              // front end absorbs it (row 11) after eta, BEFORE challenge mu; prove() never absorbs it
// front end: absorb O_0 roots, rows 2..14 of INTERFACES 4 on the shared challenger `tr`
let proof: QOpenProof = pr.prove(&mut tr, &L0Input { msg, oracle, kernel, aux_sigma2 }, None);   // Some(claim0) = self-check mode
```
`tr: impl flock_core::challenger::Challenger` positioned after `eta'`. `prove` absorbs/draws exactly rows 15 to 19 of INTERFACES 4
(fold pairs, root of O_(s+1), `grind_pow(16)`, `sample_f128_vec(t)` indices as `lo mod n`, then `sample_f128_vec(t)` zetas; terminal
roots of G_a, G2, mu', gamma, u_a, u2, grind, Q then S2). Openings are not absorbed.

### Inputs a front end must supply (`L0Input`)
| field | type | content |
|---|---|---|
| `msg` | `&[F128]`, `K_0 x 32` row-major (786,709 rows) | body rows `[0,B_0)`: `M0[2^18 k' + c_hi + 4 i][lane] = Z^(k')[32 r + lane]`; pad rows `[B_0, B_0+271)`: fresh uniform; carried rows: the 163 coins column-major (INTERFACES 2) |
| `oracle` | `qopen_merkle::Oracle` | the level-0 commitment of `msg` (rows, 16-byte salts, forest of 2 trees). `qopen_code::encode_sixteenths` + `Oracle::commit` build it (stand-in); a real front end may keep its own commit as long as it can serve rows/salts and Merkle multiproofs (`Oracle::open`) |
| `kernel.claims[iota]` (2: AB, C) | `L0Claim` | `lam[128]`: images `Lambda_iota(beta_b)` (build from the coefficient form of INTERFACES 3.1); `eq_lane[32]`, `eq_chi[4]`, `eq_i[2^16]`, `eq_k[3]`: the tensor factors of the cell point `x^iota` (`claim_from_point(geom, 32, x[25], lam, s)` builds them); **`s[lane*128+v]`: the lane-bank statistic `S^iota[lane][v]`** (INTERFACES 3.2): `S^AB` from the three z-folds (`zvec`), `S^C` from the zero-check round-1 64-bank capture of each sub-instance. `prove_fast_core` at m=30 returns only the 128-vector today, so the lane banks are NOT available; the standalone pass `l0_stat_a_mfr` + `l0_s_from_a` costs 0.48 s per claim (about 0.96 s for two), measured |
| `kernel.carried` | `C_0 x 32` dense | sigma1 on the carried coin cells (INTERFACES 3.1, 3.3), `kernel.carried[row*32 + lane]` |
| `aux_f2` (to `new`) | `n_aux = 129` cells | `rho_sq, s_sq, q_1..q_127` of f2 |
| `aux_sigma2` | 129 cells | sigma2 on the aux cells (zero elsewhere, INV-1) |
| `claim0` (optional) | `F128` | `mu`; only for the prover's self check |

Output `QOpenProof` (+ `bytes()`, `breakdown()`). Timing at full size, single thread, stand-in inputs: about 0.146 s
(`qopen_bench.txt`; load average 6 to 13, not quiet, CPU time = wall time).

## Verifier (`qverify_fold.rs`, bridged by `qopen_bridge.rs`)
```
let params = shape_to_params(&shape, 163);                         // == qverify_params::Params::design_q() (tested)
let qproof = to_qverify_proof(&proof, &w1_roots, &front_cells);    // qverify_proof::Proof (to_bytes()/size() = wire format)
let stmt = Statement { mu, kernel0: Arc<dyn Level0Kernel>, sigma2 };
verify_with_challenger(&params, &stmt, &qproof, &mut ch)           // ch = the front end's challenger after eta'
```
`ch` must be the same transcript the prover used. Standalone flow: `qopen_bridge::front_prefix(&w1_roots, &w2_root)` (labels + level-0
roots + W2 root). Inputs the verifier needs: `mu`; `sigma2` (zeros except the 129 aux cells; INTERFACES 3.3 derives it from absorbed data);
the level-0 kernel as `Level0Kernel::folded(params, eqw_lane) -> Vec<F>` (K_0 values). `QopenKernel` (bridge) implements it from the claims by
the NAIVE definition (about 5 s at full size), independent of the prover's byte tables.

Conventions that already agreed (no change needed on either side): roots absorbed with `observe_bytes`, fold pairs with `observe_f128_slice`,
query draws `sample_f128_vec(t)` with `lo mod n` then zetas, PoW after the roots / after u_a,u2 and before the queries, leaf = BLAKE3 chunk
`cells(le) || salt16`, Flock multiproof order flattened tree by tree, level 0 linear domain (`affine: false`, ambient `[6*2^17, 2^21)`).
(An earlier remark of mine that `qverify_params` had `affine: true` for level 0 was stale: it is `false`.)

## Verified end to end (PROTO/qopen_e2e_full.txt)
The real verifier accepts the full-size qopen proof (468,832 B wire including 163 stand-in front cells and 8 roots; INTERFACES 0.4 estimate
471,779) and rejects 19 tamperings: fold messages, roots of O_1 / G2 / level 0, opened cells of levels 0, 1, 3, G_a, W2, salts, sibling hash, nonces,
u_a, u2, mu', wrong mu, wrong sigma2 on an aux cell. Most tamperings are caught first by the PoW check because a changed message changes the
challenges; wrong mu / sigma2 are caught by the terminal identity (`TerminalKernel`).

## Factored verifier kernel (`qverify_factored.rs`, `qverify_fbridge.rs`; INTERFACES 0.4 5.1, SPEC 12.4)
The verifier loop is generic over `qverify_fold::KernelEngine` (`fold_level`, `switch`, `terminal`). `DenseEngine` is the old dense path.
`FactoredEngine` keeps the kernel as 256 link K-tensors at Frobenius-conjugate points (one per `(iota, k)`) plus one query term per
distinct queried point (505 at most), each `phi * tau[top] * prod_t bits[t][bit_t(low)]`, and a dense tail for the rows above each body.
Fold = multiply `phi` by `prod_t ((1+theta) f_t(0) + theta f_t(1))` over the column bits (top `mu` row bits) and truncate; the tail is reshaped
(column `e div C`, row `e mod C`) and folded; only the last body (192 rows) is expanded. No vector over body rows of levels 0 to 2 exists.

Entry points for the integrated flow (front end = `qfe_front`, assembly):
```
let spec  = qverify_factored::link_spec_from_front(&params, &hlc.x_c, &hlc.x_ab, &hlc.lam_c, &hlc.lam_ab, &hlc.sig1_coins);
let sigma2 = qverify_factored::sigma2_from_aux(&params, &hlc.sig2_aux);          // 129 aux values, order rho_sq, s_sq, q_1..q_127
qverify_factored::verify_factored(&params, hlc.mu, &sigma2, &spec, &qverify_proof, &mut ch)?;
```
`ch` = the front end's challenger just AFTER `eta'` (W2 root already absorbed after `eta`, `mu` NOT absorbed). Point layout: 25 coordinates, lane bits
(5), `c_hi` bits (2), block bits (16), sub-instance bits (2), each low first; `sig1_coins` in coin order (coin `t` -> lane `t div 6`, row `t mod 6`).
`qverify_fbridge::link_spec_from_qopen` converts the qopen stand-in (eq tables + 128 images) into a `LinkSpec` (points from the tables, `lam_k` by a
128 x 128 solve); not needed when the front end hands `x` and `lam` over directly.

Verified (PROTO/qverify_factored_*.txt):
* factored == dense terminal kernel `k'` through all levels (random thetas, random query points and weights) on 4 reduced shapes (bodies 3*2^x and 2^x,
  carried rows, pad rule 1 and 2, rule 2 in the middle); honest reference proofs accepted by both engines, 10 tamperings + wrong mu/sigma2/lam/point/carried/bad folds
  rejected with the same error as the dense engine.
* full size, real qopen proof (468,832 B): factored accepts; the dense reference accepts (5.5 s); the 17 tamperings + wrong mu, sigma2, lam_k, point
  coordinate, carried cell are all rejected. Factored verifier time 16.6 ms median (min 16.0, max 16.9; 7 runs, one thread, load average 8 on the shared machine;
  includes building the 256 link terms, Merkle checks, queries, the terminal; excludes building the `LinkSpec`, 23 ms, which the integrated flow does not need).
* tests: qverify 33 (28 before + 3 factored + entry point + fbridge), qopen 21, all pass.

Not done / mismatches: derivation of `sigma1`/`sigma2`/`mu` stays an input (front end's `verify_front` computes them; not wired). Repeated draws are
merged per distinct position before becoming terms (same value, fewer terms than SPEC's per-draw list). Level `s` query terms need `Wh_t(P)` for `t` up to
`ceil(log2 K_s)`, handled; the conjugate points cost 127 squarings per coordinate (not per `(coordinate, k)`) by walking `k` downwards.

## Front-end adapter (`qopen_front_adapter.rs`; checked against `DESIGN_Q/frontend/NOTES.md` and `qfe_front.rs`, 2026-11-23)
Compared: W2 root absorbed after `eta`, before `mu` (qfe) vs qopen (the caller absorbs; `prove` starts after `eta'`, never absorbs W2 root or `mu`): AGREE.
Aux order `rho_sq, s_sq, q_1..q_127` (qfe `aux`): qopen only uses position (`sigma2[kappa + i]`, `f2 = pads || aux || M_s`), no order assumed: AGREE.
Statistic layout `s[lane*128+v]`, combined over `c_hi`, blocks and sub-instances with `eq(x_k')` (`eq(r[24..26))` for C, `eq(rL[7..9))` for AB), points of 25
coordinates low bit first, `eq` index bit j = coordinate j, `beta_b = x^b`: AGREE with `L0Claim.s` / `claim_from_point`. Coins: coin t at row `t mod 6`, lane `t div 6`: AGREE.
Mismatches (naming/type only; no qopen code change): (1) the opening wants the 128 IMAGES `Lambda(beta_b)` (`Stats.img_ab`, `Stats.img_c`), not `Hlc.lam_*`
(Frobenius coefficients, which go to the verifier: `link_spec_from_front`); (2) `Stats.s_*_sub` are not consumed; (3) `qopen_prover.rs` header described the old order
(root before lambda, aux = gadget cells): FIXED (comment only).
```
let oi = qopen_front_adapter::adapt(&shape, &FrontHlc{x_c,x_ab,lam_c,lam_ab,sig1_coins,sig2_aux,mu}, &FrontStats{s_ab,s_c,img_ab,img_c}, &aux);
let pr = QOpenProver::new(shape, rng, &oi.aux_f2);      // inside qfe's commit_w2 callback; front end absorbs pr.w2_root()
let msg_carried = carried_from_coins(&coins, 6, 32);      // carried rows of the level-0 message (rows B_0 + kappa_0 ..)
pr.prove(&mut tr, &L0Input{msg, oracle, kernel: &oi.kernel, aux_sigma2: &oi.aux_sigma2}, None)   // tr after eta'; oi.mu = claim
```
`qfe_front.rs` is an example of the scratch `flock-prover` tree (needs `flock_prover`, `q4_triple.rs`, Flock kernels) and cannot be compiled here without editing it, so the adapter
takes mirror structs (`FrontHlc`, `FrontStats`) that a harness in the scratch tree fills from `FrontOut` (field names identical). Test
`qopen_front_adapter::tests` re-implements qfe's statistic formulas (z-fold weights `eq(rL[5..7))`, `eq(rL[7..9))`, bank layout) on a reduced-size message, feeds them through
`adapt`, checks `s` equals the definition (`l0_stats_naive`), the carried layout, then proves (self-check mode) and the real qverify verifier accepts (wrong mu rejected). NOT tested: real
`FrontOut` values (needs a scratch-tree harness dumping `Hlc`/`Stats`/`aux`; the full-size 2-of-3 shape mismatch checks of NOTES section 3 are qfe's own).

## Verifier speed pass (PART 1; PROTO/qverify_fast_*.txt)
Full-size opening verification (qopen e2e proof, 468,832 B; one thread; load average 11 to 14, so not quiet): **16.6 ms -> 2.0 ms** (median over 100 runs, min 1.95, max 2.29;
the same on the byte path). The real e2e proof from DESIGN_Q/e2e was not regenerated (needs the scratch Flock tree and 5 GiB); the opening is the same code and
sizes, and the peer's own figure (16.3 ms) matches this proof's 16.6 ms before.

Profile before (ms, mean per verification; `qverify_fast_before.txt`): factored terminal expansion 9.24, switches 5.38 (all three), Merkle level rows 0.79 + terminal Merkle 0.27,
fold_level 0.25, G_a / W2 encode checks 0.21 + 0.17, query and zeta draws 0.05, everything else < 0.01.
After (`qverify_fast_after.txt`): switches 0.46, Merkle 0.51 + 0.17, terminal expansion 0.28, fold_level 0.25, encode checks 0.13 + 0.10, draws 0.05.

Peer's guesses against the profile:
* (a) dense tail: partly right, but the cost was in the per-query evaluation of the tail basis values (5.4 ms for 505 queries x 277/134/127 rows). The tail WAS accumulated once per
  level; the per-row product over ~10 set bits was the cost. Now `b_(B+e)(P) = b_B(P) b_e(P)` (B = T 2^x has no low bits), `b_e` split as H[e>>5] L[e&31], accumulated unreduced: 5.4 -> 0.46 ms.
  The much larger item was the final expansion of the last body (9.2 ms): done per row per term; now by doubling per term with unreduced accumulation: 0.28 ms.
* (b) Merkle: 1.06 ms before. NEON four-lane compression of leaves and of each level's parent pairs, in `qverify_merkle.rs` (Flock's batched kernels are not public): 1.06 -> 0.68 ms.
* (c) transcript replay: not a cost in the verifier (draws are 0.05 ms), but the parser is written: `verify_bytes_with_engine` verifies while parsing, one pass.
* (d) zeta draws: one `sample_f128_vec(t)` already; 0.05 ms for all draws. Not a cost.
* (e) terminal encode checks: 0.38 ms before as t x K inner products; now `BasisCtx::eval` (fold over the bits of the coefficient vector, K multiplications): 0.23 ms. Small.
Also `qverify_code::dot` uses deferred reduction (`F256Unreduced`, public in flock-core).

Signature changes (the peer's pk/ copy must be refreshed):
* `qverify_fold`: `verify_with_engine(p, mu, sigma2, eng, &Proof, ch)` UNCHANGED. New: trait `ProofSource`, `StructSource`, `ByteSource`, `verify_core`, and
  `verify_bytes_with_engine(p, mu, sigma2, eng, w1_roots: &[Hash], w2_roots: &[Hash], opening: &[u8], ch)`; `rows_ok` unchanged in signature (now batched inside). Errors added: `Shape("truncated proof")`, `Shape("trailing bytes")`.
* `qverify_factored`: `verify_factored` unchanged; new `verify_factored_bytes(p, mu, sigma2, &LinkSpec, w1_roots, w2_roots, opening_bytes, ch)`.
  `opening_bytes` = wire bytes from the first level-0 fold message on (after roots of O_0, the front cells, the W2 root, z_sq).
* `qverify_code`: `dot` (same result), new `BasisCtx::eval`, new `prof` module (spans; used in qverify_fold only).
* `qverify_merkle`: new `hash_pairs_batched`, `leaf_hashes_batched`, `verify_multiproof_batched`; `verify_forest` uses them (same accept/reject as Flock's verifier, tested).
  Needs `core::arch::aarch64` (std) and `flock_core::field::F256Unreduced`; no new crates.
* `qverify_params`: two new reduced shapes (`reduced_c`, `reduced_d`), no change to `design_q`. Parameters per level still come from one `Params` table.

## Known stand-ins / not built
* Front end: no zero-check/lincheck/witness generator, no capture of `S^AB`, `S^C` (random witness, statistics from the standalone pass), `Lambda`
  images random, coins and aux values random, `sigma1` on coins random, `mu` = honest value computed from the Gram matrix of the stand-in.
  The 163 front cells are opaque random cells (not absorbed in the standalone flow).
* Verifier kernel: the DENSE stand-in (`QopenKernel`, `qverify_fold::DenseEngine`) is kept as the reference (5.5 s at full size). The FACTORED
  verifier (INTERFACES 0.4 5.1) now exists: see the next section.
* `sigma1`/`sigma2`/`mu` are inputs, not derived from absorbed data (INTERFACES 3.3 derivation is the front-end verifier's job; `qfe_front::verify_front` computes them).
* Pad lemmas INV-7' and the two-factor statement are unproved and unchecked by the code.
* Randomness: `QRand::from_os()` for production, `from_seed` in tests; no secret wiping, no side-channel care.
