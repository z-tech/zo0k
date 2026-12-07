# T4: zero-knowledge of the AG-masked round one in zx6-comb (2026-11-30, Round 5, Worker C)

Labels: **[P]** a lemma proved in this note (proof below); **[Pc]** proved here *conditional* on a named inherited
lemma; **[Inh]** inherited from an earlier design document and NOT proved here; **[C]** read from code (file:line);
**[S]** checked by a script in this round (`src/sec_round5/`); **[Cert]** the AG certificate run of AG_VALIDATION.md
(SageMath arithmetic, not a proof assistant). Nothing in this note was benchmarked; no prover or verifier was changed.

Paths: `fe` = `src/zx6-comb/qe2e_fe_x86.rs`, `zf` = `src/zx6-comb/zfront.rs`, `e2e` = `src/zx6-comb/qe2e_x86.rs`,
`pk/` = `src/zx6-comb/pk/`, `SPEC` = G03 SPEC v3.4 (deleted from the tree; `git show 804e671^:evidence/G03/SPEC.md`),
`PQ` = `DESIGN_Q/protocol/PROTOCOL_Q.md`, `[Z]` = Zook paper ePrint 2026/391 rev. 2026-11-16 (`~/Desktop/2026-391.pdf`).

## 0. Result first

**Result type: proved for the AG-specific obligation, conditional on one inherited back-end lemma. The HVZK requirement
of the whole system remains UNRESOLVED**, because that inherited lemma (the Design-Q form of SPEC §9's core-vector
lemma, item M6 below) is not proved for the packed profile, and compiled (Merkle/Fiat-Shamir) privacy belongs to T6.

Exact statement (Theorem T4, §5): *in the IOP model with ideal prover coins, if Lemma M6 holds for the zx6-comb opening
shape, then the zx6-comb protocol (AG round one, 158 masked cells) is perfect honest-verifier zero-knowledge: the
simulator `S_AG` of §3, which never sees the witness, outputs exactly the distribution of the verifier's complete view,
for every satisfying witness and every value of the verifier's challenges, including every query set within the pad
budgets.*

What is proved here (all three items of AG_DESIGN O-ZK):
- (i) **Simulator with 158 coins.** The 257 front-end masks are an invertible 0/1 linear image of the 257 front coins,
  independent of every challenge [P + S: GF(2) rank 257 of 257]. The complete view consists of this front block, the
  back-end core blocks of SPEC §9, and values that are fixed functions of those and of the challenges.
- (ii) **No further functional of the 158 coins `g` is revealed.** Code audit of every place `g` enters (§4, M4): the
  message `S~`, the carried rows of `O_0`, and one public coefficient vector in the hidden linear claim (HLC). The only
  functional of `g` that is not masked again, `vsg = <g, psi_64..221(P)>`, is never sent. The HLC value `mu_hlc` is a
  public function of the transcript, and the HLC holds identically for an honest prover at every curve point P [P, M3].
- (iii) **Independence from the opening masks.** In the code, coins, `O_0` pads, salts and the opening seed are disjoint
  segments of one keyed BLAKE3 XOF stream with a 32-byte seed read from `/dev/urandom` [C]. With ideal randomness they
  are independent. The implementation adds one computational term (XOF as PRF). `C0ROWS` 6 -> 9 does not move the pads:
  they stay at rows `[B0, B0+320)`, and the level-1 carried count stays 21 [C].
- **Adaptive challenges:** the front-block uniformity holds conditioned on every prefix of the view, for challenges that
  are arbitrary functions of the earlier view (Lemma M1). In the compiled protocol the challenges also depend on the
  Merkle roots. Handling that needs hiding commitments and a programmable random oracle; T6 (SEC_MERKLE28.md §5) prices it.

Open obligations (none is specific to AG): M6 (Design-Q back-end core lemma, with the linear level-0 union domain and
pad rule 1 at level 0, PQ N9; the merged blinders, change (A)); the compiled-layer terms (T6).

## 1. Model and objects

- **Relation.** Statement: circuit `(A_T, B_T, pin)` and the profile. Witness: bits `z` packed into body cells (PQ §0).
- **IOP view** (honest verifier, [Z] Def. 4.1/4.3 with the trivial output relation): the verifier's challenges; every
  non-oracle message; and the answers to the verifier's queries into the oracles `O_0..O_3`, `W2`. Merkle roots, salts and
  siblings are compiled-layer objects (T6).
- **Prover coins (ideal model).** Uniform and independent in `F = GF(2^128)`: front coins
  `g (158) | zcm (3L = 78) | rho1, rho2 | lcm (2 L2 = 18) | rho_sq` (257 field elements; `pi = rho1 rho2` and
  `s_sq = rho_sq^2` are derived cells, not coins); pads `p_0 (320 x 32)`, `p_1..p_3`; fold-mask coins `M_0..M_3`; W2
  pads `p2 (102)`; blinders `g_a`, `g2`.
- **Code facts used [C].** Coins drawn at e2e:372-376 (`rng.vec(257)`, slot 238 overwritten by `pi`, e2e:375),
  `rho_sq` e2e:376, L0 salts e2e:378, opening seed e2e:380, L0 pads e2e:388 (after the seed), carried rows e2e:391
  (`Coins::to_carried`, fe:161: coin `t` at row `t mod 9`, lane `t div 9`; the 31 unused cells are 0). Opening randomness:
  `QOpenProver::new` draws `M_s`, `p2`, `g2`, W2 salts from `QRand::from_seed(seed_open)` (pk/qopen_prover.rs `new`);
  later `p_{s+1}`, salts, `g_a` (`prove`). `QRand` = keyed BLAKE3 XOF (pk/qopen_code.rs:62-88). The seed is
  `os_seed()` (e2e:656) in `test`, `false` and `time` modes.

## 2. The complete view, in transcript order

| # | revealed item (wire/transcript) | code | how its law is produced in the proof |
|---|---|---|---|
| 1 | `r_rand` (19 challenges) | fe `Zc::start`, verifier fe:634ff | challenge |
| 2 | `S~ = S + g` (158 cells) | zf:10-15 | front block (M1, M2) |
| 3 | curve point `P` (sampler, up to 8192 squeezes) | fe:625-630, `ag_code::sample_point` | challenge |
| 4 | 26 masked cubic messages `(c0, c2, c3)` and `rho_1..rho_26` | fe:246-262 (`emit`) | front block / challenges |
| 5 | `lambda`; `T = rho1 + lambda a`, `U = rho2 + lambda b` | fe:470-473 | front block |
| 6 | `alpha, beta`; 9 masked lincheck messages `(c0, c2)` and `rL_1..rL_9` | fe:480-500 | front block / challenges |
| 7 | `eta`; [oracle W2] | fe:575-577 | challenge (oracle: queried in 15) |
| 8 | `mu`; `z_sq = rho_sq + sum_k mu^k h_k` | fe:578-583 | front block |
| 9 | `eta'` | fe:584 | challenge |
| 10 | per stage s = 0..3: masked fold messages `(c0, c2)` and `theta_{s,j}` | pk/qopen_prover.rs `stage0`, `run_dense_stage` | back-end block `M_s` (M6) |
| 11 | switch s < 3: [oracle O_{s+1}], PoW nonce, `Q_s` (t_s draws), `zeta_s` | pk/qopen_prover.rs switch loop | challenges |
| 12 | rows of `O_s` at the distinct positions of `Q_s` (all 32 or 16 lanes) | `src.open(&sel)` | back-end block `p_s` (M6) |
| 13 | `mu' = <g_a, k'> + <g2, sigma2>`; `gamma` | `prove`, terminal | function Psi (M6) |
| 14 | `u_a = g_a + gamma v`, `u2 = g2 + gamma f2`; PoW; `Q_3`, `S2` | terminal | back-end blocks `g_a`, `g2` |
| 15 | `O_3 | G_a` rows at `Q_3` (16 data lanes + the G_a lane); `W2 | G2` rows at `S2` | `op_last`, `w2_open` | data lanes: `p_3`; W2 lane: `p2`; G_a, G2 lanes: Psi |

The verifier computes everything else from these (fe:634-700, `verify_front_with_dummy`; pk/qverify_factored.rs):
`run`, `run_zc`, `run_lc`, `comb`, `w^AB`, `w^C`, `lam_C`, `lam_AB`, `sigma1` on the coins, `sigma2`, `mu_hlc`, the
folded kernels, the `z_q`. Not in the view: `S`, `vc`, `vsg`, `a`, `b`, `V^AB`, `D_k`, `q_k`, `h_k`, the statistics
`s_ab`, `s_c` (prover-only inputs of the opening adapter, pk/qopen_front_adapter.rs; they affect only the masked fold
messages), every unopened oracle entry.

## 3. The simulator `S_AG`

Input: the statement and the honest verifier's challenges. In the compiled setting the challenges come from a programmed
random oracle (T6 §5).

1. Sample the **front block** `Y_F in F^257` uniformly: `S~` (158), the 26 x 3 zero-check cells, `T, U`, the 9 x 2
   lincheck cells, `z_sq`.
2. Run the verifier's front-end replay on `Y_F` and the challenges (`verify_front_with_dummy`): this gives `r`, `P`,
   `psi(P)`, `phi(P)`, `run_zc`, `run_lc`, the HLC data `(x_C, x_AB, lam_C, lam_AB, sigma1_coins, sigma2_aux, mu_hlc)`.
3. Run SPEC §7.4's `S^sm` on the opening, adapted to Design Q (merged blinders). Sample uniformly the fold messages of
   every stage, one row per distinct position of each `Q_s` (data lanes), the `W2` lane at each distinct position of
   `S2`, `u_a` and `u2`. Then compute with the verifier's code `run`, `k'`, `sigma2`, `z_q`, and
   `G_a[q] := <u_a, Bas_3(q)> + gamma z_q`, `G2[x] := <u2, Bas_2(x)> + gamma W2[x]`,
   `mu' := <u_a, k'> + <u2, sigma2> + gamma run` (characteristic 2).
4. Output the view in the order of §2.

The witness is never used. The simulator's cost is the verifier's cost plus sampling.

## 4. Lemmas

**M1 (adaptive one-time pad) [P].** Let `c = (c_1, .., c_m)` be independent coin blocks, each uniform on a finite group.
Suppose the revealed blocks are `Y_j = sh_j(w, rho_{<=j}, c_1..c_{j-1}) + B_j(rho_{<=j}) c_j` for j = 1..m, in some
*coin order*. Here each `B_j(rho)` is a group homomorphism onto its target for every value of `rho`, and `rho_j` is
any function of `(Y_{<j}, rho_{<j})` plus randomness independent of `c` and `w`. Then for every `w` the joint law of
`(rho, Y)` equals that of the following process: draw `rho_j` from the same rule, then draw `Y_j` uniformly.
*Proof.* Induction on j. Condition on `(Y_{<j}, rho_{<=j})` and on `c_{<j}`. This conditioning fixes `sh_j`. It does not
depend on `c_j`, because `c_j` occurs in no earlier block and `rho_{<=j}` is a function of the earlier view and of
independent randomness. So `c_j` is still uniform, and the image of a uniform element under a surjective homomorphism is
uniform. Hence `Y_j` is uniform given `(Y_{<j}, rho_{<=j}, c_{<j})`, and in particular given `(Y_{<j}, rho_{<=j})`.
Multiplying the conditionals gives the claim. ∎
Remarks. (a) Within the front block the coins enter linearly through one fixed invertible matrix. M1 then applies with
the front block split into transcript-order sub-blocks. Each row of an invertible matrix is independent of the earlier
rows, so each sub-block is uniform given the earlier ones, even though, for example, `m_{j,2}` also occurs in the
earlier cell `c0_{j-1}`. The general statement: if `A` is invertible and `Y = sh + A c`, where `sh_j` depends only on
`Y_{<j}` and independent randomness, then `Y` is uniform. The conditional law of `A_j c` on the affine subspace
`{A_{<j} c = const}` is uniform because the rows of `A_j` are independent modulo the span of the rows of `A_{<j}`.
(b) In M1 the challenges may depend on the *view*. They may not depend on the coins through the Merkle roots; that case
is the compiled layer (T6).

**M2 (front mask map) [P + S].** Order the 257 front coins as in §1 and the 257 front cells as on the wire (e2e:534-551:
`skip`, `zc`, `T, U`, `lc`, then `z_sq`). Then each front cell equals (a function of the witness and of earlier
challenges) plus row `i` of `A c_F`. Here `A` is a 257 x 257 matrix with entries in {0, 1}, and it does not depend on any
challenge. `A` is invertible.
*Proof.* The mask terms read from code: `skip[t] = S[t] + g[t]` (zf:14); `emit` adds `zs(j+1,1)+zs(j+1,2)+zs(j+1,3)`
(or `zcm[3L-1]` at j = L), `zs(j,2)`, `zs(j,3)` (fe:246-252, `zs` fe:168); `T = rho1 + ..`, `U = rho2 + ..`; the
lincheck adds `ls(j+1,1)+ls(j+1,2)` (or `lcm[2L2-1]`), and `lcm[0]` or `ls(j,2)` (fe:480-500, `ls` fe:172);
`z_sq = rho_sq + ..` (fe:579-582). The matrix is block diagonal: the identity on `g`, on `rho1, rho2` and on `rho_sq`;
a triangular block on `zcm`; another on `lcm`. Order the `zcm` coins as
`m_{2,1}, .., m_{L,1}, tail, m_{1,2}, .., m_{L,2}, m_{1,3}, .., m_{L,3}`. Then `c0_j` is the unique row containing
`m_{j+1,1}` (or `tail`), and `c2_j`, `c3_j` are the identity rows on `m_{j,2}`, `m_{j,3}`. The `lcm` block is the same
with two coefficients. The script `src/sec_round5/front_mask_rank.py` replicates the code's index maps and computes the
GF(2) rank: **257 of 257** (output `front_mask_rank_output.txt`). A negative control (one `g` coin removed) gives 256.
Rank over GF(2) equals rank over GF(2^128) for a 0/1 matrix. ∎

**M3 (honest HLC identity at every curve point) [P, using Cert].** Let the witness satisfy `a o b = c` (with `c = z`,
identity C) in every live row, and let the dummy quarter be as specified (A = z = 0). Then, for **every** `P in Y`,
every coin value and every challenge value, the honest prover's running claims satisfy (*) and R1, R2, BL, BS of PQ
§2, and hence `<msg1, sigma1> + <msg2, sigma2> = mu_hlc` with the AG weights.
*Proof.* For the AG round only. Let `P_vec := sum_x eq(x, r)(a(x) x b(x) + iota(c(x)))` in `F^222`. Its prefix is
`sum_x eq(x,r)(a o b + c)(x) = 0`, because the product is product-systematic and binary-preserving [Cert: "product
systematicity and binary preservation: ok"]. By SEC_C_EMBED.md Lemma E2 (product rule [Cert] plus F-linearity of
evaluation at P), `sum_x eq(x,r)[a'(x) b'(x) + c''(x)] = C*(P_vec)(P) = <S, psi_64..221(P)>`. With
`run = <S~, psi_64..(P)> = <S, psi_64..> + vsg`, the masked sumcheck of PQ step 4 starts from the true value
`sum eq a'b' + vc + vsg`, with `vc := sum eq c''` and `vsg := <g, psi_64..>`. From there the identities of PQ steps 4-9
are exact algebra that does not use the form of the weights (PQ N3-N7 completeness; the trace-dual identity holds for
arbitrary bit weights, PQ N6). The coefficient of coin `g_t` is `lambda^2 P_rho psi_{64+t}(P)` (fe:327, `wmask =
psi[64..]`, fe:628), matching `lambda^2 P_rho vsg`. ∎ (Evidence, not proof: prover self-checks `star/r1/r2/chain/stat/hlc`
true in `test`; AG_VALIDATION Step 1 A4 "mask: run - vsg == <S, psi_suf>".)

Consequence: `mu_hlc` (verifier-computed) and the simulated `mu'` are the same functions of `(challenges, Y)` as in a
real run. The final linear check and the terminal checks hold in simulation by construction. This is SPEC §9's
L-COMP, and it is where the AG change enters the back-end argument.

**M4 (exposure inventory of the 158 coins `g`) [C].** In the measured code, `g` occurs exactly in:
1. `S~ = S + g` (zf:14). Covered by M2.
2. `vsg = <g, psi_64..(P)>` (zf:27). Prover-internal; it enters only the unsent coefficient `c1` of the first masked
   cubic and the self-checks. It is never serialized (wire: e2e:495-503 front cells; pk/qverify_proof.rs `to_bytes`).
3. The `O_0` carried rows (e2e:391), and through them:
   (a) the `O_0` codeword at the queried positions, masked by `p_0` per lane (M6, PAD(0));
   (b) the level-0 fold messages, as `<F, k>` partial sums whose kernel `sigma1` on carried coin cells is
   `lambda^2 P_rho psi_{64+t}(P)` (public), masked by `M_0` (M6, SM3);
   (c) the folded vector `v` (carried region of `O_1`): `O_1` openings masked by `p_1`, later fold messages by
   `M_{s}`, and the terminal `u_a` by `g_a` (M6).
4. The HLC (fe:327): a public coefficient vector. The value `<g, coef>` is never revealed on its own; only `mu_hlc`, a
   function of the view, is used (M3).
No other code path reads the coins `g` (`grep` over `src/zx6-comb` for `co.g(`, `.g(self.p)`, `vsg`, `AG_S`: AG
path zf:11-27; RS paths zf:36-46 and fe:231-242, not taken when `nmsg = 158`, zf:74; the check-mode slow path fe:1238,
which is a prover-side diagnostic; the self-checks fe:463, fe:520; `Coins::from_carried` and `to_carried` only for the
layout).

**M5 (independence of coin families) [C + model].** In the ideal-coin model every family in §1 is uniform and
independent. In the code all families are disjoint segments of one keyed BLAKE3 XOF output stream (`QRand`), and
`seed_open` is itself a segment of the first stream. Under the assumption that the XOF keyed with a uniform secret
32-byte key is a PRF, the real coins are computationally indistinguishable from ideal ones, with the PRF advantage as an
added term (T6 ledger). No coin family is reused. `QRand::from_seed(seed_open)` is constructed once, inside the single W2
callback (e2e:458-463). The pads `p_0` follow the opening seed in the stream (e2e:380, 388), so they are disjoint from
every opening draw.

**M6 (Design-Q back-end core lemma) [Inh: NOT proved here].** Statement needed. Fix the front block, i.e. condition on
`(w, front coins, front challenges)`. Then the back-end core blocks `Y_B` (fold messages of each stage; data-lane rows of
`O_s` at `set Q_s`; the `W2` lane at `set S2`; `u_a`; `u2`) satisfy the hypothesis of M1 in the coin order
`p_0, M_0, p_1, M_1, p_2, M_2, p_3, M_3, p2, g_a, g2`. Every other read cell (`G_a` lane at `Q_3`, `G2` lane at `S2`,
`mu'`, `z_q`) is a fixed function `Psi` of `(x, rho, Y_F, Y_B)`.
Sources and status:
- SPEC §9 (core vector, triangular coin order, `S^sm`; review verdict ACCEPT, with Lean lemmas
  `affine_highPad_uniform` [EST-local] for PAD(s) on affine domains). That is review evidence for the SPEC profile.
- Design-Q deviations not covered by SPEC: level 0 on the LINEAR ambient range `[7 2^17, 2^21)`
  (`pk/qverify_params.rs:102`, INV-7'), with pad rule 1 above a body `3 * 2^18` (PQ N9: "the two-factor statement and
  INV-7' are unproved"; numerical check `DESIGN_Q_CHECK/GRIND_PAD_CHECK.md`); merged blinders (change (A): `G_a` is a
  lane of `O_3`, committed at the last switch; `G2` is a lane of `W2`, committed after `eta`; pk/qopen_prover.rs); the
  HG profile (L1 domain `2^17`, `kappa_1 = t_1 = 156`).
- Budget hypotheses, checked in code: `kappa_s = t_s` for every level, and `kappa2 = t2 = 102`
  (`pk/qverify_params.rs:93-98`), so `|set Q_s| <= kappa_s`. NOTE: `Params::validate` (pk/qverify_params.rs:63-82) does
  **not** check `kappa_s >= t_s`; the equality holds only by the hard-coded profile. Recommendation: add the check.
- Kernel zero on fresh pads: the level-0 verifier kernel has claims on body rows and coin coefficients on carried rows
  only (`link_spec_from_front`, pk/qverify_factored.rs:335-352); later kernels are LAY-DP with `None` pads
  (`lay_dp(&kvec, ls, nx, None)`). INV-1: `sigma2` is zero on `p2` and on `M_s` (`sigma2_from_aux`,
  pk/qverify_factored.rs:355-360).
- What AG changes in M6's hypotheses: only the coin coefficient vector (public) and `C0ROWS` (6 -> 9: the carried
  region grows by three rows above the pads; pad positions `[786432, 786752)` unchanged, e2e:61-67; level-1
  `C_1 = ceil(329/16) = 21`, unchanged). SPEC notes that "the privacy blocks do not use any structure of the kernel"
  (PQ N8). **M6 is therefore exactly as open after AG as before it.**

## 5. Theorem T4 [Pc: conditional on M6]

*Statement.* In the IOP model with ideal coins (M5), for every statement, every satisfying witness, and every
challenge rule of the honest verifier, the verifier's view of zx6-comb has the same distribution as the output of
`S_AG`.
*Proof.* Coin order: front coins (one block, made of M2's transcript-ordered sub-blocks), then the M6 order. Front block:
by M2, `Y_F = sh_F(w, rho) + A c_F` with `A` invertible and independent of `rho`. Here `sh_F` collects the
witness-dependent unmasked values; the shift of the cell at transcript position j depends on challenges drawn before
it. M1 (remark (a)) gives `Y_F` uniform given every prefix, for adaptive challenges. The front shifts do not involve
`p_s, M_s, p2, g_a, g2`: the front end reads only body cells and front coins (zf:90-153; fe:453-600), never pad rows.
Back-end blocks: by M6 they satisfy M1's hypothesis with shifts that may depend on the front coins (through the carried
rows and `pi`) and on `w`. Those are earlier coin blocks, as M1 allows. M1 therefore gives `(rho, Y_F, Y_B)` the law
"challenges by their rule, Y uniform". `S_AG` samples exactly this law. Every remaining read cell is `Psi(x, rho, Y)` by
M6. Its value in the real run equals `Psi` because the claim chain is consistent for an honest prover: M3 for the front
end, SPEC L-COMP for the back end. So both views are the same function of identically distributed `(rho, Y)`. ∎

*Error.* zeta = 0 in the IOP model. With real randomness: + the PRF advantage of the keyed XOF (M5). Compiled layer:
T6 Lemma H3.

## 6. Adaptive challenges: what is and is not covered

- **IOP, honest verifier:** M1 already allows each challenge to depend on the whole earlier view. In particular, P
  (sampled from the transcript after `S~`) and the query sets (drawn after PoW) may depend on earlier messages.
  Uniformity of each new block holds for every challenge value, because each `B_j(rho)` is onto for every `rho`. For the
  front block, `A` does not even depend on `rho`.
- **Query-dependent surjectivity:** for the `O_s` rows, `B_j(rho)` is the pad map restricted to the drawn positions. M6
  needs it onto for every position set within the budget, not only on average. SPEC PAD(s) is stated that way ("every set
  of <= kappa_s distinct query points"). Repeated draws are handled by `sorted_unique` (pk/qopen_prover.rs).
- **Fiat-Shamir:** the challenges are `H(transcript)`, and the transcript contains Merkle roots, which are functions of
  every coin. M1 does not cover that dependence. The standard route is: roots of salted trees are simulatable from uniform
  strings in the random-oracle model ([Z] App. B, Lemma B.2 pattern), and the simulator programs `H` at the
  (high-entropy) transcript prefixes. Terms: SEC_MERKLE28.md Lemma H3 (`q N / 2^128` for salt guessing, without a
  position index in the leaf hash; `q * 2^13.3 / 2^224` for programming). The PoW nonces are the smallest valid nonces
  for the state digest, so a simulator holding the oracle can recompute them.
- **Malicious verifiers:** not claimed (HVZK only), as in [Z] and PQ §6.

## 7. Relation to the published construction

[Z] Lemma 6.5 proves HVZK of its own sumcheck mask jointly with uniform-query oracle answers (§6.3, coset argument).
[Z] Lemma 9.4 (private zero-evaders) is used only by OOD samples. zx6-comb is all unique-decoding and sends no OOD answer,
so Lemma 9.4 does not apply; it would again for any list-decoding profile (LD_IMPL). [Z] §11 is the RS instantiation; its
App. B shows unsalted hiding when one extra seed coordinate is added. Zook's packed front end (PQ N2-N7) and the AG round
are **not** constructions of [Z]. This note uses [Z] only for definitions (Def. 4.1-4.3) and as an analogue.

## 8. What this does not establish

- M6 for the Design-Q back end (above). The AG change neither creates nor removes this gap.
- Soundness of anything (T5).
- Compiled ZK: salted-leaf hiding, programming, PRF of the XOF. These are T6.
- The canonical-brand / `ZC_CANONICAL` paths: they change prover kernels only (AG_DESIGN O7), not the view.
- Toy and Hub (RS) paths.

## 9. Review requested

A reviewer independent of this note should check:
1. **M2 replication.** `front_mask_rank.py` reproduces `zs`, `ls`, `emit`, the lincheck message assembly and the
   wire order of e2e:534-551 exactly, including the `j = 1` special cases and `tail` placement. Re-derive the
   triangular order by hand for L = 3, L2 = 2.
2. **M4 completeness.** Search `src/zx6-comb` (and the server copy `~/zx6-comb`, read-only) for every read of
   `Coins::list[..nmsg]`, `vsg`, `vc`, `S`, `AG_S`. Confirm that none reaches the transcript, the proof bytes, a
   `println!` used by the verifier, or any public value other than through `mu_hlc`.
3. **M3.** Confirm that the AG reduced-claim identity (SEC_C_EMBED.md Lemma E2) holds at every point of Y as an identity
   of functions, not only at sampled points. That is, that the certificate's "block_convolution_symbolic_check: ok (all
   222^2 coefficients)" is a function-field identity.
4. **M1 hypotheses.** Check that no front shift depends on `p_0` (the front end never reads pad rows). Check that the
   level-0 fold kernel is zero on the pad rows `[786432, 786752)` in both the prover's `stage0` and the verifier's
   factored engine.
5. **M5.** Check the stream order (e2e:372-391; `QOpenProver::new` / `prove`). In particular: `seed_open` is not reused;
   the parallel `fill` (pk/qopen_code.rs:74-83) yields the sequential stream (no overlap between `salts` and later
   segments); and the 32-byte OS seed is the only secret.
6. **M6 deviations.** Whether the merged-blinder change (G_a committed before the last stage's fold challenges, G2
   before all fold challenges) is compatible with SPEC INV-3 for *privacy* (G_a and G2 lanes as Psi). Whether the
   linear level-0 range `[7 2^17, 2^21)` meets the PAD(0) hypotheses with rule-1 pads (PQ N9).
7. **Counterexample search.** Try to construct two satisfying witnesses whose real views differ in law. Candidates: a
   view item outside the §2 table; a query set larger than `kappa_s`; a coin reused across families.
