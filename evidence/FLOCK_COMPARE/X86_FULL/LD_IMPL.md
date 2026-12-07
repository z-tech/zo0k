# List-decoding opening profile, implemented and measured (zx6-ld, 2026-11-30)

**Status.** The profile is an implemented prover and verifier. Its full-size tests pass and it was timed against
`~/zx6-ag` in four same-session A/B/B/A runs. Its security is a **modeled bound**: published theorems plus our own
composition steps. Nothing here is proved for packed Zook, and the Lean capstone (unique decoding) does not cover it.

## 1. Result first

- **Implemented and correct on every check run.**
  - Prover and verifier (factored and dense engines), wire format, parser and `profile_digest` binding are all done.
  - `run.sh test`, `false` and `sparse-test`: **PASS**. The test suite includes new tampers of the OOD answers, the
    fold-grinding nonces and the gamma nonce, and a cheating prover that lies about one OOD answer and re-grinds
    consistently. Both engines reject that prover with `TerminalKernel`, at each of the 3 switches.
  - A runtime rank check confirms that the OOD answer can be simulated (one check per level, on every self-checked proof).
- **Modeled security and size.**
  - 100.651 bits under our multilinear zero-evader bound; 100.530 bits under the more conservative univariate bound
    that `ld_model.py` uses. Both are above 100 and above the model's 100.5 margin.
  - Modeled maximum proof 498,520 B, including the AG build's 1,504 B of front cells.
  - **Largest measured proof over all 336 timed proofs: 480,760 B**, below 500,000 B.
- **Not faster end to end.** Final build, sessions s1-s3, mean of the six per-log medians per arm:

  | | A = `zx6-ag` (UD) | B = `zx6-ld` (LD) | B − A |
  |---|---|---|---|
  | Total, seed to proof file | 170.07 ms | 169.78 ms | **−0.28 ms (−0.17%)**, within noise |
  | Opening | 27.15 ms | 26.62 ms | −0.53 ms (−2.0%) |
  | Verifier | 4.40 ms | 4.53 ms | +0.13 ms |
  | Proof bytes (min-max) | 472,320-479,728 | 473,080-480,760 | about +1 KB |

  - Halving the L1 and L2 domains saves about 3.8 ms, as estimated.
  - Two costs eat most of it:
    - fold grinding, which the [BCHKS] Thm 4.6 constant over GF(2^128) makes necessary: +2.2 ms, of which the four
      19-bit L1 rounds are 1.6 ms;
    - the OOD answers and kernel terms: +0.85 ms.
  - The earlier 3.5-4.5 ms estimate (OPENING_DESIGN §3.2) assumed about 15-bit fold grinding with Flock's constant
    (about 0.03 ms per level). The ledger here needs 19/17/14 bits.
- **Verdict.** The profile works and meets the bit, byte and zero-knowledge requirements as modeled. It does not
  measurably speed up the prover (−0.17%) and should not replace `zx6-ag` on speed grounds. §6 lists what would have
  to change for it to pay.

## 2. Exact profile and ledger

The profile was fixed with `ld_model.py`'s own functions (`make_level`, `choose_gf`, `ledger`, `proof_bytes`), run by
`src/zx6-ld/ld_profile_ag.py` (output in `src/zx6-ld/ld_profile_ag_output.txt`). The run uses the AG level 0
(C_0 = 9, K_0 = 786,761), fixed domains 2^21·9/16, 2^17, 2^13, 2^11, eta = 0.035 at levels 1-3, the printed
Thm 4.6 m, and t_ood = 1. The C_0 = 6 control reproduces LIST_DECODING.md's row exactly: 100.530 bits, maximum 497,016 B.

| Level | mu | B | C | kappa | K | n | rate | regime | delta | list L | queries t | query PoW | fold grinding |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 5 | 786,432 | 9 | 320 | 786,761 | 1,179,648 (2^21·9/16) | 0.667 | UD | 0.1665 | 1 | 320 | 19 | none |
| 1 | 4 | 49,152 | 21 | 135 | 49,308 | **131,072 (2^17)**, was 2^18 | 0.376 | Johnson, eta 0.035 | 0.3517 | 6 | 135 (was 112) | 19 | **19 bits × 4 rounds** |
| 2 | 4 | 3,072 | 10 | 142 | 3,224 | **8,192 (2^13)**, was 2^14 | 0.393 | Johnson | 0.3377 | 5 | 142 (was 114) | 19 | **17 × 4** |
| 3 (rule 2) | 4 | 192 | 10 | 70 | 326 | 2,048 | 0.159 | Johnson | 0.5664 | 9 | 70 (was 111) | 19 | **14 × 4, + before gamma** |
| W2/G2 | – | – | – | 102 | 265 | 2,048 | – | UD | – | 1 | 102 | (Q_3's) | – |

Other parameters:
- **OOD samples:** 1 per switch (0→1, 1→2, 2→3), so 3 answers (48 B).
- **Grinding nonces:** 13 for fold rounds and gamma (104 B).
- **Pads for the OOD answer (r_ood ≥ t_ood):** the slack cells of each level's carried block, filled with fresh
  randomness (kernel zero). There are 7, 4 and 8 cells at levels 1, 2 and 3. `validate` requires
  `C_s = ceil((K_{s-1} − B_{s-1} + t_ood)/m)` and a slack of at least t_ood.
- **Code:** later cells 4.49 M → 2.26 M.
- **Bytes:** modeled expected 477,539 B, maximum 498,520 B (both include the 1,504 B of AG front cells).

**Ledger** (the sum of all round errors, each divided by the grinding immediately before its challenge, must be below
2^−100.5). Terms are given as log2 values.

| Term | Value | Statement it comes from |
|---|---|---|
| front: FRONT·L_0/\|F\| | −119.39 | [Z] Thm 12.2 pattern (Λ of the input code) applied to the packed front end: **ours** |
| fold0, level 0 UD (model.py terms) | −102.88 | [Z] Lemma 3.20 / Thm 10.2 with UD list 1: model.py convention, **ours** |
| ood0 / ood1 / ood2 | −119.51 / −120.36 / −118.96 (with ld_model's univariate bound: −104.24 / −108.70 / −110.31) | [Z] Lemma 9.1 / 9.11 (published): L′²/2 · eps_zero. eps_zero = nvars/\|F\| for the eq zero-evader (Schwartz-Zippel, standard); using that evader here is **ours** |
| query0 / query1 / query2 | −103.09 / −103.40 / −103.39 | [Z] Lemma 9.11 / Thm 10.2 (published): (1−δ)^t / 2^19 + L′(t+t_ood+1)/\|F\|. 19-bit grinding credit: **ours** (as model.py) |
| fold1 / fold2 / fold3 (incl. base challenge gamma) | −104.42 / −106.52 / −106.21 after 19/17/14 bits | [BCHKS] Thm 4.6, printed m (published; proof is a sketch, separable case); [Z] Lemma 3.10, Lemma 3.20 remark (factor 2 via [Jo26]), Thm 9.12/10.2, Thm 8.1 base case (published). Fold-grinding credit: **ours** |
| base: (n·[UD] + L + n_W2 + 1)/\|F\| | −116.99 | [Z] Thm 8.1 plus model.py's W2 terms: **ours** |
| last-level and W2 queries | −103.03 | [Z] Thm 8.1 (1−δ)^t; W2 UD (model.py): **ours** |
| **Total** | **100.651 bits** (100.530 with the univariate OOD bound) | sum ledger: **ours** |

Published sources (versions in LIST_DECODING.md §2):
- [Z] = Zook, ePrint 2026/391, revision of 2026-11-16 (`~/Desktop/2026-391.pdf`);
- [BCHKS] = ECCC TR25-169;
- [Jo26] = ePrint 2026/891;
- the Johnson list bound.

## 3. Code changes (`~/zx6-ld`, copied to `src/zx6-ld/`, diff `src/zx6-ld/zx6-ag_to_zx6-ld.patch`)

- **Parameters.**
  - `qopen_params.rs` / `qverify_params.rs` add `design_q_ld()` and the fields `ood: Vec<usize>` and
    `fold_pow_bits: Vec<u32>`. Empty means the UD behaviour, so every old constructor is unchanged.
  - Accessors `ood_at` and `fold_bits`; `ood_vars` = ceil(log2 K) row bits plus mu column bits.
  - Validation covers the new C_s rule and the slack.
  - `Ctx::new` uses `design_q_ld` on both sides and asserts the two match.
- **Prover (`qopen_prover.rs`, helpers in `qopen_fold.rs`).** At switch s:
  1. LAY-DP with pads; fill the slack cells with fresh randomness.
  2. Encode, commit, observe the root of O_{s+1}.
  3. Sample z ∈ F^{nr+mu}. Send y = Σ_{r,c} msg_{s+1}[r][c] · eq(z_row, r) · eq(z_col, c), eq low bit first,
     computed by a parallel row fold. Observe y.
  4. Grind 19 bits, draw the queries on O_s, then zeta, then xi.
  5. Claim += xi·y; the next kernel `kcols` += xi·eq ⊗ eq (parallel). The OOD constraint thus enters the claim and
     kernel exactly as the query rows do: as one more linear functional with its own batching coefficient.

  Fold rounds of levels with `fold_bits > 0` call `grind_pow` between observing (c0, c2) and sampling theta. The
  terminal grinds `fold_bits(S−1)` between observing mu′ and sampling gamma. The self-check mode replays the claim
  chain, including the OOD terms, and runs `ood_onto_selfcheck` (§4). A `BAD_OOD` test hook makes a cheating prover.
- **Verifier (`qverify_fold.rs`).**
  - The same transcript order, with the errors `FoldPow` and `GammaPow`.
  - New `ProofSource` methods: `fold_nonce`, `ood`, `gamma_nonce`.
  - New `KernelEngine::add_ood`:
    - Dense engine: adds the OOD term to the level-(s+1) columns.
    - Factored engine (`qverify_factored.rs`): the body part of eq(z_row, r)·eq(z_col, c) is exactly one factored term
      on level s's index i = top·2^x + col·2^sh + low. It has bits (1+z_t, z_t) for the sh low row bits and the mu
      column bits, and tau[top] = eq(z_row[sh..], top). It folds like any other term. The non-body rows (carried, pads,
      slack, rule-2 gap) are added to the dense tail after the level's column fold, with the factor
      Π_t((1+θ)(1+z_col,t) + θ z_col,t).
- **Wire format (`qverify_proof.rs`, `qe2e_x86.rs::parse_rest`).**
  - A fold nonce follows each ground fold message.
  - The OOD answers follow the next roots, before the query nonce.
  - The gamma nonce follows mu′.
  - Breakdown rows "LD: OOD answers" (48 B) and "LD: fold + gamma grinding nonces" (104 B).
- **Binding.** `profile_digest` hashes `ood`, `fold_pow_bits` and the OOD/xi ordering rule.
  New `profile_id` 89480ba7…6c8e17.

## 4. Tests (logs in `logs/ld/`)

- **`run.sh test`: PASS** (`ld-test.log`).
  - Honest proof 476,600 B: factored verifier Ok (opening 2.8 ms), dense engine Ok, parse and re-serialise give
    identical bytes. A second proof (477,576 B) verifies.
  - 45 item tampers, the 3 cheating-prover runs, 4 byte-level cases and 40 bit flips are all rejected. New tampers:
    - OOD answer at each switch: Pow, because the answer is absorbed before the query PoW;
    - OOD top bit: rejected;
    - fold nonces at L1/L2/L3: `FoldPow`;
    - gamma nonce: `GammaPow`;
    - a cheating OOD prover that re-grinds at each switch: `TerminalKernel` on both engines.
  - All 9 other-statement cases are rejected.
  - Simulability check on every self-checked proof, for example:
    - `level 1: 135 distinct queries, kappa 135, 7 slack cells: rank 135 = d; pads alone are not enough (d = kappa); slack cell (49301, 15) makes the map onto`
    - `level 2: 140 distinct ... the OOD functional is independent of the query functionals on the pad rows alone`
    - level 3: the same as level 2.

    This shows the slack pads are needed: at level 1 all 135 draws were distinct in both test proofs.
- **`run.sh false`: PASS.** Honest control Ok; the four false witnesses are rejected (`TerminalKernel`).
- **`run.sh sparse-test`: PASS.**
- **Every timed proof** (168 zx6-ld proofs in s0-s3) verified, with all self-checks true and 0 disturbed runs.

## 5. Timings (`logs/ld/abba-s*/`, summary `logs/ld/abba_summary.txt`)

Method: `Q_WARM=5 run.sh time 21`, order A, B, B, A, in one `bench-run` lock. Session s0 used the first build. A
verifier-only change (eq rows of the OOD tail computed directly) was then made, and the prover did not change.
Sessions s1-s3 use the final build.

| Session | A total | B total | B total | A total | A opening | B opening | B opening | A opening |
|---|---|---|---|---|---|---|---|---|
| s0 | 170.3 | 168.6 | 170.0 | 171.6 | 27.1 | 26.1 | 26.9 | 27.9 |
| s1 | 169.8 | 170.3 | 170.1 | 169.8 | 27.2 | 27.2 | 26.9 | 27.1 |
| s2 | 170.1 | 169.6 | 169.4 | 170.4 | 27.3 | 26.6 | 26.2 | 27.3 |
| s3 | 170.4 | 169.7 | 169.6 | 169.9 | 26.7 | 26.4 | 26.4 | 27.3 |

All values are ms.

Opening detail, mean of the six per-log medians in s1-s3, B − A in ms:

| Item | Change |
|---|---|
| L1 encode | 5.63 → 2.95 (**−2.68**) |
| L1 tree | 0.68 → 0.42 (−0.26) |
| L2 encode, salts, tree | 1.05 → 0.50 (−0.55) |
| L2 kernel update | 1.00 → 0.80 (−0.20) |
| L3 kernel update | 0.30 → 0.20 (−0.10) |
| L1 fold stage | 1.83 → 3.33 (+1.50), of which **fold grinding 1.6** |
| L2 fold stage | 0.50 → 1.07, of which fold grinding 0.53 |
| L3 fold grinding | 0.1 |
| OOD answers | L1 0.43, L2 0.12 |
| OOD kernel terms | L1 0.20, L2 0.10 |

The level-0 items are unchanged (L0 fold 7.0, L1 kernel update 3.2). Verifier 4.40 → 4.53 ms. Proof bytes: B
473,080-480,760, against A 472,320-479,728.

## 6. Verdict and what would change it

The halved domains deliver the predicted encode/hash savings, about −3.8 ms. Most of it is paid back:
- fold grinding: +2.2 ms, forced by the [BCHKS] Thm 4.6 constant at |F| = 2^128 (fold1 is 2^−85.4 before grinding);
- the OOD work: +0.85 ms.

Net: −0.5 ms in the opening and −0.3 ms end to end, which is not a measurable gain. Possible changes, none measured:
1. Fuse the OOD answer into the L1 encode/LAY-DP pass, and the OOD kernel term into the first L1 fold round: about
   −0.6 ms at most.
2. Fold-grinding relief needs a better MCA bound, which would be a theorem question, or a larger field. Lowering
   L1's 19 bits breaks the 2^−100.5 margin of the sum ledger. With L1 at 17 bits, the same ledger gives 100.36 bits:
   still above 100, but outside the model's margin. **That was not done.**
3. The bigger lever remains level 0, which list decoding does not help at rate 2/3 (LIST_DECODING §1).

## 7. Open proof obligations (unchanged from LIST_DECODING.md §6, plus the implementation's own)

1. **Zero-evader.** We use the multilinear eq evaluation of the whole LAY-DP message (z = ceil log2 K row coordinates
   plus mu column coordinates; Schwartz-Zippel error nvars/|F|). [Z] Sec. 11 instantiates a univariate RS generator.
   Lemma 9.1 is stated for any zero-evader. The substitution, and the bound for the interleaved (m-lane) message, are
   **ours**.
2. **OOD privacy.** The r_ood coordinates are slack cells of the carried block (fresh randomness, zero kernel weight)
   and pad rows with eq weight. This is the PAD lemma extended by one functional ([A]). The runtime rank check covers
   the realised transcript of each self-checked proof, not all transcripts. Slack and pads carried into later levels
   are treated as in the existing (unproved) PROTOCOL_Q §6 argument.
3. **Fold grinding** before every list-decoded fold challenge and gamma, credited per round in a sum ledger: **ours**,
   and not in [Z] or today's UD build.
4. Packed front end (FRONT·L_0), W2 kept UD, sum ledger with a 2^−100.5 target, Fiat-Shamir/Merkle compilation:
   **ours**, unchanged.
5. [BCHKS] Thm 4.6 has a sketch proof (separable case); the printed m is used. The "half m" reading is not used.
6. The Rust code is tested, not verified. The Lean capstone is a UD instantiation and covers none of this.

## 8. Files

- **Server:** `~/zx6-ld` (copy of `~/zx6-ag`; only this directory was edited). `abba.sh` is the timing script.
- **Local:**
  - `src/zx6-ld/` (changed sources, patch, profile script and output);
  - `logs/ld/` (`ld-test.log`, `ld-false.log`, `ld-sparse.log`, `ld-build.log`, `abba-s0-preopt/`, `abba-s1..s3/`,
    `abba_summary.txt`, `abba_stats.py`).
