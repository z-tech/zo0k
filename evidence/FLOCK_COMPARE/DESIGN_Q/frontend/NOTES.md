# Design Q front-end prover at full size (2026-11-23)

**Status: unproved prototype.** Packed Bizook and Design Q have no proof. What follows is a program that
computes the messages of `PROTOCOL_Q.md` steps 2 to 9 (INTERFACES rows 2 to 14) for 2^18 tight BLAKE3
compressions, checks of that program, and measured times on a shared machine (M1 Pro, one thread, load
average 4.6 to 7.4 during the runs).

Files:

- `qfe_front.rs`: the program. It is an example of `flock-prover` in the scratch tree
  (`$SC/fa/crates/flock-prover/examples/qfe_front.rs`) and includes `q4_triple.rs` from the same directory
  as a module (`#[path]`), so the copy here builds only next to `q4_triple.rs`.
- `export_ref_vectors.py`: writes test vectors from `../protocol/ref_q.py` (imported, not changed).
- `raw/`: outputs quoted below.

**No Flock source was changed.** There is no patch.

## 1. What is built

One generic core, used at toy sizes and at full size:

- `Zc` (steps 2 to 4): takes, per round, the three sub-instances' Flock-format messages (`P^AB`, `P^C` on
  Lambda; `(G(1), G(inf))`; the final `a, b`), combines them with `eq(tau_hi, k')`, adds the skip mask
  `V_S g` and the sum-zero cubic masks, runs the two rounds over the sub-instance index, absorbs only the
  protocol's messages and draws each challenge once.
- `tail` (steps 5 to 9): `T, U`; `comb = (alpha A_T + B_T)^T eqq + beta [pin]`; the 9 masked quadratic
  rounds on `512 x 128` values; the link (`D_k`, the Horner chain `q_127 .. q_1`, `z_sq`); the claim data;
  the statistics.
- `verify_front`: what the verifier recomputes from the transcript (`run_zc`, `run_lc`, `comb` by
  `transpose_triple`, `w^AB`, `w^C`, both points, both `lam` vectors, `sigma1` on the coins, `sigma2` on
  the aux cells, `mu`). `dense_hlc` evaluates the hidden linear claim on the committed cells.

Full size (`front_real`): three sub-instances of 2^16 blocks, witness from `q4::generate_fast_into`.

- **Zero-check only, called directly.** Per sub-instance:
  `precompute_round1_ab_inner_packed_padded_with_tail` (Flock's round-1 projection) and then
  `zerocheck::prove_packed_padded_capture_s_hat_v_c_with_precomputed_ab_and_lincheck_c`, both public in
  `flock-core`. `prove_fast_core` is not used, so Flock's lincheck does not run. The three run in lockstep
  as in `q_lock.rs` (one-thread pool and scratch arena per sub-instance, a baton, a `Challenger` adapter).
- **z-folds**: `lincheck::partial_fold_packed_z_neon_oblock_padded` (the kernel Flock's lincheck selects at
  this shape; public) on each stripe, at `rho[8..24)`.
- **Circuit side**: `q4::transpose_triple`, pin = slot 512 of sub-instance 0.

Outputs (`FrontOut`): the messages (`Msgs`); `Hlc` = `x^C`, `x^AB`, `lam^C`, `lam^AB` (128 each),
`sigma1` on the 163 coins in coin order, `sigma2` on the 129 aux cells, `mu`; `aux` = `rho_sq, s_sq,
q_1..q_127`; `Stats` (section 3).

Inputs: the carried rows of `O_0` (`6 x 32` cells, coin `t` at lane `t div 6`, row `t mod 6`; read by
`Coins::from_carried`), `rho_sq`, a transcript positioned after the `O_0` roots, and a callback that
turns the 129 aux cells into the `W2` root.

## 2. Verified, and how

Toy sizes (`raw/toy.txt`, vectors `raw/ref_vectors.txt`): three shapes (`KS, CB, NB, LB` = 2,2,2,1;
3,3,1,2; 2,3,2,2), same witness, coins and challenges as the Python reference. Flock's kernels cannot run
these shapes, so the sub-instance messages come from a dense kernel written in Flock's message format;
everything after it is the code that runs at full size. Equal to the reference in all three cases: skip
message, all cubic rounds, `T, U`, all lincheck rounds, `z_sq`, the 129 aux cells, `sigma1` on the coins,
`sigma2`, `mu`, `x^C`, `x^AB`, `lam^C`, `lam^AB`, `w^C`, `w^AB`, the 128 images of each link map, and
`S^AB`, `S^C` against their definition on the reference's `M0`. Field arithmetic agrees with the
reference's (one product and one inverse per case).

Full size, honest witness (`raw/check_none.txt`, `check none`): all PASS.

| check | result |
|---|---|
| verifier recomputation equals the prover's claim data; transcripts in step afterwards | equal |
| hidden linear claim evaluated on all `3 * 2^23` body cells, 163 coins, 129 aux cells with the verifier's data | holds |
| relations (*), R1, R2, chain identity `q_1 + D_0 = c_C V^C + c_AB V^AB` | hold |
| slow path: a dense zero-check of the padded instance from the packed `a, b, z`, independent of Flock's kernels, with the recorded challenges | all 26 round messages minus masks equal the recomputed `(p0, p2, p3)`; skip message minus `V_S g` equal at Lambda indices 0, 17, 63; final `a, b`, `V^C` equal |
| z-folds against the definition | 759 sampled slots, 0 differ |
| `prove_fast_core` replayed with the recorded challenges | zero-check proof objects and `s_hat_v_c` identical for 3 of 3 sub-instances |
| lockstep request mismatches | 0 |

Corrupted witnesses (`raw/check_bad_*.txt`): the dense claim **fails** in all three.

| corruption | (*) | R1 | R2 | claim |
|---|---|---|---|---|
| one bit of `z` flipped (packed witness and stripe) | fails | fails | fails | fails |
| one bit of `a` flipped where `b = 1` | fails | fails | fails | fails |
| one triple set to zero in `z, a, b` (only the pin is violated) | holds | holds | fails | fails |

Not verified: the skip message at the other 61 points of Lambda by the slow path (they are covered only
through the dense claim); statistics on lanes other than the four sampled (same); anything about
soundness or zero knowledge.

## 3. Statistics for the opening (lane-bank form)

Both are captured inside passes the front end already makes; no extra pass over the witness.

- **`S^C`**: Flock's round-1 C fold returns `CapturedSHatVC.fold8`, 64 banks of 128:
  `fold8[e * 128 + v]`, `e = c mod 64`, with cell bit 6 and the block index already folded at the
  zero-check point. It is present at `m = 30` when the zero-check is called directly (`prove_fast_core`
  drops it). The 32-lane form is a linear regrouping:
  `S^C,(k')[lane][v] = sum_(h<2) eq(r[6], h) * fold8^(k')[(lane + 32 h) * 128 + v]`
  (`r[6]` = coordinate `y'_6` = cell bit 5, a protocol constant).
- **`S^AB`**: from the z-fold of each stripe (`zvec^(k')`, 2^14 values):
  `S^AB,(k')[lane][v] = sum_(h<4) eq(rL[5..7), h) * zvec^(k')[v + 128 (lane + 32 h)]`.
- Combined over sub-instances (the `S^iota` of INTERFACES 3.2): weights `eq(r[24..26), k')` for C,
  `eq(rL[7..9), k')` for AB. `Stats` holds both forms (`s_c_sub`, `s_ab_sub`: 3 x 32 x 128;
  `s_c`, `s_ab`: 32 x 128, index `lane * 128 + v`) and the 128 images `Lambda_iota(beta_b)` of each map
  (`img_c`, `img_ab`).
- Checked at full size against the definition on the packed witness: lanes 0, 7, 16, 31, all 128 bit
  positions, each sub-instance and combined, both claims: 0 of 32 rows differ. `V^iota = sum eq(x_lane)
  w S` holds for both. Folded over the lanes, `S^C,(k')` equals Flock's `s_hat_v_c`.
- Measured cost (median, section 4): both lane-bank statistics together 0.0003 s; the images are inside
  "link + claim data + images", 0.0009 s.

## 4. Time

`time <runs>`: after 2 warm-up runs, each timed run does the front end and then three plain
`prove_fast_core` calls on the same witness, on the same pools and arenas. Witness generation and
commitments are outside both. Three series (`raw/time_1.txt`, `time_2.txt`, `time_3.txt`).

| series | runs | front end median / min | 3 x `prove_fast_core` median / min | disturbed runs |
|---|---:|---:|---:|---|
| 1 | 7 | 0.942 / 0.940 s | 0.978 / 0.975 s | run 2 (13,371 faults, 1.073 s) |
| 2 | 9 | 0.953 / 0.940 s | 1.001 / 0.975 s | front end: run 1 (62,974 faults, 1.251 s); baseline: runs 1, 3, 4, 9 (1,562 to 35,231 faults, up to 1.815 s) |
| 3 | 9 | 0.958 / 0.947 s | 0.988 / 0.981 s | front end: run 1 (1,454 faults, 1.048 s); runs 4, 5 slow (1.013, 1.000 s) at 7 and 30 faults |

Undisturbed runs take 6 to 18 minor faults (front end) and 0 to 15 (baseline). Peak resident 3.3 to 3.4 GiB.

Parts, series 1 medians: projection x3 0.415 s; zero-check lockstep with the adapter 0.444 s; z-fold x3
0.081 s; tail 0.0031 s (comb 0.0006, lincheck 0.0012, statistics 0.0003, link, claim data and images
0.0009).

So the masked front end costs 0.03 to 0.05 s **less** (difference of medians: 0.036, 0.048, 0.030 s) than three plain `prove_fast_core` runs: it
replaces Flock's three linchecks by three stripe folds and 3 ms. The W2 commitment is not in this number
(a hash stands in for it).

## 5. Spec issues

1. **Granularity of absorption is not specified.** Choice: one `observe_f128_slice` per message (skip: 64
   cells; each cubic round: 3; `T, U`: 2; each lincheck round: 2), `observe_bytes` for the `W2` root,
   `observe_f128` for `z_sq`; `r_rand` is one `sample_f128_vec(19)`, every other challenge one
   `sample_f128`. The verifier crate has no front-end absorption to match yet.
2. **Who commits `W2` is not stated in INTERFACES.** The root sits between `eta` and `mu`, inside the
   front end's transcript range, and needs coins of the opening (pads, fold masks). Choice: the front end
   takes a callback `aux cells -> root`. The header of `qopen_prover.rs` still describes the older order
   (root before `lambda`, aux = the gadget cells); with PROTOCOL_Q 0.2 the root must be absorbed after
   `eta`, and the aux cells are `rho_sq, s_sq, q_1..q_127`.
3. **`rho_sq` is an input of the front end** but is a `W2` coin, not a carried cell. INTERFACES section 2
   lists only the 163 carried coins. Choice: a separate input.
4. **Flock's `r_skip`.** INTERFACES 9.1 says the adapter hands it to each sub-instance "unused". Choice:
   six zeros, not drawn from the transcript. That the kernels ignore the value was not tested with other
   values; with zeros the messages equal the slow path's.
5. **INTERFACES 3.2 defines `S^iota` summed over all body rows**, while the opening asks for it per
   sub-instance. Both are produced; they differ by the weights `eq(x_k, k')`.
6. **Messages on a false witness differ from the reference's.** INTERFACES 7.1 reconstructs `G(0)` from the
   running value, the reference sends the true coefficients. For a satisfying witness the two agree (and
   are compared); for a false one both are rejected but the messages are not equal.
7. `pi = rho1 * rho2` is read from the carried rows and not checked by the front end.

No formula of PROTOCOL_Q or INTERFACES was found wrong.

## 6. Not done

- Not integrated with the level-0 commitment or the opening; the Fiat-Shamir domain label and the
  statement binding are placeholders; test coins come from a seeded stream.
- The verifier here is the recomputation only; PROTOCOL_Q has no check of its own in steps 2 to 9.
- Timings on a quiet machine.
