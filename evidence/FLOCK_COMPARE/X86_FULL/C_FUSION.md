# T3 C-statistics deferral and fusion (Round 5, worker B)

Status: **original-layout fusion implemented, proof byte-identical, tests pass; REJECTED by measurement (no end-to-end gain).**
Carry-save variant: derivation and count only (worker A's design has not passed its Gate C).

Labels: [M] measured on the benchmark host (logs below), [C] counted or checked by execution, [E] estimate.
Copy: `~/zx7-cf` (from `/work/zx6-comb`), binary sha256 `3d982579…` (incumbent `44a55778…`).
Sources: [src/c_fusion/zx7-cf-vs-zx6-comb.patch](src/c_fusion/zx7-cf-vs-zx6-comb.patch) (complete diff against the incumbent),
[src/c_fusion/zfront.rs](src/c_fusion/zfront.rs), timing scripts `src/c_fusion/{scr,q2,abba}.sh`. Logs: [logs/c_fusion/](logs/c_fusion/).

## 1. Result

| | zx6-comb (A) | zx7-cf, `ZC_CFUSE=1` (B) |
|---|---|---|
| prover, A/B/B/A, `Q_WARM=5`, 21 proofs per arm [M] | 0.1609 / 0.1606 s | 0.1609 / 0.1623 s |
| zero-check stage [M] | 58.8 / 58.6 ms | 54.1 / 54.1 ms |
| z-fold stage [M] | 8.0 / 7.9 ms | 13.3 / 13.3 ms |
| largest proof [M] | 471,832 / 472,868 B | 473,192 / 473,700 B |
| verifier [M] | 4.5 / 4.5 ms | 4.6 / 4.6 ms |
| security | unchanged (verifier and transcript unchanged) | same |

Every timed proof verified with all self-checks true; 0 disturbed runs. The B arm 3's 162.3 ms comes from its witness stage
(34.7 ms vs 33.0-33.3 ms in the other arms; the change does not touch witness generation). Front end: -4.6 ms in the
zero-check, +5.4 ms in the z-fold, **net about +0.8 ms**. Proof sizes vary with random salts only.

Fixed-input proof `run.sh vector` with `ZC_CFUSE=1`: **byte-identical** to `/work/zx6-comb/vec.proof` [C]
(also with fusion off, and with fusion on plus `FLOCK_NO_ZC_R2_CANON_ELIDE=1`). `test`, `false`, `sparse-test` with
`ZC_CFUSE=1`: PASS [C] (`logs/c_fusion/cf-*.log`). Check mode `ZC_CFUSE=2` (fusion computed beside the incumbent path,
fixed input): canonical rows equal, inferred AB claim `cc` equal, inferred `vc` equal, z-fold C banks equal the
identity-C capture [C].

Decision: not adopted. The removed round-one fold is replaced by an almost equally expensive accumulation in the
z-fold; see the decomposition in section 4. zx6-comb stays the incumbent.

## 2. Design (prover only; transcript and verifier unchanged)

Notation (Zook indexing): zero-check point `r` (`r[0..7)` AG pins, `r[7]` cell bit 6, `r[8..24)` block, `r[24..26)`
sub-instance), AG curve point `P`, unmasked suffix message `S` (158 cells), `w_msg = psi_64..221(P)`.

Incumbent (zfront.rs `skip_ag`): round one runs the AG arm beside the identity-C fold of the whole witness
(`fold8`, 64 banks x 128); `vc = <w_c, shat(fold8)>` and the unmasked AB claim `cc = <S, w_msg> + vc` are formed
before round two, because round two's message cell `p0` is computed from `cc` (`g0 = (cc + r0 s1) / (1 + r0)`).

Fusion:
1. Round one: no identity-C fold. Beside the AG arm only the canonical rows that round two's elision consumes are captured
   (`lincheck::zook_canon_rows`: rows 0..16 by the GFNI fold restricted to the first 1,024 columns with a 9+9
   factorized eq, row 240 by a direct pass).
2. Round two (Flock's fast r2-vec route): one more product per four rows, the even pair's `a0w * b0`
   (`acc8` in `round2_lookahead_chunk_baked_elide_r4_impl`, const-generic `G0`, compiled out when off). With the
   kernel's odd-lane weighting, `G(0) = kappa * S00 + agg[2] + Delta_canon`, where `agg[2]` is the odd pair's
   existing `a2w * b2` sum and `Delta_canon = v0 * sum_{u<8} eq7(u) F(2u) + v1 * eq7(120) F(240)` restores the
   canonical windows' even rows (same notation as `round2_canonical_window_deltas`). Published in `ZOOK_R2_G0`.
3. Zook's first round-two call: `cc = (1 + r0) G(0) + r0 G(1)`, then `vc = cc + <S, w_msg>` (characteristic 2).
   From here every value equals the incumbent's, so the transcript is unchanged.
4. z-fold: each sub-instance is folded at the lincheck point (`rho`) and at `r` in one sweep
   (`lincheck::partial_fold_packed_z_block_major_padded_two`: one gather/transpose, two GFNI accumulations into two
   plane sets). The r-folds give the banks: `bank[b*128+v] = sum_k ek[k] sum_c6 eq(r[7], c6) zr_k[(b + 64 c6)*128 + v]`.
   The tail's statistics then use these banks exactly as before.
5. Fallback: on round-two routes without the G(0) moment (the false-witness generator takes one), the front end computes
   the banks by a direct fold of z at `r` during the first round-two call. Same values; only used outside the timed path.

### Correctness and binding

- Honest witness: `cc = sum_x eq(r', x) a'(x) b'(x) = sum_t psi_t(P) [sum_x eq(x, r) (a x b)_t(x)]` (product code,
  [AG_DESIGN.md](AG_DESIGN.md) 2.2). The prefix (t < 64) of `a x b` is `a o b`, equal to `c` on every row of a
  satisfying witness (dummy quarter: A = z = 0), so `cc + <S, w_msg> = sum_{t<64} psi_t(P) sum_x eq(x, r) c_t(x) = vc`.
  Field arithmetic is exact; the inferred and folded values are equal, not approximately equal [C: check mode].
- Final binding: the verifier never receives `vc`. It enters only the prover-side running claim and is discharged by
  the statistics (`s_c`, computed from the z-fold banks of the committed witness), the link chain and the hidden
  linear claim, all unchanged. If the inferred `vc` differs from the committed witness's C statistic (non-satisfying
  witness or a bug), `stat_ok`, the chain and the verifier's hidden-linear-claim check fail; the `false` mode confirms
  rejection [C]. Soundness and zero knowledge are untouched because the verifier and the transcript are untouched; no new
  security claim is made (the open AG masking / C-embedding obligations of T4/T5 are unchanged).
- Fiat-Shamir order: unchanged. `G(0)` is computed inside the round-two sweep, before Flock observes `(G(1), G(inf))`;
  Zook forms `p0` from it in the same adapter call as before.

## 3. Counts

- Round two: products per four rows 8 -> 9 (+12.5%); one more `WideGhashX4` accumulator (3 zmm). The leaf already holds
  18 accumulators (54 zmm) and spills; the added one does not change the spill structure [C, source].
  Measured: +0.5 ms (16.1 -> 16.6 ms) [M].
- Round one: the identity-C fold read 384 MiB; its standalone time is 7.8 ms and the AG arm alone is 19.6 ms (sequential
  probe `FLOCK_V1_R1_SEQ=1`: 19.6 + 7.8 = 27.4 ms vs 27.1 ms concurrent, i.e. the two arms barely overlap) [M,
  `logs/c_fusion/probe-*.log`]. The canonical-row capture costs 2.2 ms on top of the AG arm (21.9-22.1 ms) [M].
- z-fold: the second accumulation doubles the GFNI table applications per witness byte; only the gather/transpose and the
  memory stream are shared. Screen (second accumulation into discarded planes, valid proofs): 8.0 -> 12.85 ms [M,
  `scr-2-*.log`]; implementation: 13.3 ms [M]. So the fused C fold costs 5.3 ms of the standalone 7.8 ms: the fold is
  compute-bound and the removed reread is worth only about 2.5 ms.
- Removed 384 MiB reread at 96 GB/s is about 4.2 ms of bandwidth [E]; realised saving about 2.5 ms [M, difference].

## 4. Why it does not pay [M]

| item | ms |
|---|---|
| round one without the identity-C fold (27.1 -> 19.6) | -7.5 |
| canonical-row capture beside AG | +2.2 to +2.4 |
| round-two G(0) product | +0.5 |
| second accumulation in the z-fold (8.0 -> 13.3) | +5.3 to +5.4 |
| **net, stage sum** | **about +0.5 to +0.8** |

Variants tried: canonical elision off (`FLOCK_NO_ZC_R2_CANON_ELIDE=1`, no capture needed): round one 19.8 ms, round two
15.0 ms, but rounds 3+ 33.0 ms instead of 15.4 ms (the rounds-3+4+5 pass loses its canonical-B route and the front end's
fallback fold runs) - total 173.7-174.4 ms [M, `q2-2-*.log`]; rejected. Factorized eq for the capture: no change [M].
Remaining idea not pursued: capturing the canonical rows inside the AG kernel (it reads A = z on those rows); ceiling
2.2 ms, which would make the net about -1.5 to -1.7 ms [E] at the cost of a custom AG-kernel change.

## 5. Carry-save variant (worker A's C-map contract; derivation only, NOT implemented)

Applies only if worker A's design passes Gate C. Do not transplant the identity-C code: in the carry-save circuit
`C = I + D` with `D` on 3,472 of 7,841 rows per compression, and the C claim needs per-slot block folds of BOTH z and the
virtual `W'` at `r_blk` ([CARRY_SAVE.md](CARRY_SAVE.md), "C-map contract").

- Inferred claim: unchanged algebra. Round two's `G(0)` gives the unmasked AB claim; for a satisfying witness the AG
  prefix of `sum eq (a x b)` equals `sum eq iota(c)`, so `vc = cc + <S, w_msg>` still holds, whatever `C` is. The
  canonical-window correction must be re-derived for the new layout (the incumbent's rows 0..16/240 brand does not exist
  in the carry-save slot map unless A keeps it).
- Statistics: `vc = <C_z^T e_c, z_r> + <C_W'^T e_c, W'_r>` with `z_r`, `W'_r` the per-slot folds at `r_blk`.
  Fusion candidates: `z_r` with the z-fold at `rho_blk` (and `rho2_blk` for the W' layer), `W'_r` with the W' pass at
  `rho_blk`. Binding: the HLC must now bind both `z_r` (opening of z) and `W'_r` (W' is not committed: its claim must be
  reduced by the W' layer's sumcheck to a z claim, i.e. the C statistic on W' becomes an additional claim the W' layer
  sumcheck has to absorb at `r_blk`). That is a protocol obligation of T1/T5, not a prover-only change.
- Count from this measurement: a fused second accumulation costs about 0.68x of a standalone fold (5.3 / 7.8 ms) on
  this host. With z at 2/3 of today's bits and W' at 1/3, the round-one C work is about 7.8 ms [E, scaled], and fusion
  would leave about 5.3 ms of it plus the G(0) product: **about -2 ms at best [E]**, before any canonical capture. This
  does not change the carry-save decision; it is a small follow-on if T1 integrates.

## 6. Reproduction

On the host: `~/bench-run docker exec bench bash -lc "cd /work/zx7-cf && src/run.sh build"`; identity:
`ZC_CFUSE=1 src/run.sh vector out.proof; cmp out.proof /work/zx6-comb/vec.proof`; check mode `ZC_CFUSE=2 src/run.sh vector`;
timing `bash /work/zx7-cf/abba.sh`. `ZC_CFUSE` unset or 0 runs the incumbent path in the same binary.
