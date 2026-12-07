# Independent adversarial review of SEC_AG_MASK.md (T4), SEC_C_EMBED.md (T5), SEC_MERKLE28.md (T6) (2026-11-30)

Reviewer: independent of the three notes (did not write them). Read-only: no code, note, parameter or server was touched;
nothing was benchmarked. Sources read: the three notes; ROUND5_TASKS.txt T4-T6 and the completion rule;
`src/zx6-comb/{zfront.rs, qe2e_fe_x86.rs, qe2e_x86.rs, ag_code.rs, zc.rs}`, `pk/{qopen_prover.rs, qopen_code.rs,
qopen_merkle.rs, qopen_leaf.rs, qopen_fold.rs, qverify_merkle.rs, qverify_factored.rs, qverify_params.rs}`;
`rust/zook/vendor/flock-core/src/challenger.rs`; DESIGN_Q/protocol/PROTOCOL_Q.md N3-N7 and section 7; AG_VALIDATION.md;
the AG certificate (`agrepo/repo/F2_human_audit/certify.py`, `check_F2_product_properties.sage`) and the AG paper text
(section 3.3, Lemma around eq. (3.4), App. B eq. (B.4)). `src/zx6-comb/zc.rs` and `src/hash_geom/zx6-hg/zc.rs` are
byte-identical. The server copy `~/zx6-comb` was not compared (no server use, as instructed).

Scripts re-run with `python3 -I -B`: `front_mask_rank.py` and `sec_ledger.py`. Both outputs are byte-identical to the
committed `*_output.txt` (rank 257/257, negative control 256; ledger sum 2^-100.789; `sec_ledger.py`'s internal assert
against `model.py`'s `ledger_bits` passes).

Classification: **CONFIRMED** (proof checks), **GAP** (step missing or unjustified), **WRONG** (counterexample or
incorrect claim), **SCOPE** (statement narrower than presented, or a label overstates its source).

## 0. Verdict first

- No counterexample to any security claim was found. No lemma is WRONG as a stated bound. One piece of reasoning is wrong
  (H3's multi-target factor `N`; the bound it gives is still a valid, loose upper bound).
- New findings the notes miss:
  1. **`time` mode seeds the instance from the prover's secret key** (qe2e_x86.rs:878-893):
     `in_seed = u64(seed[0..8]) ^ 0x5EED.. ^ run`, and `seed` is the same 32-byte key that feeds `QRand::from_seed` for
     coins, pads, salts and `seed_open`. The input compressions, and so the witness, are a function of 64 key bits. This
     breaks M5's premise ("the 32-byte OS seed is the only secret", independent of the witness) in the measured timing
     mode. A-PRF with a uniform secret key no longer applies. 192 key bits remain, so a practical attack is not
     indicated, but the stated reduction fails. Repair: draw `in_seed` from a separate `os_seed()` call.
  2. **The M6 coin order is not the transcript order.** M1 requires each challenge to depend only on blocks earlier in
     *coin* order. M6 orders `p_0, M_0, p_1, M_1, ...`, but `Q_0` (the challenge of the `p_0` block) is drawn after the
     `M_0`-masked fold messages (qopen_prover.rs:178-259). Repair: use the transcript order `M_0, p_0, M_1, p_1, ...`.
     This works because the level-s kernel is zero on the fresh pads (qopen_fold.rs:159, 472; `lay_dp(.., None)`), so
     the `M_s` block's shift does not depend on `p_s`.
  3. **The terminal step of `S_AG` holds only for an honest public-coin verifier, not for "arbitrary adaptive
     challenges".** `mu'` is sent before `gamma`, and S_AG step 3 computes `mu'` from `gamma`. With
     `gamma = f(view incl. mu')` this is circular. The real law (mu' uniform when `(k', sigma2) != 0`, `gamma` by rule,
     `(u_a, u2)` uniform on the hyperplane `<u_a,k'> + <u2,sigma2> = mu' + gamma run`) needs a different simulator
     order. Easy repair. The T4 §0/§6 adaptivity claim overstates as written.
  4. **The relation has no instance-specific public input.** `Stmt` (qe2e_x86.rs:100-124) binds only the circuit digest,
     sizes, pin and profile. For a satisfiable fixed circuit there are no "false statements". T5 Theorem E and T6 H4
     ("rejects every false statement") are therefore vacuous as stated. The meaningful target is (RBR) knowledge
     soundness. H2's online extractor is the right ingredient, but no note states knowledge soundness. This matches the
     known boundary in CURRENT_STATE.md ("does not bind public compression inputs/digests"). The notes should say so.
  5. Aside, outside the measured x86 binary: on Apple aarch64, `qopen_leaf::hash_salted_rows` takes the NEON kernel
     `zook_blake3_hash8_neon_leafn` and does not call `trunc()`. Leaves would keep 32 bytes, but the verifier truncates.
     This is a completeness or consistency bug there, not a soundness hole.
- Overclaim check: all three notes keep the requirements labelled UNRESOLVED, and none calls the system HVZK or sound
  unconditionally. Minor label overstatements are listed in §4.

## 1. T4: SEC_AG_MASK.md

| item | claim | class | notes |
|---|---|---|---|
| M1 | adaptive one-time pad | CONFIRMED | Induction is correct. Remark (a) (an invertible `A` with transcript-ordered sub-blocks) is correct. |
| M2 | 257x257 0/1 mask matrix, invertible, challenge-free | CONFIRMED | See §1.1. |
| M3 | honest HLC identity at every `P in Y` | CONFIRMED (AG part) | E2 is a function-field identity (§2). I re-derived `r1_ok` (fe:520) by hand: it reduces exactly to (*) (fe:463) after substituting `T, U, pi`. The rest relies on PQ completeness algebra; self-checks are evidence only. |
| M4 | exposure inventory of `g` | CONFIRMED (local copy) | grep over `src/zx6-comb`: `vsg`, `vc`, `co.g(`, `AG_S`, `unm`, `s_c`, `s_ab`, `img_*` reach no serializer or verifier path. The diagnostics at fe:852-857 and 1212-1240 are prover check mode only and print mismatch counts. Not checked on the server copy. |
| M5 | coin families independent; PRF term | **GAP** | (a) `time` mode seed reuse (finding 1). (b) Two keyed streams (`seed`, then `seed_open`), so the hybrid costs 2 x Adv_PRF, not one (minor). Confirmed: the parallel `fill` (qopen_code.rs:74-83) reproduces the sequential stream; `seed_open` is used once (e2e:461); the pads follow `seed_open` (e2e:380, 388). |
| M6 | Design-Q back-end core lemma | Inh (open) + **GAP** in its statement | Coin order (finding 2). The other hypotheses check out: `validate` indeed lacks `kappa_s >= t_s` (qverify_params.rs:63-82); `kappa = t` holds in `design_q()` (93-98); `sigma2` is zero on `p2` and `M_s` (qverify_factored.rs:355-360). |
| M6 item 6, merged blinders | G_a / G2 privacy | no problem found (IOP model) | `g_a` and `g2` are fresh, enter only `u_a`, `u2`, `mu'` and their own lanes. The lanes at `Q_3` / `S2` equal `<u, Bas(q)> + gamma * data`, i.e. Psi. Committing earlier changes only the compiled layer (roots, T6). Linear L0 domain / rule-1 PAD(0) (PQ N9): not resolved, still open. |
| S_AG / Theorem T4 | perfect HVZK in the IOP model, conditional on M6 | Pc; **SCOPE** | Holds for the honest public-coin verifier given M6 (with the coin-order repair). The "adaptive challenges" generality fails at the terminal step (finding 3). |
| §2 view table | complete | CONFIRMED | Cross-checked with the serializer (e2e:494-503), `parse_front` / `parse_rest` (e2e:534-597), `QOpenProof` fields. Nothing is sent outside the table. |

### 1.1 M2 replication (review item 1)

The script's maps agree with the code: `zs` (fe:168-170), `ls` (fe:172), `emit` (fe:246-252: `[p0 + nxt, p2 + zs(j,2),
p3 + zs(j,3)]`, `nxt = zcm[3L-1]` at j = L), the lincheck (fe:495-496), `skip = S + g` (zf:14), `T, U` (fe:469),
`z_sq = rho_sq + ..` (fe:579-582), and the wire order (e2e:495-500 and parse e2e:540-548). `pi` is list slot 238
(e2e:375) and is correctly excluded. `rho_sq` is not in `list`, so it is not in the O_0 carried rows (it lives in W2 aux).
None of the unmasked shifts reads a coin: `cc`, `g0`, `p0..p3`, the lincheck `c0, c2` and `h_k` are coin-free.

Hand derivation for L = 3 (coins `zcm[0..9)`): rows `{2,3,4}, {0}, {1} | {5,6,7}, {3}, {4} | {8}, {6}, {7}`. The unit
rows give 0, 1, 3, 4, 6, 7, 8; then `{2,3,4}` gives 2 and `{5,6,7}` gives 5. Rank 9. For L2 = 2 (`lcm[0..4)`): rows
`{1,2}, {0} | {3}, {2}`, rank 4. This is the triangular order the note gives (`m_{j+1,1}` occurs only in `c0_j`; tail
only in `c0_L`).

### 1.2 Review items 4-5, 7

- Item 4: the front end reads only body cells and front coins. The level-0 kernel is claims on body rows plus `carried`
  (qopen_fold.rs:159-161, 487-504). Later kernels use `lay_dp(.., None)` (qopen_prover.rs:271). Pads are never weighted.
  Caveat: the folded `v` carries *pad images* of `p_0` into O_1's carried region (qopen_fold.rs:470). Those are later
  shifts depending on an earlier coin, which M1 allows in transcript order.
- Item 5: confirmed, apart from finding 1.
- Item 7: no two-witness distinguisher was found in the IOP model. The only witness-correlated randomness found is
  finding 1 (`time` mode).

## 2. T5: SEC_C_EMBED.md

| item | claim | class | notes |
|---|---|---|---|
| E1 | pins give `eq = X^j / D7`, F2-independent | CONFIRMED | `prod (1 + X^(2^i)) = sum_{t<128} X^t` = the all-ones element; `ag_pins` (fe:618-622) and `d7inv = (!0,!0)^-1` (zf:122) match. |
| E1' | residual survives `r` w.p. >= 1 - 19/2^128 | CONFIRMED | `r = pins || sample_f128_vec(19)` is drawn after the O_0 roots (fe:637-638); the MLE argument and SZ are correct. |
| E2 | reduced-claim identity at every P | CONFIRMED | F1 is certified as a function identity by `check_symbolic_basis_products` (64x64 products, symbolic in the function field), extended to all binary `u, v` by F2-bilinearity. `block_convolution_symbolic_check` certifies the formula for `B`, not F1. The note should cite the 4096-product check as the source of F1. |
| E3 | detection against adversarial `S~`, `M'` | CONFIRMED (conditional on [AG] (B.4)); **SCOPE** label | `prefix(w) = prefix(P_vec)` regardless of `S~` and `M'`. No prover strategy zeroes `w` (review item 3). F3 is the AG paper's lemma (eq. (3.4) and (B.4): "for every 0 != w in F^222"), valid since the scalar-extended function field stays a field (`full_constant_field_GF2: ok`). The certificate checks only the numeric inputs (degrees, 2248, the point-count bound), not the norm lemma. Relabel F3 "[AG (B.4)] + [Cert numerics]". |
| E4 | C weights and index map | CONFIRMED | `bit_weights_c` (fe:432-436) uses `lc = psi[..64]` (fe:629) and `eq(r_0, v>>6)`. `x_c = r[1..]` (fe:524, 676). The coin mapping in `link_spec_from_front` (t%9 row, t/9 lane; qverify_factored.rs:340-341) equals `to_carried` (fe:161-165). |
| E5 | sampler uniform on Y | CONFIRMED | Per point `1/4 * 1/8 * 1/|F|`. Points with x = 0 are excluded because `eta(0) = 0` (AG_ETA bit 0 clear); there `quartic_core` would return duplicate roots and break uniformity. Points with x = 1 are excluded by `d`. Otherwise the four roots are distinct. |
| Theorem E | binding of the C claim to the committed witness | Pc (A1, A2); **SCOPE** | Correct as a reduction. Using N3 generically is consistent with PQ N3 (hidden constant "a function of D1 and earlier challenges"). N5's pin term (`pinval`, `beta` at the pin) does not involve the round-one weights, so replacing `L^S(z)` by `phi` does not affect it. This is plausible, but PQ N5 was not re-derived. Scope: "false statement" is vacuous without public inputs (finding 4); identity C only (§6/§7 open, correctly labelled). |
| stats prover-only | `s_c`, `s_ab`, `img_*` | CONFIRMED | No verifier path reads them (verify_inner e2e:612-645 uses only `Hlc`). |
| ledger bookkeeping | 246 vs 247 | CONFIRMED | Conservative by 1/2^128. |

## 3. T6: SEC_MERKLE28.md

| item | claim | class | notes |
|---|---|---|---|
| §1 encodings | leaf/parent/root/wire/FS | CONFIRMED | `leaf28`/`parent28` (zc:90-103). The prover's `hash_many` uses flags 16, start 1, end 0, counter 0, no increment (zc:177). `salt16` words 12-15 = (0, 0, 16, 18) (zc:144-146; v[12], v[13] zero-initialized). The x86 scalar `compress4` sets s[12..14) = 0 by initialization (qverify_merkle.rs:205-209). The verifier truncates through `cv_to_hash` (235-241) and `hash_pair -> parent28`. Parser: 28 bytes then zero-pad (e2e:526). Trailing bytes rejected (e2e:595). FS absorbs `0x05 \|\| u64le(32) \|\| node32` (challenger.rs:324-339, 438-440). The 1-block W2 leaf gets flags 1\|2\|16 (qverify_merkle.rs:299). Apple aarch64 aside: finding 5. |
| H1 | injective encodings | CONFIRMED | Positions are strictly ascending and `< n` (qverify_merkle.rs:322, 394), and the height is fixed. |
| H2 | online extraction, `4 q^2/2^224` | CONFIRMED (A-IC) | Target count `3q` node + `q` CV is right. Block indices are not needed (flags + len + fixed block count; review item 2). Two presentational points: treat a query as its first evaluation of an input; E should accept only well-formed inputs (zero tail words, correct `len`). A malformed query with the right output forces the verifier's well-formed recomputation into COL, so the bound is unaffected. |
| H3 | compiled HVZK `q N/2^128 + ...` | **GAP** (sketch; part of the reasoning WRONG) | (a) The factor `N` is avoidable. The final compression's input contains the row-dependent chaining value (O_0: the salt block's `cv`; O_3\|G_a: `cv` plus the row tail; W2: the row itself with `cv = K`). So one query hits only leaves with an identical (cv, tail), not "any of the N leaves". Distinct positions have distinct rows except with probability about 2^-128 per lane (the pad maps differ at two positions under PAD(s)). The term becomes about `q / 2^128` (+ negligible); at q = 2^100 it is about 2^-28, not 2^-7.66. `q N / 2^128` remains a valid loose bound, and the position-counter "repair" is not needed for this purpose (review item 4). (b) The programming argument is not written. The `mu'`-before-`gamma` order needs the simulator to choose `gamma` first and program `H(prefix \|\| mu')` (finding 3). (c) A-PRF fails in `time` mode (finding 1); two PRF terms. (d) The programming count 2^14 is fine. |
| H4 | FS + grinding + Merkle | Pc (RBR), proof sketch; **SCOPE** label | The grinding argument is correct even for an adversary that computes the squeeze before checking the PoW: only nonces with both evaluations count, at most q of them, each `eps * 2^-19` by independence of distinct RO inputs (state_digest = hash(stream) vs the XOF of stream \|\| nonce \|\| squeeze header). Sum vs max: `q * Sum` is conservative (correct). Treating the AG sampler chain as one event per distinct `S~`-prefix is correct (E5). The L0 bias `(1 + n/2^64)^320 - 1 = 2^-35.5` was re-derived. §0 says "proved conditional", but H4 is labelled a sketch with CCHLRR19/BCS constants not re-derived; §0 should say "sketched conditional". "False statement": finding 4. |
| domain separation | Merkle vs FS/PoW/RNG/derive_key | CONFIRMED | Merkle: cv = K, flag 16, never ROOT. FS/PoW: unkeyed (no 16). RNG: flag 16 with ROOT (XOF; `QRand` input 18 bytes). derive_key: 32/64. The inputs are pairwise distinct by the flag word. |
| §6 ledger | one ledger | CONFIRMED (arithmetic) | Re-run identical; equals `model.py` 100.7894 by assert. IOP terms are model terms [Inh]. The AG row "proved given [Cert]" should read "given [AG (B.4)] + Cert". The ZK row should use the corrected H3 term. |
| §4 attack table | | CONFIRMED | No additional attack succeeded: padding bytes, leaf/parent confusion, cross-tree reuse, row-length games, salt grinding, cross-protocol. |

## 4. Overclaim and label check

- T4 §0 "proved for the AG-specific obligation": acceptable, given M2/M3/M4. The adaptive-challenge sentence (§0 bullet
  "Adaptive challenges", §6 first bullet) should be restricted to the honest public-coin verifier until S_AG is reordered.
- T4 §5 "Error zeta = 0 in the IOP model": conditional on M6. Correctly labelled [Pc].
- T5 F3 tagged [Cert]: overstated, see E3. T5 §0 "proved, conditional": fine. "UNRESOLVED": correct.
- T6 §0 "Fiat-Shamir composition is proved conditional": H4 itself is a sketch. "binding proved in A-IC": fine.
- T6 §5/§7 "zero-cost repair (position counter)": harmless, but motivated by the incorrect N-factor reasoning.
- None of the notes claims HVZK, >100-bit soundness or binding unconditionally. CURRENT_STATE.md lines 297 and 386 call
  the build "HVZK". Per the T4 result that word should read "HVZK mechanisms enabled; HVZK unproved". This reviewer did
  not edit CURRENT_STATE.md.

## 5. What remains unresolved, per security requirement

**HVZK (honest verifier, compiled).** UNRESOLVED.
1. M6 (Design-Q back-end core lemma): linear level-0 domain with rule-1 pads (PQ N9, INV-7'); merged blinders (no
   privacy problem found); HG profile. Restate it in transcript coin order (finding 2).
2. S_AG terminal step: reorder for adaptive challenges, or restrict the claim (finding 3).
3. Written compiled-ZK proof (H3): FS programming including the AG sampler chain and `mu'`/`gamma`; replace the
   `q N/2^128` reasoning by the per-row argument (about `q/2^128`).
4. Prover randomness: fix the `time` mode `in_seed` reuse (finding 1); count 2 x Adv_PRF; A-PRF for keyed BLAKE3 XOF.
5. `Params::validate` should enforce `kappa_s >= t_s` and `kappa2 >= t2` (the privacy budget currently holds only by
   the hard-coded profile).

**Soundness > 100 bits.** UNRESOLVED.
1. The packed IOP's RBR (knowledge) soundness, premise of H4: PQ N1-N12, SPEC §8 adapted to Design Q (A1, A2). The
   100.789-bit figure is the sizing model's per-query sum, not a proved bound. At q = 2^100 the bound is about 0.58.
2. Proved pieces: E1', E3 (given [AG] (B.4) and the certified numerics), E5, H2, and the grinding / bias / sampler
   accounting of H4.
3. Formulate the target as knowledge soundness for a relation without public inputs, or bind the instance (public
   compression inputs/outputs) into `Stmt`. Otherwise "false statement" is vacuous (finding 4).
4. A-IC for truncated non-root BLAKE3 compressions and A-RO for the BLAKE3 transcript mode stay assumptions. The CCHLRR19
   and BCS/CY constants were not re-derived.
5. T1 (non-identity C, virtual W, two witness points) and T3 (inferred C): not covered; the notes' §6/§7 contracts stand.

**Binding (Merkle, 28-byte nodes).** RESOLVED IN THE IDEAL-COMPRESSION MODEL (H2: `4 q^2/2^224`, about 2^111-query
birthday), modulo stating H2's first-evaluation and well-formedness conventions. Open: A-IC itself for truncated
non-root CVs (an assumption, no published analysis); the composition with RBR (H4) inherits the soundness premise above.
