# T6: the 28-byte Merkle construction of zx6-comb: exact encodings, binding, hiding, Fiat-Shamir composition, one ledger (2026-11-30, Round 5, Worker C)

Labels: **[P]** proved here; **[PM]** proved here *within a stated idealized model* (the model is an assumption);
**[Pc]** proved here conditional on a named premise; **[Inh]** inherited and unproved; **[C]** code (file:line);
**[S]** script output (`src/sec_round5/sec_ledger.py`, `sec_ledger_output.txt`); **[Mod]** sizing-model arithmetic
(`X86_REASSESS/parameter-model/model.py`, run unchanged). Nothing was benchmarked or changed. `zc` =
`src/zx6-comb/zc.rs` (the source compiled into `~/zx6-comb`; the HASH_GEOM node code is identical to
`src/hash_geom/zx6-hg/zc.rs`), `e2e`/`fe`/`pk/` as in SEC_AG_MASK.md.

## 0. Result first

**Result type:** binding/extraction is **proved in the ideal-compression model** (H2). Fiat-Shamir composition is
**proved conditional on the IOP's round-by-round soundness** (H4), and that soundness is the unproved packed-IOP ledger.
Compiled hiding is **argued with explicit terms** (H3, a proof sketch following [Z] App. B; not a full BCS-ZK proof).
No counterexample was found. One weakness was found and quantified: leaves carry no position, so the multi-target salt
term is `q N / 2^128` with `N = 2^20.34`, not `q / 2^128`; a zero-cost repair exists (§5). **The security requirement
remains UNRESOLVED** because the IOP RBR premise is unproved.

Exact statements (q = total number of BLAKE3 compression-function evaluations by the adversary and the verifier,
counting FS and PoW queries; model of §2):
- **H2 [PM]:** an online extractor that reads only the query log when a root is absorbed fails, for all roots and all
  openings in the run, with probability at most `4 q^2 / 2^224`.
- **H4 [Pc]:** if the packed IOP has RBR soundness with the per-round errors of the model ledger (sum `2^-100.789` [Mod];
  the query rounds are divided by `2^19` for grinding), then the compiled argument has soundness error
  `eps(q) <= q * 2^-100.789 * (1 + 2^-35.5) + 4 q^2 / 2^224`. For `q <= 2^100`, the hash term is below `2^-21.2` times
  the IOP term. The weakest generic hash attack (collision) costs about `2^111` queries.
- **H3 [argued]:** compiled HVZK error `<= zeta_IOP + q * N / 2^128 + q * 2^14 / 2^224 + Adv_PRF`, with
  `N = 1,331,200` leaves in all trees (`q N / 2^128 = q * 2^-107.66`), and `zeta_IOP = 0` given SEC_AG_MASK.md M6.

HASH_GEOM §3.2 is consistent with this but under-counts two terms. Its "commit-before-challenge `q / 2^224` per root" is
multi-target over every child slot in the log (`3 q^2 / 2^224` overall). Its collision constant `c <= 3` becomes 4
here. Neither changes the conclusion.

## 1. Exact encodings in the measured binary [C]

BLAKE3 flags: CHUNK_START 1, CHUNK_END 2, PARENT 4, ROOT 8, KEYED_HASH 16, DERIVE_KEY_CONTEXT 32, DERIVE_KEY_MATERIAL 64.
`f(cv, block, ctr, len, flags)` = the compression function. "CV" = its first 8 output words (BLAKE3 spec).

| object | exact definition | code |
|---|---|---|
| key | `K = blake3::derive_key("zook x86 opening merkle nodes, 28-byte truncated keyed BLAKE3, v1 2026-11-30", "")` | zc:77-81 |
| `T28` | first 7 little-endian words (bytes 0..28) of a CV; in memory a node is `[u8; 32]` with bytes 28..32 = 0 | zc:88, pk/qverify_merkle.rs:235-241 |
| leaf | `x = row || salt` (`|salt| = 16`), one chunk: `cv_0 = K`; block k = `x[64k, 64k+64)` zero-padded, `len_k = min(64, |x| - 64k)`, `ctr = 0`, flags `16 | (k=0 ? 1) | (last ? 2)`; leaf = `T28(cv_last)`. No ROOT. | spec `zc::leaf28` (zc:90-96); prover AVX path zc:165-197 (`hash_many` with key K, flags 16, start 1, end 0, then `salt16`: len 16, flags 2\|16, counter words 0); verifier `leaf_hashes_batched` pk/qverify_merkle.rs:270-311 |
| parent | `T28( f(K, l[0..32] || r[0..32], 0, 64, 4 | 16) )`, with `l, r` in-memory nodes (bytes 28..32 zero) | `zc::parent28` (zc:98-103); prover zc:220-238; verifier `hash_pairs_batched` pk/qverify_merkle.rs:244-266 |
| tree | flat, power-of-two, fixed height known to the verifier; no position or level index is hashed | `tree_fill_parents`, `build_tree` |
| forests | `O_0`: two trees, 2^17 leaves (ambient `[7 2^17, 2^20)`) and 2^20 leaves (`[2^20, 2^21)`); `O_1` 2^17; `O_2` 2^14; `O_3 | G_a` 2^11; `W2 | G2` 2^11 | pk/qverify_params.rs:93-98 |
| row lengths | `O_0` 32 lanes = 512 B (leaf 528 B: 9 blocks, last len 16); `O_1`, `O_2` 16 lanes = 256 B (5 blocks, last 16); `O_3 | G_a` 17 lanes = 272 B (5 blocks, last len 32); `W2 | G2` 2 lanes = 32 B (1 block, len 48, flags 1\|2\|16) | lanes from `Params` |
| multiproof | sorted unique positions; bottom-up; a sibling is consumed iff the partner is not opened; exact consumption; per tree in tree order | `verify_multiproof_batched`, `verify_forest` pk/qverify_merkle.rs:315-413 |
| wire | every root/sibling 28 bytes (`put_hashes`, pk/qverify_proof.rs:50-54); parsers take 28 bytes and zero-pad (e2e:526 `Rd::hashes`; pk/qverify_fold.rs:386-390); every length is fixed by the profile or by the replayed query sets; trailing bytes rejected (e2e:595) | |
| FS transcript | `FsChallenger::with_hash(b"zook-design-q-e2e-v0", Blake3)`: unkeyed BLAKE3 **hash mode** over an op-coded, length-prefixed byte stream. Root absorption `observe_bytes(node32)` = `0x05 || u64le(32) || root28 || 0^4`. Squeeze = BLAKE3 XOF of the stream, then absorbed. | mirror `flock-core/src/challenger.rs:227-380`; e2e:119-124, 454, 621; fe:576 (W2); pk/qopen_prover.rs (O_{s+1}); e2e:570 (parser replay) |
| PoW | `blake3::hash(state_digest || counter-encoding)` (64-byte preimage, unkeyed); 19 leading zero bits; nonce absorbed by `observe_bytes(u64le)` | challenger.rs:384-560 |
| prover randomness | `Hasher::new_keyed(seed).update(b"zook-qopen-rand-v0").finalize_xof()`, seed from `/dev/urandom`; coins, salts, pads, `seed_open` are consecutive segments | pk/qopen_code.rs:62-88, e2e:372-391, 656 |
| profile binding | `profile_digest` hashes `NODE_CONTEXT`, `NODE_BYTES` and the leaf/parent/FS-absorption definitions into the statement, absorbed first | e2e:110-118 |

Flags separate the domains at the input of every compression. Merkle compressions have KEYED_HASH set and ROOT unset.
FS and PoW compressions have KEYED_HASH unset. The prover-RNG compressions are keyed with the secret seed and always
carry ROOT (one 18-byte block, then XOF output blocks). `derive_key` uses flags 32/64. No two of these uses can produce
the same compression input.

## 2. Assumptions (the model)

- **A-IC (ideal compression).** On the inputs used here, `f` behaves as a random function to `{0,1}^256`. Truncations of
  its outputs are then uniform on `{0,1}^224`. This is the modelling choice of the BLAKE3 analysis (compression function
  as an ideal primitive). No published analysis covers *truncated non-root* CVs, nor full non-root CVs in this use. The
  four fixed zero bytes in each half of the parent block are known message words, so an attack exploiting them would
  have to go beyond the ideal model.
- **A-RO.** The BLAKE3 hash/XOF mode used by the transcript is a random oracle (indifferentiability of the BLAKE3 tree
  mode from A-IC is asserted by its designers; not re-derived here). Needed for FS and for programming (H3).
- **A-PRF.** The XOF keyed with a uniform secret 32-byte seed is a PRF (prover randomness; ZK only).
- **Counting.** `q` includes every compression evaluated by the adversary and by the verifier. Honest-prover tree work is
  about `1.27 * 10^7 = 2^23.6` compressions per proof [S]. Each FS squeeze and each PoW hash counts at least 1.

## 3. Lemmas

**H1 (injective encodings; no type confusion) [P from §1].** For a fixed tree (row length and height fixed by the
profile): (a) `(row, salt) -> (blocks, lens, flags)` is injective, because lengths are fixed and `len` plus zero padding
determine the bytes; (b) `(l28, r28) -> l28 || 0^4 || r28 || 0^4` is injective; (c) a node at height `k` is always
recomputed by the verifier as a parent output (`k > 0`) or as a leaf output (`k = 0`), never both, because the height is
fixed and positions are bounded (`verify_multiproof_batched` rejects positions `>= n` and non-ascending lists); (d) root
absorption `0x05 || 32 || root28 || 0^4` is injective in `root28`; (e) a nonzero padding byte cannot appear on the wire,
and every computed node is truncated before it is used (zc:183, 191, 235; pk/qverify_merkle.rs:240). So the hashed form and
the absorbed form of a node are the same 32 bytes, and "truncating serialized paths only" (CURRENT_STATE's warning) is
not what the code does. *Proof:* read off §1. ∎

**H2 (binding / online extraction) [PM: A-IC].** Run any adversary with `q` total queries. When a root `rho` of a tree
of known shape is first absorbed into an FS query at time `tau`, let `E` walk the log *as of `tau`*. From `rho` it
finds the parent query (cv K, flags 20) with `T28(out) = rho`, recurses into its two halves down to height 0, then
finds the leaf-final query (flags 2|16, plus 1 if one block) with `T28(out)` = the leaf value, and follows the chain of
`cv` inputs back through the known number of blocks to a block-0 query with `cv = K` and flags 1|16. It outputs
`(row_i, salt_i)`, or `bot` where some step finds no query. Let BAD be the event that some opening of some position `i`
against some absorbed root, accepted by the verifier's Merkle check at any later time, differs from `E`'s output for
`(rho, i)`, or that `E` output `bot` there. Then `Pr[BAD] <= 4 q^2 / 2^224` (more precisely
`3.5 q^2/2^224 + 2 q^2/2^256`).
*Proof.* Define two events over the whole run.
COL: two distinct queries of the same node type (both parent, or both leaf-final) with equal `T28` outputs, or two
distinct chain queries with equal 256-bit outputs: `<= q^2/2^225 + q^2/2^257`.
LATE: some query made at time `tau'` has an output (its `T28` for node types, the full 256 bits for chain types) equal to
a *target* already present before `tau'`. Targets are: a child half of an earlier parent query; an absorbed root; the
`cv` input of an earlier chain or leaf-final query. There are at most `3q` node targets and `q` CV targets, so
`Pr[LATE] <= q * 3q / 2^224 + q * q / 2^256`. A fresh random output hits any fixed set of `m` 224-bit values with
probability `<= m / 2^224`, by A-IC and a union bound.
Suppose neither event happens, and the verifier accepts an opening of position `i` against `rho` (absorbed at `tau`).
Walk the verifier's own recomputation of the path top-down. The verifier's top query has output `rho`. If it was made
before `tau`, it is, by ¬COL, the unique parent query `E` used, so its two input halves are `E`'s children. If it was
made at or after `tau` (including by the verifier itself), its output hits the target `rho`, which is LATE. By
induction, every node value on the verifier's path equals `E`'s value, and each is a target present before `tau`. The
same argument along the chain's `cv` links (256-bit targets) reaches block 0. So the verifier's `(row, salt)` equals
`E`'s, and `E` did not output `bot` (each step had a pre-`tau` query). ∎
Consequences. Position binding for every tree, opened row and salt alike. Salts need no transcript absorption because
the root binds them. The L0 forest's two trees and the merged-blinder lanes (`G_a` in `O_3`, `G2` in `W2`) are covered,
since a lane is just part of the row.

**H3 (compiled hiding / HVZK of the argument) [argued: A-IC, A-RO, A-PRF; proof sketch].** Let `S_AG` be the IOP
simulator (SEC_AG_MASK.md §3). The compiled simulator does the following.
(1) Run `S_AG`.
(2) For each oracle, put the simulated opened rows at the queried positions with fresh uniform salts. Give every
unopened leaf a fresh uniform 224-bit digest instead of a hash. Compute the parents with the real `f`.
(3) Program the FS oracle so that every squeeze returns `S_AG`'s challenges.
(4) Grind the PoW nonces with the real hash.
A distinguisher making `q` queries sees a difference only if one of three things happens.
(a) It queries the final compression of an unopened leaf. That input contains the leaf's uniform 16-byte salt.
Leaves carry no position, so one query input can match *any* of the `N_u <= N` unopened leaves:
`<= q N / 2^128 = q * 2^-107.66` [S].
(b) It queries a parent whose input contains a digest it never saw (`<= q * #nodes / 2^224`, negligible).
(c) It queried a programmed FS point before the simulator programmed it. Each programmed prefix contains a root that
is uniform over `2^224` values in the simulation. At most about `2^13.3` squeezes are programmed: 19 + up to
`2 * 4096` sampler draws + about 100 others. So `<= q * 2^14 / 2^224`.
Add `zeta_IOP` (0 given M6) and `Adv_PRF`. The sketch follows the published pattern ([Z] App. B, Lemma B.2, whose
leaves hash the position, `H(x, f(x))`, and so get `T * 2^-kappa` without the factor N; [BCS16]). It is not a full proof:
the programming argument for this transcript (including the AG sampler's variable number of squeezes) is not written
out.
*Zero-cost repair (optional; not implemented):* hash the global leaf position into the leaf, for example as the BLAKE3
chunk counter (`ctr = position` instead of 0; `hash_many` takes a counter). This removes the factor `N`
(`q / 2^128`). It changes the proof format (profile bump) and costs no compressions. Without it the margin is 7.66 bits
over the 100-bit target, so this is **not** a counterexample.

**H4 (Fiat-Shamir + grinding + Merkle composition) [Pc: premise RBR].** Premise: the packed IOP (front end with the AG
round, plus the Design-Q opening) has RBR soundness. There is a state function under which every round `i` moves a
doomed state to a non-doomed one with probability at most `eps_i`, and these are the per-round terms of §6 (before the
grinding credit). Then, under A-IC and A-RO, the compiled verifier accepts a false statement with probability
`<= sum over the adversary's FS queries of eps_{round(query)}' + Pr[BAD]
 <= q * Sum_i eps_i' * (1 + 2^-35.5) + 4 q^2 / 2^224`,
where `eps_i' = eps_i` for challenge rounds, `eps_i' = eps_i / 2^19` for the four query rounds, and the factor bounds
the `lo mod n` bias at level 0.
*Proof sketch.* For each FS query, evaluate the state function on its transcript prefix. The oracles are those extracted
by H2 from the log when each root was absorbed. Outside BAD, every opening the adversary later presents agrees with
these oracles, so the state of an accepted transcript is the state of an IOP transcript with fixed oracles. By RBR, the
final state of an accepting transcript is not doomed, while the initial state of a false statement is doomed. So some FS
query must move the state from doomed to not doomed ("lucky"). A query on a fresh prefix is lucky with probability
`<= eps_i`, because its output is uniform (A-RO).

Each round needs care:
- **AG round:** the curve point is a deterministic function of the prefix through up to 8192 chained squeezes. Count one
  lucky event per distinct prefix after `S~`. That event has probability `<= 2248/n`, since `P` is uniform on Y given
  uniform outputs (SEC_C_EMBED.md E5).
- **Query rounds:** a query set counts only with a valid PoW nonce. The PoW bit (`blake3::hash` on the state digest and
  counter) and the challenge squeeze (XOF after absorbing the nonce) are evaluations at different oracle inputs. So for
  each nonce the two are independent: valid with probability `2^-19`, lucky with probability `eps_i`. An adversary can
  only test validity by querying. That gives `<= q * eps_i * 2^-19` in expectation over all of its PoW queries.
- **Level 0:** the indices are `lo mod n`, `n = 1,179,648`. Each index has probability `<= 1/n + 2^-64`, which
  multiplies the survival term `(1 - delta_0)^320` by at most `(1 + n/2^64)^320 = 1 + 2^-35.5` [S].

A union bound over the at most `q` queries and BAD finishes the sketch. The general form is RBR soundness implies FS
soundness `<= q * eps_rbr` (Canetti et al., STOC 2019), plus BCS-type extraction (Ben-Sasson-Chiesa-Spooner TCC 2016;
Chiesa-Yogev, *Building Cryptographic Proofs from Hash Functions*). Their exact constants were not re-derived here. The
extraction constant above is derived directly in A-IC and replaces them for the Merkle part. ∎ (conditional)
**Why this does not close the requirement:** the premise is the packed IOP's RBR soundness. It is modelled
(`model.py`, PQ §7, SPEC §8, SEC_C_EMBED.md Theorem E), not proved.

## 4. Counterexample search (attacks tried, and why each fails)

| attempted attack | outcome |
|---|---|
| set padding bytes 28..32 of a sibling/root to make two encodings of one node | not expressible on the wire (28 B parse); computed nodes truncated; H1(e) |
| hash the full 32-byte node but serialize 28 (inconsistent) | not the case: prover `tree_fill_parents` and verifier `cv_to_hash` truncate before the parent; HG tamper tests (HASH_GEOM §6) |
| present a leaf value as an internal node (leaf/parent confusion) | fixed height + flags differ (2/1 vs 4); H1(c) |
| row-length games (open a 16-lane row as 32 lanes) | lengths fixed by the replayed profile (`rd.opening(dom, pos, cpr)`); block count fixed |
| reuse another tree's root/path (L0 has two trees) | roots absorbed separately in order; `verify_forest` checks `roots.len() == trees.len()` and splits positions by ambient range |
| multi-target second preimage against honest trees | not a soundness threat (the adversary builds its own trees); within H2 anyway (`q * targets / 2^224`) |
| choose a root never produced by a query | LATE event, `<= q / 2^224` per root |
| collision on 224-bit nodes | `~2^111` queries (birthday, A-IC); counted in H2 |
| cross-protocol: make a Merkle compression coincide with an FS/PoW/RNG compression | impossible: flag words differ (§1) |
| salt grinding to steer FS | salts are not absorbed; roots are, so changing salts changes the root (one FS query each); counted in q |
| query-index bias at L0 (`lo mod n`, n not a power of 2) | factor `1 + 2^-35.5` on the L0 query term [S] |
| sampler exhaustion as a soundness escape | a panic is a rejection, never an acceptance |
| hiding: low-entropy rows with a known leaf CV prefix | the final block holds the 128-bit salt; distinguishing needs the salt (H3(a)); the multi-target factor N is the cost of position-free leaves |

## 5. Hiding-specific facts

- Salts: 16 bytes per leaf, from the prover XOF. L0 salts: e2e:377-378. Later levels and W2: `rand_salts`. Opened salts
  are revealed with their rows. Unopened salts are never revealed.
- Unopened rows are also pad-masked at the IOP level (M6). Salts give hiding of the *commitment strings*; pads give
  hiding of the *opened values*. These are separate obligations.
- Repair option (H3): leaf counter = global position. Cost: format change only. Benefit: removes the `q N / 2^128` term,
  leaving `q / 2^128`.

## 6. One ledger (zx6-comb; consistent with T4/T5)

Soundness, per FS query, model convention ("sum of per-round terms", 19-bit grinding credited only to the four query
rounds) [S, Mod]:

| term | value | status |
|---|---|---|
| front end, `r_rand` (pins, E1') | 19/2^128 | proved (SEC_C_EMBED E1') |
| front end, AG round (E3) | 2248/n = 2^-116.87 (model uses 2^-116) | proved given [Cert] (E3, E5) |
| front end, other PQ §7 rounds | 247/2^128 | [Inh] PQ N3-N7 |
| total front (model numerator 4362) | 2^-115.91 | |
| L0 fold rounds 1-5 | 2^-103.83 .. 2^-107.83 | [Inh] SPEC §8 FOLD |
| L0 query round (t=320, /2^19), x (1 + 2^-35.5) | 2^-103.09 | [Inh] SWITCH; bias factor [S] |
| L1 folds; L1 query (t=156) | 2^-108 .. 2^-111; 2^-103.11 | [Inh] |
| L2 folds; L2 query (t=114) | 2^-111 .. 2^-114; 2^-103.68 | [Inh] |
| L3 folds; terminal (gamma, base); terminal query (max(L3 t=111, W2 t=102)) | 2^-114 .. 2^-117; 2^-116; 2^-103.03 | [Inh] TERM |
| zeta batching x3 | 2^-128 each | [Inh] |
| **IOP sum** | **2^-100.789 (100.789 bits)** | [Mod], premise of H4 |
| Merkle extraction (H2) | `4 q^2/2^224` total (per query `4q/2^224`) | [PM] |
| AG sampler exhaustion | completeness only, 2^-187.6 | [P] E5 |

Compiled soundness (H4): `eps(q) <= q * 2^-100.789 + 4 q^2/2^224`. At `q = 2^64, 2^80, 2^100`:
IOP `2^-36.8, 2^-20.8, 2^-0.8`; hash `2^-94, 2^-62, 2^-22` [S]. Per query: `2^-100.789 (1 + 2^-21.2)` for `q <= 2^100`.

Zero knowledge (compiled): `zeta <= 0 (IOP, given M6) + q * 2^-107.66 (salts, multi-target) + q * 2^-210 (programming)
+ Adv_PRF`. At `q = 2^100` the salt term is `2^-7.66`.

**Modelling choices** (each one is a decision, not a theorem): sum-of-rounds ledger with grinding credited per query
round (Flock's convention instead asks 100 bits per round); RBR premise taken from the model; A-IC for truncated
non-root CVs; A-RO for the BLAKE3 transcript; the BCS/FS constants derived here, not taken from the literature;
"bits" read as per-query success probability, with a hash budget `q <= 2^100`.

## 7. Open obligations

1. The packed IOP RBR soundness (premise of H4): PQ N1-N12, SPEC §8 adapted, SEC_C_EMBED.md A1/A2. Not proved.
2. A written compiled-ZK proof (H3 is a sketch), including FS programming with the AG sampler.
3. A-IC for truncated non-root BLAKE3 CVs, and A-RO for the BLAKE3 transcript mode: assumptions.
4. Optional: the position-counter repair (§5), if a 128-bit hiding term is wanted.
5. `Params::validate` does not check `kappa_s >= t_s` (SEC_AG_MASK.md M6); it is a privacy check, recorded here because
   the budget hypothesis also feeds H3.

## 8. Review requested

1. **Encodings:** re-derive §1 from `zc.rs` (`leaf28`, `parent28`, `leaves_serial`, `salt16`, `tree_fill_parents`),
   `pk/qverify_merkle.rs` (`leaf_hashes_batched`, `hash_pairs_batched`, `cv_to_hash`, `verify_multiproof_batched`,
   `verify_forest`), the parsers (e2e:520-600, pk/qverify_fold.rs:380-397), `put_hashes`, and the server copy
   `~/zx6-comb` (read-only; compare SHA-256 with `logs/hash_geom/sources-sha256.txt`). Check in particular `salt16`'s
   state words 12-15 (counter 0, len 16, flags 18) and the x86 scalar `compress4` path.
2. **H2 proof:** the target count (`3q` node targets, `q` CV targets), and whether the chain extraction needs block
   indices (it does not: flags plus fixed length suffice).
3. **H4 sketch:** the grinding argument (independence of the PoW bit and the squeeze), the treatment of the AG sampler's
   chained squeezes as one round, and whether "sum" versus "max" in `q * Sum eps_i'` is used correctly (sum is
   conservative).
4. **H3:** whether the `N` factor is right or can be avoided by a better argument (row entropy plus pads); the
   programming count.
5. **Domain separation:** the claim that no FS, PoW, RNG or derive_key compression can share an input with a Merkle
   compression (flag words).
6. **Ledger:** re-run `python3 -I -B src/sec_round5/sec_ledger.py` and compare with `model.py`'s `ledger_bits` for the
   zx6-comb profile (100.7894).
