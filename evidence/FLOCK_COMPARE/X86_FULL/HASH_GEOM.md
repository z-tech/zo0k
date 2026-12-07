# Shorter Merkle nodes and joint geometry (Tracks 2 and 3, 2026-11-30)

Labels: **[Ms]** measured on the benchmark host; **[C]** counted from code or proof bytes; **[Mod]** sizing-model
arithmetic (`X86_REASSESS/parameter-model/model.py`, `ld_model.py`), not a proof; **[E]** estimate; **[Arg]** our own
security argument, not proved or reviewed outside this project; **[P]** published statement.

## 0. Result first

- **Implemented and measured: `~/zx6-hg` = zx6-ag + 28-byte keyed Merkle nodes + level-1 domain halved to 2^17 under
  unique decoding (queries 320/156/114/111, 19-bit query grinding, no fold grinding, no OOD).**
  - `run.sh test`, `false`, `sparse-test`: **PASS** [Ms], including 7 new tampers of shortened nodes (byte 27/24 of
    siblings at L1, L3, W2; byte 27 of the L0, O_1 and W2 roots), all rejected; a set padding byte is not expressible
    on the wire. Honest proofs 469,472 and 472,056 B; parse/re-serialise identical.
  - **Same-session timing, 4 sessions × (AG, HG, LD, LD, HG, AG), Q_WARM=5, 21 proofs per log, 0 disturbed runs,
    every timed proof verified [Ms]:** total **167.28 ms vs zx6-ag 170.15 ms (−2.88 ms, −1.7%)**; per-session paired
    differences −2.90/−3.05/−2.45/−3.10 ms. Against the list-decoding build zx6-ld (170.01 ms): −2.74 ms.
    Opening 23.95 vs 26.95 ms; verifier 4.55 vs 4.44 ms; L0 commitment unchanged (32.15 vs 32.00 ms).
  - **Proof bytes [Ms]: 468,212-473,384 B** over the 168 timed HG proofs (zx6-ag 473,744-480,320; zx6-ld
    472,872-481,000). Modeled maximum 489,884 B [Mod].
  - Security: the IOP ledger is unchanged at 100.789 modeled bits [Mod]; the 28-byte node construction is argued in
    §3.2 to leave the compiled error within a factor 1 + 2^-20 of the IOP term for every adversary budget below 2^100
    hash queries, with generic collision cost 2^112 [Arg]. Not proved.
- **Verdict:** a same-protocol-family win of about 2.9 ms, larger than the LD profile's (−0.1 to −0.3 ms) because the
  halved L1 needs neither fold grinding nor OOD work. The two are mutually exclusive (both shrink L1); HG supersedes LD
  on speed. It is below the 10 ms bar for the overall goal and does not change the Zook/Flock ratio much
  (167.3 vs Flock ≈ 142.7 ms measured earlier; Flock not re-run in these sessions).
- **Geometry (Track 3):** the 16-lane rate-3/4 profiles (484,472 B with 32-byte nodes; 475,228 B with 28) are rejected
  by count: estimated +5 to +9 ms slower, plus several days of P1/L0-opening rework (§4). L0 35/64 with 28-byte
  nodes fits (487,296 B) but is estimated at only −0.3 to −0.6 ms and cannot be combined with the halved L1; not built.

## 1. Model reproduction (step A) [Mod]

`python3 -I -B src/proposed_hash_budget.py` reproduces `src/proposed_hash_budget.json` byte for byte (diff empty).

| Profile (32 lanes, all UD, 19-bit query grinding, AG front terms) | queries | bits | max 32 B nodes | max 28 B nodes | roots + siblings | L0 cells | later cells |
|---|---|---|---|---|---|---|---|
| AG current domains [1179648, 262144, 16384, 2048] | 320/112/114/111 | 100.784 | 497,696 | 470,748 | 6,737 | 37,748,736 | 4,489,216 |
| L1 halved [1179648, **131072**, 16384, 2048] | 320/**156**/114/111 | 100.789 | 517,856 (over) | **489,884** | 6,993 | 37,748,736 | 2,392,064 |
| L0 35/64 [1146880, 262144, 16384, 2048] | 341/112/114/111 | 100.778 | 515,024 (over) | 487,296 | 6,932 | 36,700,160 | 4,489,216 |
| L0 17/32 [1114112, 262144, 16384, 2048] | 367/112/114/111 | 100.808 | 536,528 | 507,828 (over) | 7,175 | 35,651,584 | 4,489,216 |

LD-geometry rows of NEXT_IDEAS.txt, reproduced with `src/hash_geom/ld_geom_rows.py`
(`ld_model.solve(lanes, six, None, .035, 2, 'printed', domains)` with FRONT = 247 + 2^12 + 19, FRONT_CELLS = 257 and
`build()`'s first-level carried-row count replaced by ceil(257/lanes); output `src/hash_geom/ld_geom_rows_output.txt`):

| Lanes, domains | queries | W2 | fold grind | lists | bits | max 32 B | max 28 B | L0 + later cells | PoW est. |
|---|---|---|---|---|---|---|---|---|---|
| 16, [2097152, 262144, 32768, 4096] | 437/135/78/66 | 102 | 0/19/18/15 | 1/6/8/9 | 100.675 | **484,472** | 451,292 | 33,554,432 + 4,784,128 = 38,338,560 | 4.95 ms |
| 16, [2097152, 262144, 16384, 4096] | 437/135/138/66 | 102 | 0/19/18/15 | 1/6/6/9 | 100.629 | 509,496 (over) | **475,228** | 33,554,432 + 4,521,984 = 38,076,416 | 4.95 ms |
| cross-check 32, [1179648, 131072, 8192, 2048], t_ood 2 | 320/135/142/70 | 102 | 0/19/17/14 | 1/6/5/9 | 100.651 | 498,568 | 471,712 | 40,009,728 | 4.39 ms |

All NEXT_IDEAS numbers (484,472 / 475,228 B, 100.675 / 100.629 bits, queries, fold grinding, 38,338,560 / 38,076,416
cells, 4.95 ms) are reproduced exactly. The 16-lane carried-row count 17 is a model input; see section 4 for what a real
16-lane adapter needs.

New grid (`src/hash_geom/ud28_grid.py`, 36 all-UD 32-lane profiles: L0 34-36/64, L1 2^16-2^18, L2 2^12-2^14,
L3 2^10-2^11): only five fit under 500,000 B with 28-byte nodes, and the halved-L1 profile has the fewest encoded cells
(40.14 M). L1 + L2 both halved, and L1 halved + L0 35/64, do not fit under unique decoding.

## 2. Current hashing, read from the code [C]

Source: `~/zx6-ag` (mirror checked against the server before editing; see section 5).

- **Leaves** (`src/zc.rs` `leaves_serial` + `salt16`, `pk/qopen_leaf.rs` fallback, `pk/qverify_merkle.rs` `leaf_hash`):
  the BLAKE3 non-root chunk chaining value of `row || salt`, unkeyed (IV), CHUNK_START on block 0, CHUNK_END on the
  final 16-byte salt block, no ROOT flag. Rows are 16·lanes bytes (512 B at L0, 256 B at L1/L2, 272 B at L3|G_a, 32 B
  for W2|G2); salt 16 B, drawn from the prover's keyed XOF stream. AVX-512 16-way `hash_many` over the row blocks, then
  a hand-written 16-way compression for the salt block.
- **Parents** (`zc::tree_fill_parents`, `qopen_leaf::hash_parents`, verifier `hash_pairs_batched`, flock-core
  `hash_pair`): `blake3::hazmat::merge_subtrees_non_root(l, r, Mode::Hash)`, i.e. one compression of `l32 || r32` with
  key IV, counter 0, block length 64, flag PARENT, no ROOT. The root is such a non-root parent CV too.
- **Trees**: flat flock-core layout; L0 has two trees (sixteenth 7, 2^17 leaves; sixteenths 8-15, 2^20 leaves);
  later levels and W2 one tree each. Multiproofs: flock-core `merkle_multi_proof` (sorted unique positions,
  bottom-up, deduplicated).
- **Fiat-Shamir**: `observe_bytes(root)` of 32 bytes on the BLAKE3 `FsChallenger` (L0 roots after the statement,
  W2 root inside the front end, O_{s+1} roots at each switch). Opened rows, salts and siblings are not absorbed.
- **Wire**: digests 32 B (`qverify_proof::put_hashes`, parsers `Rd::hashes`, `ByteSource::hashes`).

## 3. The 28-byte construction (specified before code)

### 3.1 Definition

Let `C(cv, m, ctr, len, flags)` be the BLAKE3 compression function and `T28` the first 28 bytes of its chaining-value
output. Fix

    K = blake3::derive_key("zook x86 opening merkle nodes, 28-byte truncated keyed BLAKE3, v1 2026-11-30", "")

- **Leaf** of a row `x` (16·lanes bytes) with salt `s` (16 bytes):
  `leaf(x, s) = T28( BLAKE3-keyed_K non-root chunk CV of x || s )` — CV starts at K, every block carries KEYED_HASH,
  CHUNK_START on the first block, CHUNK_END on the last (the salt block, length 16). Specification function:
  `zc::leaf28` (`Hasher::new_keyed(K).update(x||s).finalize_non_root()`, truncated).
- **Parent** of 28-byte children `l, r`: `parent(l, r) = T28( C(K, l || 0^4 || r || 0^4, 0, 64, PARENT | KEYED_HASH) )`.
  Specification: `zc::parent28` (`merge_subtrees_non_root(l‖0^4, r‖0^4, Mode::KeyedHash(K))`, truncated).
  The zero padding is a fixed injective encoding of (l, r) into one 64-byte block; it lets the existing 16-way
  `hash_many` path run unchanged (one compression per parent, as before).
- **Root**: the top parent (a 28-byte node). **In memory** every node is a `[u8; 32]` whose bytes 28..32 are zero.
  **On the wire** every root and sibling is its 28 bytes; parsers re-pad with zeros, so a nonzero padding byte cannot
  be expressed in a proof.
- **Fiat-Shamir**: the transcript absorbs `root28 || 0^4` (the in-memory node), an injective fixed-length encoding of
  the 28-byte root. Every challenge, query draw and PoW output keeps its length and derivation; only absorbed bytes change.
- **Binding of the choice**: `profile_digest` (hence the statement's `profile_id`, absorbed first) now hashes the
  context string, the node length and this definition, so a 28-byte proof cannot be checked under 32-byte rules.

Domain separation: leaf vs parent by the flags word (CHUNK_START/END vs PARENT), which is an input of every
compression; this tree vs every other BLAKE3 use in the system (the FS transcript, the prover's randomness stream, the
32-byte trees of `zx6-ag`) by the derived key K and the KEYED_HASH flag. Leaves of different oracles differ in length,
which enters the block-length and flag words. No position or level index is hashed: every tree has a fixed height
known to the verifier and multiproofs are checked against that height.

### 3.2 Security obligations [Arg unless marked]

Model: `T28 ∘ C(K, ·)` with the leaf flags and with the parent flags as two independent random functions to {0,1}^224
(the BLAKE3 analysis models the compression function as ideal [P: BLAKE3 specification, security section; truncated outputs give N/2-bit collision resistance per the BLAKE3 README security notes]; truncation of an ideal output is
ideal; no published analysis covers truncated *non-root* CVs specifically, as none covers the current 32-byte non-root
CVs either).

1. **Binding (collision).** Two different openings of one position against one root give a collision of `leaf` or
   `parent` (standard Merkle argument; leaf/parent DS rules out mixed collisions, fixed heights rule out length games).
   With q hash evaluations, Pr ≤ q²/2^225. Multi-target effects do not apply: the prover builds the tree, so the
   relevant event is any collision, already birthday-bounded. Generic cost ≈ 2^112 evaluations (32-byte nodes: 2^128).
2. **Commit-before-challenge (BCS extraction).** The argument needs that a root the adversary did not obtain by
   hashing cannot later be opened: Pr ≤ q/2^224 per root (negligible; 2^-128 at q = 2^96).
3. **Composition with the IOP.** BCS-type compilation gives argument error of the form
   `ε_arg(q) ≤ ε_sr(q) + c·q²/2^λ` with λ the node length in bits and `ε_sr(q) ≤ q·ε_rbr` for round-by-round
   soundness [P: Ben-Sasson-Chiesa-Spooner 2016; Chiesa-Yogev, *Building Cryptographic Proofs from Hash Functions*;
   exact constants not re-derived here]. Our ledger's 2^-100.789 is an IOP-level sum (`model.py`). The hash term
   relative to the IOP term is `c·q²·2^-224 / (q·2^-100.789) = c·q·2^-123.2`, below 2^-20 for every q ≤ 2^100 (c ≤ 3).
   So for every adversary budget at which the >100-bit target is meaningful (q < 2^100), 28-byte nodes change the
   total error by a factor below 1 + 2^-20, and the security level is set by the IOP term, as with 32-byte nodes. Under
   the "attack cost" reading of bits (Flock's and `model.py`'s convention), the weakest hash attack costs 2^112 > 2^100:
   12 bits of margin instead of 28.
4. **Grinding.** PoW is computed on transcript outputs, which keep their length; unchanged.
5. **Hiding / zero knowledge.** Unopened rows are hidden by the 128-bit salts; a node reveals 224 instead of 256 bits of
   a random-oracle output of a salted input, so the existing (unproved, PROTOCOL_Q §6) argument is unchanged.
   Multi-target salt guessing over N ≈ 2^21 leaves: q·N/2^128 (unchanged).
6. **Second preimage against honest trees** (non-malleability, reuse of an honest proof with changed openings): a
   multi-target second preimage over M ≈ 2^22 nodes: q·M/2^224 ≈ q·2^-202 (negligible).
7. **Not covered:** the packed-Zook IOP ledger itself (unchanged, modeled), the BCS constants, the Lean capstone (no
   hash), and any analysis of BLAKE3 beyond the ideal-compression model. A passing test does not establish any of this.

## 4. Geometry candidates (Track 3) [C] + [E]

Measured anchors (zx6-ag, 21-proof medians, `logs/ld/abba-s1`): L0 commitment 31.8 ms (pass-2 transform with
leaf hashing 29.3 ms, parents 2.5 ms; pass 1 runs inside the 32.8 ms witness generator); opening 27.2 ms, of which
L1 encode 5.6, L1 tree 0.7, L1 kernel update 3.2 (320 L0 queries), L2 kernel update 1.0, grinding 4 × ~0.5.
LD_IMPL.md [Ms]: halving L1 and L2 saved 3.8 ms of encode/hash; fold grinding 19/17/14 bits cost +2.2 ms, OOD +0.85 ms.

What the code fixes (read from `src/zc.rs`, `qe2e_x86.rs`, `qopen_params.rs`):
- `zc::P1::new` asserts `log_d == 21 && lanes == 32`; `BLK = 128` cells = 4 rows × 32 lanes per witness block; the
  pass-1 group geometry (2^16 blocks per quarter, 2^18 rows per quarter) and the lower-sixteenth shortcut
  (layer-1 twiddle 0, `s2`, `s3`) are specific to a 2^21 ambient domain with sixteenths 7..15. Pass 1 is fused into the
  witness generator (`q4::P1Ctx`).
- Pass 2 (`p2`, `dfs4_post`, `zook_fused4_range_h`) and the leaf hashing are generic in lanes and dimension.
- The opening's level-0 code (L0Geom hrows = 4, K0 = 786,761, C0ROWS = 9, LANES = 32, five lane-fold rounds, the
  lane-bank statistics and byte-table folded kernel) and the verifier's factored engine are parameterized by these
  constants; the AG front end's carried coins (257 cells) are laid out column-major in 32-lane rows.
- Later-level domains are pure parameters (`up(mu, b, c, kappa, t, d, rule2)`; LD_IMPL and this work changed only them).

| Rank | Candidate | Fits (max) | Work changed vs zx6-ag (counted) | Est. time effect | Implementation cost | Verdict |
|---|---|---|---|---|---|---|
| 1 | **28-byte nodes + L1 domain 2^17, all UD** | 489,884 B [Mod] | L1 cells 4.19 M → 2.10 M; L1 leaves 2^18 → 2^17; L1 queries 112 → 156 (+44 opened rows, L2 kernel update over 156 points); C_2 9 → 12; no fold grinding, no OOD; hash compressions per node unchanged | −2.5 to −3.0 ms [E]; **measured −2.88 ms** [Ms] | parameters + node format (11 files, ~180 changed lines) | **implemented, §5-6** |
| 2 | 28-byte nodes + L0 35/64 (all UD) | 487,296 B [Mod] | L0 cells −1,048,576 (−2.8%); the lower sixteenth becomes 3 sixty-fourths: 3 L0 trees (2^20, 2^16, 2^15); L0 queries 320 → 341 (+6.6% L1 kernel update and L0 openings); pass-1 lower path must skip one layer-6 block | −0.3 to −0.6 ms [E] (≈ 2.8% of the 29.3 ms pass 2 ≈ 0.8, minus ≈ 0.2-0.3 for 21 more queries) | P1 lower-path change + new forest + params | not built: below rank 1 and mutually exclusive with it (L1 halving + 35/64 does not fit) |
| 3 | 16 lanes, L0 rate 3/4, LD later, 32-byte nodes, [2^21, 2^18, 2^15, 2^12] | 484,472 B [Mod] | L0: ambient 2^22, committed upper half 2^21 rows × 16 lanes (33.55 M cells, −11%); leaves 1.18 M → 2.10 M (leaf compressions 10.6 M → 10.5 M row blocks, salt blocks 1.18 M → 2.10 M, parents 1.18 M → 2.10 M: hashing ≈ +7% compressions); L0 queries 320 → 437 (L1 kernel update over 1.57 M rows instead of 0.79 M with 437 points); L0 folds 5 → 4 rounds; L1 message 98,468 × 16 into 2^18: same 4.19 M cells as today; LD fold grinding 19/18/15 + OOD | **+5 to +9 ms slower** [E]: L0 commit −1.3 to +1.7; L1 kernel update +3 to +4; grinding +3.0 (4.95 vs 1.92 ms, model est.); OOD +0.9; L1 encode unchanged vs zx6-ag (+2.7 vs rank 1) | new P1 (log_d 22, 16 lanes, no lower-sixteenth path) and its fusion into the witness generator; L0 opening code at 16 lanes / 4 rounds; C0 = 17 carried rows; LD machinery from zx6-ld; verifier factored engine; new tests: several days | rejected by count |
| 4 | 16 lanes as rank 3 with 28-byte nodes and L2 2^14 | 475,228 B [Mod] | as rank 3 but L2 cells 524 K → 262 K, L2 queries 78 → 138 | ≈ rank 3 − 0.5 ms [E]: still +4.5 to +8.5 ms | rank 3 + node format | rejected by count |
| 5 | 28-byte nodes + L0 17/32 | 507,828 B (over) | — | — | — | does not fit |

Why the 16-lane rows lose although they encode 9-10% fewer cells: the cells removed are level-0 cells whose cost is
mostly the transform (the same butterfly count, ≈ 21 × 2^20 × 16 vs ≈ 20 × 2^19 × 32 + lower path), while leaf count,
parents, L0 queries (437 vs 320) and list-decoding fold grinding all grow, and the L1 oracle is not smaller than today's.

## 5. Implementation (`~/zx6-hg`, sources `src/hash_geom/zx6-hg/`, diff `src/hash_geom/zx6-ag_to_zx6-hg.patch`)

Before editing, the 11 touched files of `~/zx6-ag` were checked byte-identical (SHA-256) to the local mirror. The copy
was made with the SERVER_RULES command; flock-core is unchanged. Hashes of the built sources and binary:
`logs/hash_geom/sources-sha256.txt`.

- `src/zc.rs`: `NODE_BYTES = 28`, `NODE_CONTEXT`, derived key K (`node_key`, `node_key_words`), `F_KEYED`; spec
  functions `leaf28`, `parent28`; the AVX-512 leaf path (`hash_many` with key K and KEYED_HASH; `salt16` flags
  CHUNK_END|KEYED_HASH; scalar tail likewise) and `tree_fill_parents` (key K, PARENT|KEYED_HASH) truncate every node.
  Once per process the batched leaves (16) and parents (64 per level of the first tree) are asserted equal to the spec.
- `pk/qopen_leaf.rs`, `pk/qopen_merkle.rs`: generic-length leaves (W2|G2 32 B rows, L3|G_a 272 B rows) use `leaf28`;
  `verify_opening` uses the verifier's multiproof check; byte accounting 28 B.
- `pk/qverify_merkle.rs`: `leaf_hash`, `hash_pair` (now `parent28`), the 4-lane batched leaves and parents start from
  K with KEYED_HASH and emit 7 words (28 B).
- Wire: `qverify_proof::put_hashes` writes 28 B; parsers `qe2e_x86::Rd::hashes` and `qverify_fold::ByteSource::hashes`
  read 28 B and zero-pad. Breakdown counts 28 B per root/sibling.
- Parameters (both sides): L1 `up(4, 49_152, 21, 156, 156, 17)` / `lv(..., 17, [(0, 2^17)])`, L2 C = 12; profile
  name `design_q_hg_ud_l1half_q320_156_114_111_node28_20261130`; `profile_digest` additionally hashes the node
  definition (§3.1). K values: 786,761 / 49,329 / 3,198 / 367.
- Tests (`qe2e_x86.rs` test mode): the old tamper of byte 31 (now padding) moved to byte 27; new "28-byte node" tampers;
  padding check; wire length = breakdown sum.

## 6. Tests and timings

Logs: `logs/hash_geom/hg-build.log`, `hg-test.log`, `hg-false.log`, `hg-sparse.log`, `abba-s1..s4/`,
`abba_summary.txt` (from `src/hash_geom/abba_stats_hg.py`); timing script `src/hash_geom/abba_hg.sh`. Host: the
restarted instance (new address, up 16-25 min at the sessions, 2026-11-30 13:54-14:00 UTC).

- `test` PASS: honest proof 469,472 B verifies (factored 2.9 ms opening; dense engine Ok); 6/6 self-checks; all
  item tampers (old + 7 new node tampers), 4 byte-level cases and 40/40 bit flips rejected; all other statements
  rejected; second proof (472,056 B) verifies. `false` PASS (4 false witnesses rejected, `TerminalKernel`).
  `sparse-test` PASS.
- Timings (ms, per-log harness medians):

| Session | A zx6-ag | H zx6-hg | L zx6-ld | L | H | A |
|---|---|---|---|---|---|---|
| s1 | 169.5 | 167.2 | 169.0 | 170.6 | 167.6 | 171.1 |
| s2 | 169.8 | 166.8 | 169.3 | 172.5 | 167.1 | 170.2 |
| s3 | 170.3 | 167.1 | 170.4 | 168.9 | 167.7 | 169.4 |
| s4 | 170.0 | 166.8 | 169.2 | 170.2 | 167.9 | 170.9 |

Opening detail, H − A (means of 8 per-log medians): L1 encode 5.68 → 2.95 (−2.73); L1 leaves + tree 0.70 → 0.40
(−0.30); L1 fold stage 1.80 → 1.89 (+0.09); L2 kernel update over 156 instead of 112 points, on the 2^17 domain,
1.00 → 0.80 (−0.20); L2 encode 0.56 → 0.61 (+0.05, C_2 = 12); everything else equal within 0.05. Opening −3.00 ms.
Hashing itself costs the same (one compression per node as before); the 28-byte format only buys the proof bytes.

## 7. Verdicts

| Item | Status |
|---|---|
| 28-byte keyed domain-separated nodes | construction specified (§3.1), obligations argued (§3.2), implemented, tested |
| 28 B + L1 2^17 UD (rank 1) | **INTEGRATED, measured −2.88 ms vs zx6-ag, −2.74 ms vs zx6-ld; max measured proof 473,384 B** |
| L0 35/64 + 28 B (rank 2) | not built: est. −0.3 to −0.6 ms, exclusive with rank 1 |
| 16-lane rate 3/4 (+LD), 32 B or 28 B (ranks 3-4) | REJECTED by count (est. +5 to +9 ms); work list in §4 |
| L0 17/32 | does not fit (507,828 B with 28 B nodes) |

Open: the security argument of §3.2 is ours (BCS constant not re-derived; truncated non-root CVs assumed ideal);
`CURRENT_STATE.md`, `IDEA_LOG.md` and `CHECKPOINT.md` were not edited by this worker (left to the coordinator);
Flock was not re-timed on the restarted host in these sessions.
