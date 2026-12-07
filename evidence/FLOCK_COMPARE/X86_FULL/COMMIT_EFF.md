# T11 — level-0 commitment per-byte efficiency against Flock's deep pass (Round 5, worker F)

Status (2026-11-30, checkpoint 2): **one small implementation-only win measured; the per-byte goal is NOT reached.**
`~/zx8-commit` (pinned pool + sibling-paired pass 2) is **-1.6 ms** against zx7-small (3 A/B/B/A sessions,
-0.65 / -2.15 / -2.0; L0 commitment -0.9 ms in every session), fixed-input proof byte-identical, test/false/sparse
PASS. The protocol change (salt in the leaf's initial chaining value, `~/zx8-salt`) is implemented and passes
its tests but **adds nothing measurable** on top (2 sessions). Zook's pass 2 is still about 1.43x Flock's deep
pass per codeword byte (was 1.47x). The server stopped answering SSH during the third salt session; see section 8.

Labels: **[M]** measured on the bench host (every heavy step under `~/bench-run`), **[C]** counted from source or
computed from measured numbers, **[E]** estimate.
Copies: `~/zx8-commit`, `~/zx8-salt` (both from `/work/zx7-small`). Mirrors `src/commit_eff/zx8-commit/`,
`src/commit_eff/zx8-salt/`; scripts `src/commit_eff/` (`ce_session.sh`, `ce_perf.sh`, `p2prof.py`,
`flock_marks.py`); logs `logs/commit_eff/<session>/`. Every arm is `Q_WARM=5 run.sh time 21` unless a table says 11.
`~/fcm` was not modified; Flock runs wrote only to `~/ce/gap`.

## 1. Zook pass 2, measured in situ

### 1.1 Split by sub-step [M] (`prof-s1`, `ZC_P2_PROF=1`, valid proofs, 2 logs x 21 proofs)

Per-thread TSC accounting inside the real prover. Pass-2 wall 31.7 ms with the accounting on, 31.2 ms without.
16 workers = 507 thread-ms.

| Sub-step | thread-ms | share | ms per worker |
|---|---|---|---|
| step 1: fused 4 layers on the 2 MiB block (reads DRAM) | 98.1 / 98.9 | 19.4% | 6.1 |
| step 2: fused 4 layers on 128 KiB | 70.1 / 70.5 | 13.8% | 4.4 |
| step 3: fused 4 layers on 8 KiB | 63.0 / 63.2 | 12.4% | 3.9 |
| leaf hashing (9 compressions per leaf) | 191.0 / 191.3 | 37.7% | 11.9 |
| of which the salt block (`asm-s1`) | 30.8 | 6.1% | 1.9 |
| hot-subtree parents (levels 1-12) | 31.8 / 32.0 | 6.3% | 2.0 |
| not in any sub-step (wall x 16 minus the above) | 51.7 / 53.2 | 10.3% | 3.3 |

- Transform 231 thread-ms, hashing 223 thread-ms: **hashing is 44% of pass 2**, above the 10-13 ms estimate.
- All 16 workers are alike (busy 28.3-28.6 ms each).
- Per operation [C]: 226.5 M butterflies -> 1.02 ns per butterfly-thread (step 1: 1.30, step 2: 0.93, step 3:
  0.835). Row blocks 17.2 ns per compression-thread; the salt block costs 26 ns per leaf, 1.5 compressions' worth
  (its 16-way kernel gathers and scatters the chaining values).
- **Correction to how these runs were labelled:** the per-worker lines of `prof-s1` and `split-prof1` say "worker i
  pinned to cpu i". That was false for those runs (1.3): the workers were not pinned.

### 1.2 Timing stubs [M] (`stub-s1`, pinned pool, rayon schedule, 11 proofs each; INVALID proofs, stage time only)

| `ZC_P2_MODE` | pass 2 |
|---|---|
| 0 real pass | 31.3 ms |
| 1 transform only (no hashing) | 18.2 |
| 2 hashing only (no butterflies; the hasher reads the rows from DRAM) | 20.9 |
| 3 first fused step only | 9.0 |
| 5 one load + store of every row in step 1's order, nothing else | 8.4 |
| 4 everything except the first fused step | 27.9 |

Step 1 alone runs at the memory floor of one read+write sweep (9.0 against 8.4 ms). Transform-only plus
hash-only is 39.1 ms; fusing them saves 7.8 ms, already taken.

### 1.3 Finding: Zook's worker pool was never pinned [M]

`qe2e_x86.rs` printed `rayon::current_num_threads()` before calling `init_perf_thread_pool()`. The print creates
rayon's default pool, so Flock's pinned two-threads-per-core pool (`topology_pool`) was never built
(`flock_core::ranked_pool_built()` = false, printed by the new `T11:` line). Every earlier Zook x86 timing ran on
unpinned workers. Fixed in zx8-commit by initialising first (`ZC_PIN=0` restores the old order).
Effect alone [M] (`pin-s1`): unpinned 159.3 / 158.5 ms, pinned 158.6 / 157.9 ms, zx7-small 159.3 / 157.8:
**inside the noise.** (Flock itself loses 22% unpinned, section 2.1; Zook does not.)

### 1.4 Hardware counters, pass-2 window only [M] (`logs/commit_eff/perf/`, on the server; see section 8)

`perf stat -a` started disabled; the prover enables and disables it around pass 2 through a control FIFO
(`zc::perfctl`, `ce_perf.sh`). Sums over 16 proofs, all 16 CPUs; 8 events on the counters, multiplexed
(48-88% coverage, perf-scaled). `cache-misses` and `stalls_l3_miss` read 0 on this VM (not available).
The control round-trips inflate the stage timer in these runs (42 ms), so use them for counts only.

| per proof | rayon schedule | sibling-paired, depth 4 |
|---|---|---|
| cycles (16 CPUs) | 1.514 G | 1.447 G |
| instructions | 1.659 G (IPC 1.10) | 1.653 G (IPC 1.14) |
| L1-dcache-load-misses | 20.5 M | 21.1 M |
| l2_rqsts.miss | 20.3 M (2.2 per codeword line) | 17.8 M (1.9 per line) |
| l2_rqsts.references | 68.6 M | 78.9 M |
| memory_activity.stalls_l2_miss | 159 M cycles (10.5% of cycles) | 96 M (6.7%) |

Per-CPU counts (`-A`) were not taken.

### 1.5 Existing tunables, each alone [M] (`env-s1`; A = zx7-small 158.8 / 159.6 ms)

| Setting | witness | L0 commitment | verdict |
|---|---|---|---|
| default (`ZC_P1_SB=6`, 2 MiB pass-2 blocks) | 33.0 / 32.9 | 31.2 / 31.1 | baseline |
| `ZC_P1_SB=7` (1 MiB blocks; schedule 1+1+1+4+4) | 37.6 / 37.2 | 38.0 / 38.1 | +11 ms, rejected |
| `ZC_P1_SB=5` (4 MiB blocks; 1+4+4+4) | 32.7 / 32.1 | 37.9 / 38.0 | +6.5 ms, rejected |
| `ZC_P2_PAR=0` (no sub-block sharing) | 32.8 / 33.7 | 32.6 / 32.3 | +1.3 ms, rejected |
| `ZC_P2_HINT=1` / `2` (prefetch in step 1) | | 31.8 / 32.1 | +0.6 / +0.9 ms, rejected |

`SB=7` is not a clean test of 1 MiB blocks: it adds three single-layer sweeps and doubles pass-1 staging. A
1 MiB variant with a fused three-layer first step was not built.

## 2. Flock's deep pass

### 2.1 Time under harness conditions [M] (`logs/commit_eff/flock/`)

T2's instrumented worker (`wtime.py`, `FLOCK_GAP_TIMING=1`) inherits the container environment, where
`RAYON_NUM_THREADS` is unset, so Flock builds an unpinned pool. With `RAYON_NUM_THREADS=16`, the one variable
the official harness sets besides TMPDIR (`benchmark-tools/harness/src/main.rs:158-160`), the same worker runs
at harness speed.

| Mode | proof | seed+top pass | **deep pass** | lincheck | opening |
|---|---|---|---|---|---|
| `RAYON_NUM_THREADS=16` (4 trials 142.8-145.9 ms; marks: 38 proofs) | 143.3 | 40.5 | **37.6** (min 37.2) | 6.0 | 7.3 (one proof read) |
| unset, T2's mode (174.9-178.1 ms) | 175.2 | 50.5 | 45.5 | 6.3 | 15-20 |

For the coordinator: T2-opening.md's "Flock opening 15.1 ms" was taken in the unpinned mode. In the pinned
mode the one proof I read shows 7.3 ms; `flock_marks.py` on `flock-pin16-w1.err` gives the median.

### 2.2 What it does, from source [C] (`additive_ntt_f128.rs`, `pcs/commit.rs`, `merkle_contiguous.rs`)

| | Flock deep pass | Zook pass 2 (zx7-small) |
|---|---|---|
| Unit | 2 MiB sub-group (2048 rows x 64 lanes), layers 9..19 | 2 MiB block (4096 rows x 32 lanes), layers 9..20 |
| Steps | fused-4 on 2 MiB; per 128 KiB block: fused-4, then 16 x fused-3 on 8 KiB | fused-4 on 2 MiB; fused-4 on 128 KiB; fused-4 on 8 KiB |
| Block vs L2 (2 MiB per core, shared by 2 threads) | one live sub-group per core | two live blocks per core |
| Threads | sibling-paired (`deep_split_pairs`): 8 producers, one pinned per core, run all butterflies; each hands finished 128-row blocks through a bounded ring (depth 8 = 1 MiB) to a hash worker pinned on its SMT sibling; a producer with a full ring hashes; idle workers take other rings' blocks; tail block stealing; runs inside the previous pass's broadcast | 16 rayon workers, each alternating butterflies and hashing on its own block |
| Prefetch | L1 hint for the next row group in the first sweep | none (hints measured slower, 1.5) |
| Leaf | 1024 B = one BLAKE3 chunk, 16 compressions, unkeyed, no salt | 512 B row + 16 B salt, 9 compressions, keyed |
| Leaf kernel | own AVX-512 assembly for contiguous fixed-size messages, 128 leaves per call; leaf CVs stay in transposed word planes and feed the first parent level directly | `blake3` crate `hash_many` over 16 row pointers, then a 16-way intrinsics compression for the salt block |
| Tree | leaf CVs not stored (level 1 is the first stored level); subtree parents per 2048-leaf sub-group, then 16 sub-groups 4 more levels | leaves stored (36 MiB); hot subtrees per 256 and per 4096 leaves (T9c) |
| Stores | regular, in place | regular, in place |

### 2.3 Per byte and per operation [C from M]

| | Zook pass 2 | Flock deep pass |
|---|---|---|
| Codeword | 576 MiB | 1024 MiB |
| Time | 31.2 ms (zx7-small); 30.3 ms (zx8-commit) | 37.6 ms |
| Per MiB | 54.2 us; 52.6 us | 36.8 us (**Zook 1.47x; 1.43x after this work**) |
| Layers | 12 | 11 |
| Butterflies | 226.5 M | 369 M (about 358 M after its zero-lane skip [E]) |
| Compressions | 10.62 M leaf + 1.18 M parents = 11.8 M | 16.78 M leaf + 1.05 M parents = 17.8 M |
| Compressions per KiB | 19.5 | 16.6 |

Flock does 1.58x the butterflies and 1.51x the compressions in 1.20x the time.

- 1.13x of the per-byte gap is **more work per byte** in Zook [C]: a 12th layer, the salt block, and twice the
  parents per byte (512 B rows). None of it is implementation; all of it is protocol geometry.
- The other 1.30x is **cost per operation**. Flock's total fits Zook's own best rates: 358 M butterflies at
  0.835 ns (Zook's step-3 rate) plus 17.8 M compressions at 17.2 ns (Zook's row-block rate) is 605 thread-ms
  = 37.8 ms on 16 threads, against 37.6 measured [C]. So Flock runs its whole deep pass at the rate Zook reaches
  only in its cache-resident sub-steps, with nothing idle. Zook's excess over those rates is about 42 thread-ms
  of step-1/step-2 slowdown, about 11 thread-ms of salt-block overhead, and the 52 thread-ms outside any
  sub-step: together about 6 ms of wall [C].
- Whether Flock's hash kernel is itself faster per compression was tested directly: it is not (3.2).

## 3. Variants, each measured alone

### 3.1 (a)+(b)+(d) Sibling-paired pass 2 (`zc::p2_split`): **adopted, -0.9 to -1.3 ms of pass 2** [M]

Flock's schedule ported: worker i < 8 (first SMT thread of core i) claims 2 MiB blocks and runs all three fused
steps; each finished 128 KiB sub-block goes through a bounded ring to worker i + 8 on the same core, which
hashes its 256 leaves and the hot subtrees. A producer with a full ring hashes the sub-block itself; a consumer
whose producer has finished takes other rings' sub-blocks. One 2 MiB block is live per L2. Same butterflies and
order; leaves and parents are written by index. Fixed-input proof byte-identical in every mode below [M].

The first sessions (`split-s1`, `split-prof1`) did **not** run this schedule: it needs the pinned pool, which did
not exist (1.3), and fell back silently. Their rows are the rayon schedule and are not evidence about the split.
Valid sessions, pinned pool (L0 commitment, ms):

| Arm | `pin-s1` (21) | `stub-s1` / `asm-s1` / `q-s1` (11) |
|---|---|---|
| rayon schedule, pinned | 31.4 / 31.3 | 31.2 / 31.6 / 31.7 / 31.3 |
| split, ring depth 8, consumer hashes only | 31.1 / 30.8 | |
| split, depth 8, consumer also runs step 3 (`HAND=2`) | 31.7 / 31.8 | |
| split, depth 1 | | 31.8 / 32.0 |
| split, depth 2 | | 30.8 / 30.5 |
| split, depth 3 | | 30.8 / 30.7 |
| **split, depth 4 (adopted default)** | | 30.1 / 30.3 / 30.3 / 30.4 / 30.0 |
| split, depth 6 | | 30.8 / 30.8 |
| split, depth 16 | | 30.8 |
| split, depth 4, steal whenever idle (`STEAL=2`) | | 31.0 / 31.4 |
| split, depth 4, adaptive step-3 handoff (`HAND=1`) | | 31.4 / 30.7 |
| split, depth 8, L1 prefetch hint in step 1 | | 31.3 |

Profile of the split (`stub-s1` arm 2, depth 8) [M]: step 1 falls 98 -> 75 thread-ms (the block has the L2 to
itself), step 3 rises 63 -> 101 and leaves 191 -> 204 (the sibling is now always busy), consumer wait 13,
time outside any sub-step 52 -> 19. Producers are busy 30.4 of 30.9 ms, consumers 29.2: **the producers are the
limit.** That is why less hashing does not shorten the pass (3.3).

### 3.2 (d) Flock's contiguous leaf kernel on Zook's rows (`ZC_LEAF_ASM=1`): **rejected, no gain** [M]

`flock_blake3_contiguous_512` (linked with flock-core) hashes the eight row blocks of 16 contiguous rows; the
salt block stays. Proof byte-identical. `asm-s1`: 31.1 / 31.5 against 31.2 / 31.6 (rayon); with the split
30.9 / 30.8 against 30.3 / 30.3. Leaf time 189.5 against 193.1 thread-ms. Left in the source, off.

### 3.3 (c) Salt in the leaf's initial chaining value (`~/zx8-salt`, PROTOCOL change): **implemented, tested, no gain** [M]

Encoding and security statement: section 5. Level-0 leaves take 8 compressions instead of 9, level 1-2 leaves
4 instead of 5. `test` PASS (69 rejections, including 8 new salt/row tampers, all rejected at the Merkle check
of their level), `false` PASS, `sparse-test` PASS; fixed-input proof 472,664 B (hash 37fb0ad8...; not comparable
to zx7-small's, the leaves differ). Timing, A zx7-small / B zx8-commit / C zx8-salt:

| Session | A total | B total | C total | A L0 | B L0 | C L0 |
|---|---|---|---|---|---|---|
| abba-salt-s1 | 159.7 / 157.9 | 157.7 / 157.0 | 157.4 / 156.5 | 31.2 / 31.2 | 30.2 / 30.4 | 30.5 / 30.3 |
| abba-salt-s2 | 158.8 / 158.5 | 156.0 / 157.4 | 156.9 / 157.2 | 31.1 / 31.4 | 30.2 / 30.4 | 30.5 / 30.4 |

C - B: total -0.4 and +0.35 ms, L0 +0.1 ms: **nothing.** Two causes, not separated: the pass is producer-bound
in the split (3.1), so a lighter consumer only waits more; and the new 16-way chunk hasher is written with
intrinsics and may cost more per compression than the `blake3` assembly it replaces (not profiled). Both arms
verified every proof. Session 3 was cut by the server (section 8). **Not recommended for adoption**: it is a
protocol change with a new security statement and no measured benefit.

Untested combination: salt-IV with the adaptive handoff (`HAND=1`), which would let the freed consumer take
step-3 work. With the old leaves `HAND=1` was 0.4 to 1.0 ms worse than the default, so the expected gain is small [E].

## 4. Integration: `~/zx8-commit` (implementation-only)

Changes against zx7-small (`src/commit_eff/zx7-small_to_zx8-commit.patch`; `zc.rs`, `qe2e_x86.rs`, and one
`SALT_IV`-guarded hunk in `pk/qverify_merkle.rs` that is inert here):
1. `init_perf_thread_pool()` before the first rayon use: the pinned pool exists (`ZC_PIN=0` to undo).
2. Pass 2 runs `zc::p2_split` (ring depth 4) when the pinned pool exists and pass 2 is three fused steps;
   otherwise the rayon schedule (`ZC_P2_SPLIT=0` to force it).
3. Off by default: `ZC_P2_PROF`, `ZC_P2_MODE` (invalid-proof stubs), `ZC_PERF_CTL`, `ZC_LEAF_ASM`; `SALT_IV = false`.

Checks [M]: `run.sh vector` byte-identical to zx7-small's (sha256 e916b0ca..., 471,896 B); `test`, `false`,
`sparse-test` PASS (`~/zx8-commit/logs/ce/`); binary sha256 3ddfa38d....

A/B/B/A against zx7-small, every proof verified, 0 failures [M]:

| Session | A total | B total | diff | A L0 | B L0 |
|---|---|---|---|---|---|
| abba-impl-s1 | 159.0 / 157.7 | 157.9 / 157.5 | -0.65 | 31.2 / 31.3 | 30.4 / 30.3 |
| abba-impl-s2 | 158.5 / 158.3 | 156.5 / 156.0 | -2.15 | 31.2 / 31.1 | 30.3 / 30.3 |
| abba-impl-s3 | 158.7 / 158.8 | 156.9 / 156.6 | -2.00 | 31.1 / 31.5 | 30.4 / 30.2 |
| abba-salt-s1 (A, B arms) | 159.7 / 157.9 | 157.7 / 157.0 | -1.45 | 31.2 / 31.2 | 30.2 / 30.4 |
| abba-salt-s2 (A, B arms) | 158.8 / 158.5 | 156.0 / 157.4 | -1.95 | 31.1 / 31.4 | 30.2 / 30.4 |

Mean of the five **-1.64 ms** (range -0.65 to -2.15); L0 commitment -0.9 ms in each. The total moves more than
the commitment stage; which other stage gains from pinning was not broken down. Proof sizes and verifier times
of these logs were not tabulated here (the logs have them).

## 5. The salt-IV leaf (only in `~/zx8-salt`; `zx8-commit_to_zx8-salt.patch`)

**Encoding.** With K the node key and `T28` as in SEC_MERKLE28 section 1:

    leaf(row, salt) = T28( BLAKE3 keyed non-root chunk CV of `row` under the key  K' = K xor (salt || 0^16) )

That is: `cv_0 = K'` (words 0..3 of K XOR the four little-endian salt words, words 4..7 of K unchanged);
block k = `row[64k, 64k+64)`, zero-padded, `len_k = min(64, |row| - 64k)`, counter 0, flags
`16 | (k = 0 ? 1) | (last ? 2)`; no ROOT. The salt is no longer message bytes. Parents, trees, multiproofs,
wire format and Fiat-Shamir absorption are unchanged. K itself changes:
`derive_key("zook x86 opening merkle nodes, 28-byte truncated keyed BLAKE3, salt in the leaf's initial chaining value, v2 2026-11-30", "")`,
and `profile_digest` hashes the new definition, so a proof cannot be checked under the other rule.
Specification: `zc::leaf28` (`Hasher::new_keyed(&K').update(row).finalize_non_root()`). Prover fast path
`zc::chunk16_salt_iv`, asserted equal to the specification once per process; verifier
`qverify_merkle::leaf_hashes_batched` (independent 4-lane code). Blocks per leaf: `O_0` 8 (was 9), `O_1`/`O_2`
4 (was 5), `O_3|G_a` 5 (272 B, unchanged), `W2|G2` 1 (unchanged).

**How SEC_MERKLE28's statement changes** (argued here, not reviewed):
- H1(a) injectivity: `(row, salt) -> (cv_0, blocks, lens, flags)` stays injective; `salt -> cv_0` is a bijection
  onto `{K xor (s || 0^16)}`.
- H2: unchanged bound `4 q^2 / 2^224`. The extractor's last step changes from "a block-0 query with `cv = K`" to
  "a block-0 query (flags 1|16) whose `cv` input x has `(x xor K)[16..32] = 0`; the salt is `(x xor K)[0..16]`".
  The verifier's own first query always has that form, so the top-down walk is as before.
- Domain separation: leaf-first, leaf-middle, leaf-final and parent compressions still differ in the flags word;
  no Fiat-Shamir, PoW, RNG or derive_key compression has KEYED_HASH without ROOT. A leaf-first `cv` now ranges
  over 2^128 values instead of one; coinciding with another keyed use needs that key to share K's upper 128 bits.
- H3 hiding: the uniform salt now sits in the first compression's input instead of the last one's. In the
  ideal-compression model the term is the same `q N / 2^128` (still no position in the leaf).
- New modelling reliance: A-IC is now used on first-block compressions with an attacker-influenced chaining
  value. BLAKE3's keyed mode is designed for a secret uniform key there; here 128 bits of it are public and
  prover-chosen. Inside A-IC this changes nothing; outside it, it is an extra assumption SEC_MERKLE28 did not need.

## 6. Verdict

| Item | Type | Outcome |
|---|---|---|
| Pinned pool (ordering fix) | impl-only | adopted in zx8-commit; alone inside the noise [M]; required by the split |
| Sibling-paired pass 2, ring depth 4 | impl-only | **adopted**; pass 2 -0.9 to -1.3 ms [M] |
| zx8-commit = both | impl-only | **-1.6 ms total** (5 sessions, all negative), proof byte-identical |
| 1 MiB / 4 MiB blocks via `ZC_P1_SB`, `ZC_P2_PAR=0`, prefetch hints | tunables | rejected [M] |
| Flock's contiguous leaf kernel | impl-only | rejected, no gain [M] |
| Salt in the initial chaining value | protocol | works, no gain [M]; not recommended |

The goal "as cheap per codeword byte as Flock's deep pass" is **not met**: 52.6 against 36.8 us per MiB.
1.13x of the remaining 1.43x is protocol geometry. Against the coordinator's current 23 ms gap this task
contributes 1.6 ms.

## 7. Not done

- Per-CPU hardware counters; counters for Flock's deep pass (it has no window hook and may not be modified).
- A fused three-layer first step on 1 MiB blocks (the clean test of item (a)).
- Not storing leaf CVs and feeding transposed CVs to the first parent level (Flock's tree layout); estimated
  about 2% of the hash work [E].
- Tail stealing of sub-blocks; running pass 2 inside the witness stage's parallel region.
- Profiling `chunk16_salt_iv` against `hash_many` per compression; salt-IV with `HAND=1`.
- Pass 1 (about 14 ms inside the witness stage) was not examined.
- Which stage besides the commitment gains from the pinned pool.

## 8. Server state at this checkpoint

During `abba-salt-s3` the SSH connection was closed by the remote host; the port then refused connections and,
several minutes later, timed out (the instance looks stopped or re-addressed). I did nothing that reboots or
stops the instance; cause unknown. No further server work was possible after that. Not yet fetched to the local repo when this
happened: `~/ce/logs/{q-s1, perf, abba-impl-s1..s3, abba-salt-s1..s3}` and `~/zx8-*/logs/ce/`; the numbers
above for those sessions are transcribed from the session output. `~/zx8-commit` and `~/zx8-salt` on the server
equal the local mirrors as last uploaded. If the lock was held when the host went away, `~/bench.lock` is an
flock and is released with the process.
