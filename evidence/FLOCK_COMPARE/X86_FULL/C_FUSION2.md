# T13 C-fusion revisit, fold efficiency, timed-mode seed fix (Round 5, worker H)

Status: **CLOSED.** Job 1 done and verified (patch ready for T10). Job 2: A2's fold stub does not apply (geometry artifact); three
changed mechanisms were built with byte-identical proofs and measured as stage probes; none gains, so no fusion was rebuilt
and no A/B/B/A adoption sessions were run. zx7-small stays the base. No end-to-end gain is claimed.
Labels: [M] measured on the bench host, [C] counted / checked by execution or source reading, [E] estimate.
Copy: `~/zx8-cf` (from `/work/zx7-small`). Sources `src/c_fusion2/`, logs `logs/c_fusion2/`.

## 1. Job 1: timed-mode input seed (DONE)

Patch against zx7-small: [src/c_fusion2/job1-timed-seed.patch](src/c_fusion2/job1-timed-seed.patch) (one hunk, `qe2e_x86.rs`
`time_e2e`): `in_seed` is now `u64::from_le_bytes(os_seed()[..8])`, a separate `/dev/urandom` draw taken before the timed span,
instead of `u64(seed[..8]) ^ 0x5EED.. ^ run` (SEC_REVIEW finding 1). No other mode reads it.

Checks on the built copy [M/C] (`logs/c_fusion2/job1/`, script `src/c_fusion2/job1.sh`, all under `~/bench-run`):
- `run.sh vector`: byte-identical to `/work/zx7-small/vec.proof` (sha256 e916b0ca89d6…cd75).
- `test`, `false`, `sparse-test`: PASS (all tamperings, other statements and four false witnesses rejected).
- `Q_WARM=5 time 5`: median 0.1603 s (0.1576-0.1635), 0 disturbed, `all proofs verified, all self-checks true: true`.
- Binary sha256 44fca0df… (zx7-small 1e252ec8…); `qe2e_x86.rs` sha256 21f7a979….
Overlap: one line region in `time_e2e`; worker G may touch `qe2e_x86.rs` elsewhere (scheduling). No performance effect
(outside the timed span).

## 2. Reconciliation of T3 (+5.3 ms) and A2's stub ("+2.2 ms") [C, from A2's source and log]

A2's numbers come from `cs-screen` (`src/carry_save/zx7-cs/qe2e_x86.rs` lines 1035-1060, `logs/carry_save/screen5.log`):
unfused calls of the incumbent kernel `partial_fold_packed_z_block_major_padded` on random data, one call = 2^30 bits:

| stub case | calls | ms [M, A2] |
|---|---:|---:|
| incumbent z-fold, 3 x 2^30 bits, one point | 3 | 7.71 |
| carry-save z, 2 x 2^30 bits, one point | 2 | 5.02 |
| carry-save z, 2 x 2^30 bits, two points | 4 | 9.85 |
| one 2^30-bit fold | 1 | 2.45 |

- The quantity is the right kind: each call is a per-slot fold at a block point, the same object T3's r-fold produces
  (the 64 banks follow from it in microseconds by `cf_banks_from_folds`, cell-pin structure included).
- The count is not: "9.85 against 7.7" compares FOUR calls on the carry-save witness (2/3 of the bits, two sub-blocks)
  with THREE calls on the incumbent's three sub-instances. "+2.2 ms" is one extra call, i.e. a geometry artifact of the
  rejected carry-save layout. On the incumbent layout a second point is three more calls: 3 x 2.45 = +7.35 ms unfused by
  A2's own per-call figure; T3's fused +5.3 ms [M] is already 28% below that.
- Floor [C + M from AG_KERNEL.md]: the fold applies 16 `vgf2p8affineqb` zmm per 64 input bytes per point; 3 x 2^16 blocks x
  241 words = 5.92 M vectors, 94.8 M affines per point. Measured throughput of that instruction on this host is 1 per cycle
  per core (single port), 8 cores: 3.9-4.4 ms per extra point at 2.7-3.0 GHz. T3's +5.3 ms is at about 77-85% of that bound.
  **A correct fused second point at +3 ms or less does not exist with this kernel on this host.**

Verdict for the "faster fold" premise: does not apply (stub artifact). Remaining levers tested in section 4.

## 3. Per-byte comparison with Flock (preliminary, from existing logs; to be completed)

- Flock's witness is 512 MiB nominal, but its folds read only the 11,313 root columns per block (z-elision / root tiles):
  2^18 x 177 words = 354 MiB. Zook's z is 384 MiB nominal with 241 useful words per block: 361 MiB. Zook's packing has no
  linearly dependent columns left to elide, so the folded bit counts are equal within 2% [C].
- Per folded MiB: Flock C closure 5.8 ms (when it ends first; in other runs of the same log it ends at about 12 ms with the
  AB arm) and lincheck 6.2 ms, instrumented worker [M, X86_TASKS/logs/t2-flock-w1.err]: 57-61 MiB/ms. Zook 7.5-8.0 ms:
  45-48 MiB/ms. The real gap is about 1.3x, not 1.7x.
- Remaining difference [C, source]: Flock's folds read sequential pre-transposed root tiles written by its witness generator
  (`RootTileCache`, z itself elided) and its C arm runs on SMT siblings of the AB arm; Zook gathers 8 strided block rows per
  stripe from block-major z, and its round-one arms (AG kernel and C fold) are both GFNI-bound on the same port.

- Tested directly in section 4: giving Zook's z-fold sequential pre-transposed tiles saves 0.6 ms of 8.0 ms; the gather is
  not what separates the two. What Flock's fold does beyond that (its word-major tile fold and seed regenerators in
  `root_tile_cache.rs`, and whether its 5.8 ms survives outside the instrumented mode) was not measured here. **The cause
  of the remaining 1.3x is not established.**

| fold (same kernel family) | folded MiB | ms [M] | MiB/ms |
|---|---:|---:|---:|
| Flock C closure, instrumented worker (best mode; other runs about 12 ms) | 354 | 5.8 | 61 |
| Flock lincheck (fold + reconstruct + sumcheck), instrumented | 354 | 6.2 | 57 |
| Zook identity-C fold beside the AG arm (round one 27.1 vs AG alone 19.6) | 361 | 7.5 | 48 |
| Zook z-fold, gather from block-major z (before) | 361 | 8.0 | 45 |
| Zook z-fold from captured tiles (after, `ZC_TILES=1`) | 361 | 7.4-7.5 | 48-49 |
| Zook z-fold from tiles, 32 stripes per plane visit (`ZC_TILE_QUAD=1`) | 361 | 8.0 | 45 |

## 4. Changed mechanisms built and measured in `~/zx8-cf` [M]

All three are prover-only, default off, and leave the fixed-input proof byte-identical to zx7-small's (sha256 e916b0ca…)
with the switch on and off [C]. `test` PASS with `ZC_CDEFER=1` and with `ZC_TILES=1`; `test`, `false`, `sparse-test` PASS
on the final binary with defaults (`logs/c_fusion2/final/`, binary sha256 b51529f5…). Stage probes: same binary, order
off/on/on/off, `FLOCK_ZC_TIMING=1 Q_WARM=3 time 9`, medians, every proof verified. These are 9-proof stage probes, not
adoption A/B/B/A sessions.

| mechanism | round one | round two | z-fold | zero-check stage | total (two logs each) |
|---|---:|---:|---:|---:|---:|
| baseline (switches off) | 26.9-27.3 | 16.1 | 7.9-8.1 | 58.5-59.2 | 158.3-161.0 |
| X1 `ZC_CDEFER=1`: identity-C fold joined beside round two's sweep | 19.5-19.6 | 23.7 | 8.0-8.1 | 59.0-59.3 | 160.1-161.0 |
| X1 + `ZC_CDEFER_POOL=1`: fold on Flock's pinned 9-thread SMT half-pool | 19.7-19.8 | 23.9 | 7.9-8.0 | 59.6-59.7 | 160.9-161.2 |
| X2 `ZC_TILES=1`: C fold stores its transposed tiles, z-fold reads them | 29.7 | 16.1 | 7.4-7.5 | 61.5-61.8 | 161.0-162.0 |
| X3 X2 + `ZC_TILE_QUAD=1` | 29.8 | 16.1 | 8.0 | 61.5-61.7 | 161.2-161.3 |

- **X1** (logs `x1/`, `x1pool/`): round one -7.4 ms, round two +7.6 to +7.8 ms. The fold's cost moves with it one for one,
  on the shared pool and on pinned sibling threads alike: there is no spare port capacity beside round two's sweep.
  No G(0) inference and no narrow capture are needed in this form (the fold's own capture arrives before the first
  round-two message is formed; canonical deltas are added after the join, they are linear in the rows). Net +0.1 to +0.5 ms.
- **X2** (`x2/`): 372 MiB of streaming stores from the C arm cost +2.6 ms in round one; the tile-fed z-fold saves 0.6 ms.
  Check mode `ZC_TILES=2`: tile fold equals the gather fold. Net about +2 ms.
- **X3** (`x3/`): fewer plane loads/stores per input byte does not help (8.0 ms): the accumulate is not bound by plane traffic.
- Reading across T3, X1, X2, X3: the two folds cost what their GFNI accumulate costs (about 5.3 ms per point when fused,
  T3) wherever they run; only the second gather pass is removable (about 2.2-2.5 ms, T3), and T3's fusion spends that on
  the canonical-row capture (+2.2) and G(0) (+0.5).

## 5. Verdict

- Job 2 as posed: **closed, faster fold does not apply.** A2's "+2.2 ms second point" is 4 calls on a 2/3-size witness against
  3 calls; on the incumbent's layout the same kernel gives +7.35 ms unfused, +5.3 ms fused (T3).
- Fold efficiency: no port of Flock's paths was found that pays on Zook's layout. Root elision has nothing to elide; tiles
  save 0.6 ms per fold and cost 2.6 ms to write from the fold (a generator-born tile stream would add 361 MiB of writes for
  at most 2 x 0.6 ms [E]); SMT placement beside round two gives nothing.
- Not built: T3's fusion with a cheaper canonical-row capture. Arithmetic from T3's measured terms: -7.5 + capture + 0.5
  + 5.3; a capture of 0.6-0.9 ms [E, 17 of 241 words with proper prefetch] would give about -0.8 to -1.1 ms [E]. It needs
  T3's round-two kernel change re-applied to zx7-small; expected gain is under 1% and near the A/B noise floor.
- Nothing here moves the 23 ms gap to Flock under the matched harness.

## 6. Patches against zx7-small, overlaps, reproduction

- **Adopt:** `src/c_fusion2/job1-timed-seed.patch` (`qe2e_x86.rs` only).
- **Evidence only, not for adoption:** `src/c_fusion2/experiments-cdefer-tiles-vs-zx7-small.patch` (`zfront.rs`; flock-core
  `lib.rs`, `zerocheck.rs`, `zerocheck/multilinear.rs`, `lincheck.rs`; all switches default off). Overlap with F: none
  (`zc.rs` untouched). Overlap with G: `zfront.rs` front-end scheduling, if G edits `front_stacked`.
- Reproduce on the host, each under `~/bench-run docker exec bench bash -lc`: `/work/zx8-cf/job1.sh`, `x1.sh`, `x1pool.sh`,
  `x2.sh`, `x3.sh` (copies in `src/c_fusion2/`). Server copy `~/zx8-cf` holds Job 1 plus the default-off experiments.
