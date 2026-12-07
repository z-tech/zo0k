# DQ-tail: stop replicating the dummy quarter after the rounds 3-5 pass (2026-11-30)

Implements the "Pick" in [LATER_ROUNDS.md](LATER_ROUNDS.md), section 3, in a reduced scope. This is a same-protocol
change: the proof bytes stay the same. It was measured on the user's c7i.4xlarge in the `bench` container, with
16 threads. Every build, test and timing ran under `~/bench-run`. The server copy is `~/zx6-dq` (`/work/zx6-dq`),
cloned from `~/zx6`.

## Result
- **Zero-check stage: -1.25 ms.** "Rounds 3+ tail" fell from 16.64 to 15.39 ms (pooled medians, 66 proofs per arm,
  `FLOCK_ZC_TIMING=1`). The cut was 0.9 to 1.3 ms in each of the 6 same-session ZA/ZB pairs:
  - **n26** (rounds 3-5 pass, which no longer copies about 62 MB): 13.21 to 12.34 ms, **-0.87 ms**.
  - **n23** (level 1, which now skips the quarter): 2.67 to 2.28 ms, **-0.39 ms**.
- **End to end: about -0.5 to -1 ms (about 0.5%), at the noise floor.** In the one session where the host stayed in
  its fast state, the medians were A 0.1816 / 0.1813 s and B 0.1805 / 0.1808 s, about -0.8 ms. In the other two
  sessions the host switched between fast and slow states in the middle of a session. A slow arm runs with a
  zero-check of about 69 ms instead of about 45 ms and lasts the whole arm. Those arm medians differ by 20 ms in
  both directions, so they decide nothing.
- The adoption rule in the plan was a stage gain of at least 0.4 ms with end to end not worse. **The rule is met.**
  The switch now defaults **on** (`ZOOK_DQ_TAIL=0` turns it off).
- The result is below the plan's 0.5-1.5 ms estimate for the zero-check, at the low-to-middle end of it.

## Change
Scope compared with the plan: only the copy and level 1 are changed. Levels 2 and later still see full tables,
because level 1 materializes its outputs. Level 1's output is 8 times smaller than its input, so that copy is about
8 MB.

1. **`three_var.rs`**
   - The new `fold3_from_packed_and_round_pair_lookahead_casc_dq(..., dq: bool)` returns
     `Option<DqTail>`, and the old function becomes a wrapper with `dq = false`.
   - With `dq` set, the 62 MB replication loop (formerly lines 725-734) is skipped. The pass still computes the
     `hi_live + 1` chunks and reports `DqTail { live_a, live_b, rep_a, rep_b }`, the physical offsets in the
     A31/B7 layouts.
   - Also added: `dq_tail_enabled()` (env `ZOOK_DQ_TAIL`, const `DQ_TAIL_DEFAULT = true`), `dq_check_enabled()`
     (`ZOOK_DQ_CHECK`), and `DqTail::materialize`, which does the old copy for the fallback and for the oracle.
     See lines 417-466 and 807-824 in `src/dummy_tail/three_var.rs`.
2. **`multilinear.rs`**
   - The new `fold3_oct_plain_and_round_pair_lookahead_inplace_dq(..., dq)`; the old function is a wrapper.
   - Level 1 runs the live chunks plus the `span` quarter chunks that cover one period. At this shape that is
     **385 of 512 chunks**: rep 992/896 elements against a chunk of 15,872/14,336, so the rep is tiled 16 times into
     the first quarter chunk. It then copies those output pieces over the remaining 127 quarter chunks at the TL
     strides.
   - The sums are unchanged, because quarter chunks contribute zero (A = 0). The incumbent already relies on this
     in the rounds 3-5 pass.
   - If the geometry does not line up, the quarter is materialized and everything runs as before.
   - See lines 4689-4922 in `src/dummy_tail/multilinear.rs`.
3. **`zerocheck.rs`** (driver)
   - Requests DQ only when `tl` holds (the in-place level 1 is the next reader), which follows from `c3_r345`.
   - Passes `DqTail` from the pass to level 1 and asserts afterwards that it was consumed.
   - Prints `[zc-timing] dq-tail: ...`.
   - See lines 1206, 1322-1348, 1409 and 1511.

The false-witness path is not touched. It runs with `ZOOK_LIVE_QUARTERS = 4` and does not take the c3/r345 route
(its tail shows n24 levels), so `DqTail` is never produced there.

Files: `src/dummy_tail/{zerocheck.rs, multilinear.rs, three_var.rs}`.
- Patch: `src/dummy_tail/changes.patch` is `diff -ru` against the `~/zx6` originals, with paths
  `crates/flock-core/src/...`; apply with `patch -p1` from the tree root.
- `patch --dry-run` applies cleanly to the zx6-ag versions of the three files (session mirror).
- Timing script: `src/dummy_tail/ab.sh`. Parser: `src/dummy_tail/abparse.py`.

## Oracle and validation
**Scalar/small oracle: not feasible in the existing harness.**
- The quarter route is hard-gated to `m == 32` (`zook_live`).
- The in-place level-1 route needs `lo_size >= 16` and the AVX-512 octet kernel (`tl_route_ok`).
- Small shapes never take this code path, and a small-m variant would mean changing those gates.

**Full-size differential oracle used instead (`ZOOK_DQ_CHECK=1`).** Level 1 clones its input tables, materializes
the quarter exactly as the old pass did, and runs the unchanged full-table in-place level on the clone. It then
asserts:
- equal messages and lookahead (`(m1, m_inf, Round3Lookahead, TlPieces)`);
- equal output pieces for all 512 chunks.

It ran on random-seed proofs (`test`) and on the fixed vector, and it passed each time:
`[dq-check] level 1 OK: hi=512 chunk_in=15872/14336 rep=992/896 proc=385 span=1`.

Validation (logs in `logs/dummy_tail/` and `logs/dummy_tail/default-on/`):

| Check | DQ via env (`ZOOK_DQ_TAIL=1`) | Default-on build |
|---|---|---|
| `vector` vs `/work/zx4/final.proof` | `cmp` identical, sha256 `be7d5df7...a9`, 475,712 B | `cmp` identical |
| `vector` with DQ off (`ZOOK_DQ_TAIL=0`) | `cmp` identical | `cmp` identical (`dq-tail: None`) |
| `vector` + `ZOOK_DQ_CHECK=1` | identical, check OK | - |
| `test` (+ `ZOOK_DQ_CHECK=1`) | PASS (check OK x2) | PASS (check OK x2) |
| `false` | PASS (honest control uses DQ: Ok; 4 false witnesses rejected) | PASS |
| `sparse-test` | PASS | PASS |

In addition, every timed proof was verified: 3 x (84 + 44) proofs, all printing `verify Ok`.

## Timing
- Same session, alternating A1/B1/B2/A2.
- `Q_WARM=5 run.sh time 21`, with A = `/work/zx6` and B = `/work/zx6-dq` with `ZOOK_DQ_TAIL=1`.
- Then ZA1/ZB1/ZB2/ZA2 with `FLOCK_ZC_TIMING=1 Q_WARM=3 time 11`.
- Three back-to-back sessions, each holding the lock: `logs/dummy_tail/ab-124532`, `ab-124628` and `ab-124705`.
- Summary: `logs/dummy_tail/ab-summary.txt`.
- B ran with the env switch before the default was flipped. The default-on build differs from it only in that
  constant.

| Session | A1 | B1 | B2 | A2 | ZA1 r3+ | ZB1 r3+ | ZB2 r3+ | ZA2 r3+ |
|---|---|---|---|---|---|---|---|---|
| 124532 | 0.1909 | 0.2104* | 0.1893 | 0.2115* | 17.11 | 15.85 | 15.81 | 16.97 |
| 124628 | 0.2099* | 0.2105* | 0.1809 | 0.1818 | 16.59 | 15.35 | 15.27 | 16.61 |
| 124705 | 0.1816 | 0.1805 | 0.1808 | 0.1813 | 16.50 | 15.36 | 15.33 | 16.53 |

- Totals are median seconds for 21 proofs. r3+ is the median of "rounds 3+ tail" in ms for 11 proofs.
- `*` marks an arm that ran in the host's slow state (zero-check median about 69 ms against about 45 ms). That
  slow-state cause is unexplained; see T0-host.md.
- Pooled zero-check stage medians: n26 13.21 to 12.34 ms, n23 2.67 to 2.28 ms.

## Verdict
**Adopt; it is now the default (`ZOOK_DQ_TAIL=0` turns it off).** The change is exact and validated, and it saves a
consistent 1.25 ms of zero-check time. That is under 1% of the proof, so it does not change the conclusion in
LATER_ROUNDS.md: the 0.0954 s target cannot be reached through these phases.

Possible follow-on, unmeasured: extend the skip to levels 2 and later (the plan's full design). The plan's own
count puts the remaining quarter work below 0.15 ms, because levels 2 and later total about 0.6 ms.
