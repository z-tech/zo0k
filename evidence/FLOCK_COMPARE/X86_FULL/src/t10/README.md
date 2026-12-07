# T10-prep: local merge of the Round 5 winners (worker K)

**CHECKPOINT 2, not final** (2026-12-02, 13:20 local; checkpoint 1 was 13:11). Nothing here is measured; nothing was run (no server, no benchmark).
The final README replaces this file.

## Where the work is

Scratch area (not durable, a reboot can clear it):
`/private/tmp/claude-502/-Users-zitek-Documents-GitHub-bizook/2fcb904c-07cf-4126-a8e2-67b782b35c82/scratchpad/t10` (W below).

- `W/base/` extracted tarball (sha256 36fd4fbc... verified), untouched.
- `W/in/` read-only copies of the inputs. `W/zx7-small/` base in the server layout (`src/` + `tree/`).
- `W/steps/` trial applications and three-way merges. `W/tools/` two small check scripts.
- `W/zx9-comb/` not created yet.

## Finding 1: the tarball holds only the Flock-fork tree

`zx7-small-tree-20261130.tgz` has `crates/flock-core`, `crates/flock-prover`, `Cargo.toml`, `.cargo/config.toml`,
`benchmark.sh` (249 files). It has **no** `zc.rs`, `zfront.rs` or `pk/`. Those are the front-end sources of
`/work/zx7-small/src`, which the example `crates/flock-prover/examples/qe2e_p4.rs` pulls in by absolute path
(`include!("/work/zx7-small/src/zfront.rs")`, `#[path = "/work/zx7-small/src/zc.rs"]`, ...).

The front-end base used here is the mirror `src/t9/zx7-small/`. It is the right base, checked four ways:

1. its `qe2e_x86.rs` is byte-identical to the tarball's `examples/qe2e_p4.rs` (sha256 f25842bd...);
2. mirror + `zx7-small_to_zx8-commit.patch` = `src/commit_eff/zx8-commit/` exactly (after `/work/zx8-commit` -> `/work/zx7-small`);
3. mirror + `zx7-small_to_zx8-util.patch` = `src/util/zx8-util/` exactly (same normalisation);
4. mirror + `job1-timed-seed.patch`, named `/work/zx8-cf`, has sha256 21f7a979..., the value C_FUSION2.md records.

Also: tarball `flock-core/src/{lib.rs,gaptime.rs}` = `src/util/flock-core-base/`, and base + `flock-core_zook_util.patch`
= `src/util/flock-core/` exactly.

## Patches, each alone on the base

| Patch | Result |
|---|---|
| `commit_eff/zx7-small_to_zx8-commit.patch` (3 files, 19 hunks) | applies cleanly |
| `util/zx7-small_to_zx8-util.patch` (8 files, 51 hunks) | applies cleanly |
| `util/flock-core_zook_util.patch` (2 files) | applies cleanly |
| `c_fusion2/job1-timed-seed.patch` (1 hunk) | applies cleanly |
| `zx8-commit_to_zx8-salt.patch`, `experiments-cdefer-tiles-vs-zx7-small.patch` | not applied (as ordered) |

## Patches in sequence

Files touched by more than one input: `qe2e_x86.rs` (commit, util, seed, matched harness) and `zc.rs` (commit, util).

`patch` is **not safe** for these: on top of the commit patch, the util patch reports 1 failed hunk of 10 in
`qe2e_x86.rs`, and four more hunks "succeed" with fuzz at offsets of 1 and 5 lines where the true shift is about 41 lines
(wrong place). So these two files are merged three-way (`git merge-file --diff3`, base = zx7-small) and every result is
checked: the lines added and removed against the base must equal the parents' lines exactly (`W/tools/delta_check.py`).

## Manual resolutions so far

1. `qe2e_x86.rs`, `prove_source_inner` (the body of `prove_source` after winner 2's split), two places: after
   `tm.wit = ...` and after `tm.commit = ...` both winners inserted one diagnostic line at the same point
   (winner 1 `crate::zc::perfctl::window("wit"|"commit", false)`, winner 2 `crate::zc::um(...)`). Both kept, the mark
   first, then the perf window close. Reason: both are no-ops unless `ZC_UTIL` or `ZC_PERF_CTL` is set; the mark is the
   cheaper one, so it stays next to the stage timer. Delta check of the commit + util merge: exact (+90 / -5 lines).

## Finding 2 (decision needed, not resolved yet): winners 1 and 2 exclude each other in pass 2

- Winner 1's `zc::p2_split` returns false, and pass 2 falls back to the rayon schedule, when
  `rayon::current_thread_index().is_some()`, that is when the caller is a pool worker.
- Winner 2 runs the whole prover on a pool worker by default (`ZC_ON_WORKER`, `prove_source` -> `flock_core::in_pool`).
- So in a plain merge with default switches the sibling-paired pass 2 never runs, in any mode, and nothing reports it
  (the `T11:` line prints the switch, not whether the schedule ran). This is the silent fallback COMMIT_EFF.md 3.1 describes.
- Flock's own code has the matching convention (`flock_core::set_pool_owner` / `owns_whole_pool`: a worker that runs a
  whole prove at the top of its stack may start the whole-pool broadcast).
- Options: (a) plain merge, split off by default; (b) `ZC_ON_WORKER=0`; (c) a small switch that lets the split start from
  the worker that runs the prover. Not decided; the final README states what the tree does and why.

## Finding 3: T12's numbers were taken on an unpinned pool

`zx8-util` keeps zx7-small's `main` (thread-count print before `init_perf_thread_pool()`), so its pool was the unpinned
default pool (COMMIT_EFF.md 1.3). In the merged tree winner 1 pins the pool. T12's -4.8 ms therefore was not measured in
the configuration the merged tree runs.

## Checkpoint 2 (13:20 local): plain merge done and compile-checked

- `qe2e_x86.rs`: seed fix and matched-harness modes merged three-way with no further conflict. `main` is touched by
  winner 1 and by the harness; the automatic result was read: `set_default_env()` first, then winner 1's early
  `init_perf_thread_pool()` (`ZC_PIN`), then the thread-count print. That order is the one both need.
- `zc.rs`: commit + util merged three-way, no conflict (+383 / -5 lines, delta check exact).
- Position check for both files: taking any inputs back out of the merged file returns the remaining parent byte for
  byte (`qe2e_x86.rs`: all four parents; `zc.rs`: both).
- Single-parent files copied from their winner: `pk/qverify_merkle.rs` (winner 1); `pk/qopen_code.rs`,
  `pk/qopen_fold.rs`, `pk/qopen_leaf.rs`, `pk/qopen_prover.rs`, `qe2e_fe_x86.rs`, `zfront.rs`, flock-core `lib.rs`
  and `gaptime.rs` (winner 2).
- Plain merge tree: `W/steps/plain/` (finding 2 not yet addressed in it).
- Compile check of the plain merge: **passes** (`cargo check --offline --target x86_64-unknown-linux-gnu -p flock-prover
  --example qe2e_p4`, nightly 1.100.0). Warning counts equal the base's: flock-core 40, flock-prover lib 23, example 4.
  Three things had to be arranged in a check-only copy (`W/tools/mkcheck.sh`, `W/tools/check.sh`):
  1. workspace members cut to `crates/flock-core`, `crates/flock-prover` (the tarball has no `benchmark-tools/`);
  2. `RUSTFLAGS=-C target-cpu=sapphirerapids` in place of the config's `native` (on this Mac rustc answers
     "'apple-m1' is not a recognized processor for this target" and falls back to plain x86-64, which is not the server's
     feature set);
  3. `/work/zx7-small/src` rewritten to the copy's path, and Apple clang named as the C compiler for the dependency
     build scripts (blake3, sha2-asm want `x86_64-linux-gnu-gcc`; the objects are never linked).
  No lock file is in the tarball; the check resolved blake3 1.8.7, rayon 1.12.0 / rayon-core 1.13.0, sha2 0.10.9 from
  the local cache. The server's versions are not known here.

## Remaining steps

1. Settle finding 2 (pass-2 schedule under the on-worker prover).
2. Add the harness crate and the four scripts; assemble `W/zx9-comb/` with `/work/zx9-comb` names.
3. Re-run the compile check on the final tree; compare warnings with the base one by one.
4. Write `zx7-small_to_zx9-comb.patch`, `SHA256SUMS`, the final README (knobs, defaults, server checklist).
