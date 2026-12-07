# X86_FULL checkpoint (work order X86_TASKS/CONTINUE_ALL.txt, started 2026-11-30 ~12:55 local)

## Where things are
- Server copy for this work: `~/zx6` (copied from `~/zx5`, which equals the `~/zx4` build; `/work/zx5` paths
  rewritten to `/work/zx6`). Candidate copies: `~/zx6-<name>`. Earlier dirs untouched.
- All server builds/tests/timings go through `~/bench-run <cmd>` (exclusive flock on `~/bench.lock`,
  log in `~/bench-lock.log`). Read-only greps may skip it.
- Local source mirror for reading (re-creatable): scratchpad `mirror/` =
  `ssh ... 'cd ~/zx6 && tar czf - --exclude=target tree/crates src' | tar xzf -`.
- Per-idea log: `IDEA_LOG.md` (this folder). Coverage checklist: `IDEA_LOG.md`, section "Checklist".

## Accepted baseline (same-session numbers must be re-measured each session)
- zx4/zx5 build: 0.1847 s (Nov 30, slow host state), proofs 472-478 KB, verifier 4.3 ms; fixed-input proof
  SHA-256 be7d5df7..., 475,712 B. Flock official: 0.143072 s, largest proof 439,023 B.
- Session target today: Flock/1.5 = 0.0954 s. Historical: ~0.0777 s (Nov 29 Flock 0.1166 s).

## Running jobs
None (2026-11-30, after the tower-packing gate). All tracks dispositioned; see IDEA_LOG.md.

## Current best build
- BEST `~/zx6-comb` (src/zx6-comb/): 0.1602/0.1597 s vs zx4 0.1852/0.1846 vs Flock 0.1438/0.1435 (logs/final2). Server: ec2-35-159-231-99.
- NEW BEST `~/zx6-hg` = zx6-ag + 28-byte nodes + L1 domain 2^17 (HASH_GEOM.md): 167.28 ms vs zx6-ag 170.15 ms (Nov 30, after host restart; server address now ec2-35-159-231-99).
- `~/zx6-ag` (AG skip + opening overlap + parallel kernel add + dummy-tail patch): final session 0.1701/0.1696 s vs zx4 0.1846/0.1843 s vs Flock 0.1427/0.1428 s (logs/final). Earlier: 0.1710 / 0.1715 s vs RS `~/zx6` 0.1823 / 0.1818 s (paired,
  Nov 30). Sources: src/zx6-ag/. Local working copy: scratchpad agsrc/ (paths /work/zx6-ag). flock-core edits in
  scratchpad mirror/tree/crates/flock-core/src/{lib.rs,zerocheck.rs} (pushed to ~/zx6-ag only).
- `~/zx6`: RS baseline + opening changes (ZC_L0_OVERLAP on, parallel kernel add; ZC_BAS_HALF off), fixed proof identical
  to zx4.

## Next executable steps
1. When LD_IMPL lands: if it wins and stays < 500,000 B, it becomes the best build; rerun the combined session.
2. Remaining open lead with a count: tower-basis witness packing (NTT_DOMAIN.md, IDEA_LOG entry 7), est. net 3-6 ms.
3. Host slowdown (H): the user explicitly authorized stop/start of the existing
   benchmark instance on November 30. Coordinate with the active worker and
   checkpoint/finish its jobs first; record the instance ID and restore connection
   using its current address after restart. Compare both unchanged Zook and Flock
   before/after. No stop/start was performed by the agent recording this permission.
