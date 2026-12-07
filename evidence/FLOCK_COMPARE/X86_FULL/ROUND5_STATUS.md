# Round 5 status ledger (coordinator-owned; workers do not edit)

Incumbent: `~/zx6-comb` — final2 0.1602/0.1597 s vs Flock 0.143756/0.143525 s (same session). Fingerprints (T0, 15:54 UTC):
qe2e_p4 44a55778…, fixed proof vec.proof e916b0ca…, zx4 final-bin 46e9e35d…, Flock worker 2c3b92b7…. Server
ec2-35-159-231-99 (host key verified), container `bench`, lock `~/bench-run`. Server idle at T0.
Target: same-session Flock/1.5 ≈ 95.7 ms. Security status (unchanged): model 100.789 bits; AG equation certificate passed;
AG masking, C embedding, 28-byte nodes unproved; Lean does not cover the packed front end.

| Task | Owner | Depends on | Stage | Artifact | Outcome | Open obligation | Next action |
|---|---|---|---|---|---|---|---|
| T0 reconcile/isolation | coordinator | — | done | this file, SERVER_RULES.txt | incumbent zx6-comb fingerprinted; server idle; Round 5 copies from zx6-comb | — | — |
| T1 carry-save | worker A → A2 | — | done (rejected at Gate C, measured) | CARRY_SAVE.md ("Gate C completion (A2)"), src/carry_save/, logs/carry_save/gateC_A2/ | Gates A/B passed; Gate C measured stage screens (invalid-proof timing stubs, incumbent re-measured same session): main ZC -13.6, W' layer +31.9, post-ZC passes +12.3, commitment -16.2, opening -0.1, tail +1.0 est → net +15.2 ms; favourable corner -1.3 ms vs -5 ms bar | performance rejection only; all protocol obligations remain open/unproved | closed; T3/T5 carry-save extensions not needed |
| T2 checkpoint-GKR count | worker B | — | done (no-go) | GKR_COUNT.md, src/gkr_count/ (graph simulated vs BLAKE3) | 30 variants; all fit the byte cap (best G/ripple 491,240 B; ripple depth corrected to 67/110 layers); all fail time: best G/ripple ~198 ms (favourable estimate), 121-137 ms even with multi-point/input-link work zeroed; parity needs ~5 ps/row vs 16.1 ps cheapest measured | not a lower-bound theorem; partial re-commitment variant not counted; GKR ZK masking would be new | closed |
| T3 C-pass fusion | worker B | — | done (rejected, measured) | C_FUSION.md, src/c_fusion/, logs/c_fusion/, ~/zx7-cf | fixed proof byte-identical; test/false/sparse PASS; A/B/B/A: zx6-comb 0.1609/0.1606 vs zx7-cf 0.1609/0.1623 s (+0.5..+0.8 ms): round one -7.5 but canonical capture +2.2, R2 product +0.5, second z-fold accumulation +5.3 (compute-bound) | carry-save variant derived, not built (A not past Gate C; est. ≤ -2 ms) | closed unless carry-save survives |
| T4 AG masking proof | worker C; reviewed | M6 (inherited) | done (audit with gaps) | SEC_AG_MASK.md, SEC_REVIEW.md | AG-specific obligation proved conditional on M6 (M1-M4 confirmed by review); review gaps: M6 coin order must follow transcript order; simulator reorder for mu' before gamma; timed-mode input seed derived from prover key (qe2e_x86.rs:885) | HVZK UNRESOLVED: M6, compiled proof, fixes 1-3 | T10: separate input seed (os_seed) in adopted build |
| T5 C embedding proof | worker C; reviewed | inherited framework | done (audit with gaps) | SEC_C_EMBED.md, SEC_REVIEW.md | E1-E5 CONFIRMED by review; F3 is the AG paper's lemma B.4 (certificate checks numbers only); Stmt binds no public inputs, so the claim must be knowledge soundness or bind the instance | soundness >100 bits UNRESOLVED (RBR of packed system unproved); T3 section: verifier unchanged (fusion rejected for speed); T1 section moot (carry-save rejected) | extend when C_FUSION.md / CARRY_SAVE.md land |
| T6 28-byte nodes proof | worker C; reviewed | RBR soundness premise | done (audit with gaps) | SEC_MERKLE28.md, SEC_REVIEW.md | binding H2 CONFIRMED (ideal compression, 4q²/2^224); FS composition is a sketch; hiding term should be ~q/2^128 (rows in chaining value), position counter not needed | compiled ZK/FS programming proof unwritten | — |
| T7 affine-combiner ledger | worker D | — | done (study, negative) | AFFINE.md, src/affine/ | theorem maps (fold error ~2^-120..-123/round); zx6-comb has no fold grinding/OOD to remove; ledger 100.789→101.18 (model); freed-byte profiles best -0.79 ms only with zero fold overhead, realistically +0.5..+3.1 ms; per-half kernel mismatch needs our unreviewed repair; carry-save geometry gains nothing | follow-up candidate: query-grinding trade (est. -0.82 ms) → worker E | closed; trade queued |
| T8 trace-based link | worker D | full paper (Cloudflare-blocked; abstract only) | done (small opportunity) | TRACE_LINK.md, src/affine/link_micro.rs | removes no pass/claim/geometry; link costs 0.57 ms measured (stand-in field); ~0.45 ms reachable byte-identically (T9e) | full-paper recheck needs user-saved PDF ~/Desktop/2026-2770.pdf | T9e → worker E |
| T9a AG const-row specialization | worker E | — | done (rejected by count) | T9.md, src/t9/t9a_ag_const_rows.py | scalar oracle confirms linearity of B=1 rows; repacking across weight groups costs 8-15% more port-5 work; best layout saves <= 0.83 ms est. and adds ~385 shift/mask ops per block | — | closed |
| T9b persistent byte-planar A/B | worker E | — | done (rejected: count + timing stub) | T9.md, ~/zx7-t9b (invalid-proof stub) | R3-5 asm already reads words without transposes; skipping all input transposes saves ~0.9 ms in round one only; generator would pay the same transpose | — | closed |
| T9c Merkle parent allocations + hot subtrees | worker E | — | done (adopted, measured) | T9.md, src/t9/zx6-comb_to_zx7-t9c.patch | L0 commitment -0.85 ms (se 0.08, 4 sessions); roots identical (in-process rebuild check); fixed proof identical | — | in zx7-small |
| T9d Round4 reconciliation | coordinator | — | done | T9.md | every Round 4 item owned or closed with evidence | — | — |
| T9e frob_sum interleave (from T8) | worker E | — | done (interleave adopted; threading rejected) | T9.md, src/t9/zx6-comb_to_zx7-t9e.patch | link step 584 -> 365 us; tail -0.20 ms in all sessions; threads: no gain | — | in zx7-small |
| T7f query-grinding trade (from T7) | worker E | — | done (measured; parameter change) | T9.md, ~/zx7-grind, logs/t9/grind-s1..8 | -0.92 ms over 8 sessions (se 0.18); PoW 17/18/18/18, queries 324/158/115/112; proofs 472,516-479,112 B (model max 495,232); test/false/sparse PASS | modeled bits 100.562 (was 100.789): smaller margin, model only | optional variant in T10 |
| zx7-small (T9c + T9e) | worker E | — | measured | logs/t9/abba_small_summary.txt | -1.125 ms vs zx6-comb (4 A/B/B/A sessions, se 0.19, all negative); fixed proof identical e916b0ca…; test/false/sparse PASS | — | new implementation-only base for T11-T13 |
| T11 commitment per-byte efficiency against Flock's deep pass | worker F | zx7-small | PARTIAL WIN, per-byte goal not met: zx8-commit (pinned pool + sibling-paired pass 2) -1.64 ms vs zx7-small (5 A/B/B/A sessions, -0.65 to -2.15); salt-in-IV leaf (protocol change) no gain, not adopted | COMMIT_EFF.md; src/commit_eff/zx7-small_to_zx8-commit.patch | fixed proof identical; test/false/sparse-test PASS | proof identity | worker F |
| T12 thread-utilization audit (14.85 of 16 threads busy) | worker G | zx7-small | INTERRUPTED by server outage: five fixes give 159.25 -> 154.45 ms in ONE session (not the three A/B/B/A sessions required); three more fixes built, untimed; test/false not yet run on the last build | UTILIZATION.md (resume steps in section 6); src/util/zx7-small_to_zx8-util.patch | fixed proof identical after every step; sparse-test PASS | proof identity | worker G |
| T13 C-fusion revisit with fused two-point fold + timed-mode seed fix | worker H | zx7-small; C_FUSION.md; CARRY_SAVE.md A2 fold stub | CLOSED: seed fix done (adopt in T10); fusion REJECTED, no mechanism gains (C fold beside round two +0.1 to +0.5 ms; transposed tiles about +2 ms; 9-proof stage probes) | C_FUSION2.md; src/c_fusion2/job1-timed-seed.patch | fixed proof identical; test/false/sparse-test PASS | proof identity | worker H |
| T10 combine/final comparison | coordinator | winners | queued | logs/final3 | — | — | — |


T10 required fixes (independent of performance): timed-mode input seed must come from a separate OS draw, not the prover key (SEC_REVIEW item 1).

Coordinator note (after E's report): the Round 5 queue T0-T9 has outcomes; nothing reaches the target. Measured fact used for
T11-T13: zx6-comb spends 2.38 thread-seconds per proof at 0.160 s (cpu/wall 14.85 of 16, logs/final2), about the CPU time of
Flock's top entry at 0.1436 s if that is fully utilized (2.30 thread-s; Flock's utilization was 16 threads in the first x86
session, not re-measured today). The wall gap to Flock is therefore mostly idle threads plus ~3% more work. T11-T13 aim at
passing Flock (143.6 ms, needs -16.4 ms from zx6-comb), NOT at the 95.7 ms target, which no counted design reaches.

## Matched-harness baseline for the operative finish line (2026-11-30, measured)

Finish line since the user's decision of 2026-11-30: faster than top Flock, with zero knowledge, on this server.
First comparison where both provers run under the same timing code: Zook worker (`~/zx8-match` = `zx7-small` plus
`worker` / `verify-file` modes; fixed-input proof still byte-identical to `zx6-comb`) under a copy of Flock's harness
(fresh sandboxed worker per trial, cleared environment, one fixed-seed warm-up proof, seed on stdin, serial input
generation, external timer). One session, 5 warm-ups + 20 scored trials each, every proof verified.

| Run | P10 (s) | Median (s) | P90/P10 | Largest proof (B) |
|---|---|---|---|---|
| Zook matched, before | 0.163850 | 0.166177 | 1.0247 | 472,716 |
| Flock official `./benchmark.sh` | 0.142907 | 0.143311 | 1.0112 | 438,479 |
| Zook matched, after | 0.164561 | 0.166659 | 1.0347 | 472,172 |

Zook is 1.16x slower than Flock under the matched boundary; about 23 ms to close (not about 16 ms, as the in-process
numbers suggested). Where the extra goes (measured, `probe.sh`): serial input generation 2.56 ms (Flock pays the same in
its own number), prove 160 to 165 ms as the second proof of a process (in-process steady state 159 to 160), publish
0.2 ms, the rest harness-side. The sandbox itself costs nothing measurable (bare 162.6 to 164.8, sandboxed 160.3 to 163.4).
Smoke counts only: the ranked protocol is 20 warm-ups + 100 trials and has not been run for Zook.
Caveats unchanged: Flock's verifier recomputes inputs from the seed, Zook's statement does not bind inputs; HVZK and
>100-bit soundness are modeled, not proved. Sources `src/match/`, logs `logs/matched1/`.

Workers F (T11), G (T12), H (T13) stopped mid-task at the account usage limit (no deliverable written:
`COMMIT_EFF.md`, `UTILIZATION.md`, `C_FUSION2.md` absent). Server copies `~/zx8-commit`, `~/zx8-util`, `~/zx8-cf`
hold their partial work. No job is running on the server; the lock is free. To be resumed, not restarted.

T13 outcome (worker H, measured unless marked): the timed-mode input seed now comes from its own OS draw (fixed proof e916b0ca… unchanged, tests PASS, median 0.1603 s over 5). No C-fold change gains; a second block point costs at least about 4 ms (counted). Like for like, Zook's fold rate is about 1.3x below Flock's (45-48 against 57-61 MiB/ms), cause not established. Nothing here moves the 23 ms gap.

## T11, T12 outcomes and server outage (2026-11-30, late evening)

- T11 (worker F, measured): -1.64 ms from an implementation-only change. Zook's worker pool was never pinned in any earlier x86
  timing (`init_perf_thread_pool()` was called after the pool already existed). Pass 2 is 1.43x Flock's deep pass per MiB
  (was 1.47x); 1.13x of that is protocol geometry (a 12th layer, the salt block, twice the parents per byte). Hashing is 44%
  of pass 2 (leaf hashing 191 + parents 32 of 507 thread-ms).
- Correction from T11 (measured): Flock's stage marks under harness conditions (`RAYON_NUM_THREADS=16`, pinned pool) are
  seed + top pass 40.5, deep pass 37.6, lincheck 6.0, opening 7.3 ms (opening from one proof read), total 143.3. T2's
  "Flock opening 15.1 ms" was taken unpinned (175 ms mode) and is superseded. Zook's opening (24.0 ms) is therefore about
  17 ms above Flock's, the largest single stage difference; Zook's witness + commitment (63.5 ms) is about 15 ms below
  Flock's (78.1 ms).
- T12 (worker G, measured in one session only): 159.25 -> 154.45 ms, opening 24.0 -> 20.7 ms. Main cause: the opening ran
  on the main thread, outside the pool. Needs three A/B/B/A sessions and test/false on the final build before adoption.
- T11 and T12 touch different code (F: pass 2 and pool init; G: opening, tail, adapter); their sum is NOT measured.
- SERVER: the bench server stopped answering SSH during F's and G's last sessions (closed, refused, then timed out; still
  timing out at the coordinator's check). Nobody stopped or rebooted it. Unfetched logs remain on it: `~/ce/logs/`
  (q-s1, perf, abba-impl-s1..3, abba-salt-s1..3), `~/util/logs/` (var1..var4, f3-marks, f3-prof). All server work is
  blocked until the user confirms the instance state and address.

Preservation note (2026-12-01): because the server is unreachable, a full source snapshot of the build tree (the Flock
fork with Zook's hooks, 278 files, no build output) was copied from the session scratchpad to
`src/tree-snapshots/zx7-small-tree-20261130.tgz`. It was taken on 2026-11-30 18:31 when `~/zx8-match` was created from
`~/zx7-small`, before the worker-mode patch. Front-end sources of the later builds are in `src/commit_eff/zx8-commit/`,
`src/util/zx8-util/` and `src/match/`; patches are next to them. Nothing is committed to git.

## Round 6 (2026-12-02): design problems named by the lower-bound audit; local work only (server still unreachable)

User order of 2026-12-02: the open areas listed in `LOWER_BOUND_AUDIT.txt` section 3 are to be fixed or settled.
A second, non-Claude agent works in this repository (it wrote the audit and a section of CURRENT_STATE.md); files it
created are not edited here. SSH to the bench server timed out again at the start of this round; nothing below uses it.

| Task | Owner | Status | Artifact | Scope |
|---|---|---|---|---|
| T14 virtual-layer economics (audit priorities 1 and 2) | worker I | running | VIRTUAL_LAYERS.md, src/virtual_layers/ | does any uncommitted-product design beat commit-all by >= 10 ms on the measured cost model; five coordinator claims to confirm or refute; selective-commitment optimizer on the real graph |
| T15 product-check literature and leaderboard sweep | worker J | running | LANDSCAPE_DEC2.md | post-June-2026 techniques for the constraint check; SPIN (ePrint 2026/2317); snark.fast entries; read level recorded per source |
| T10-prep local merge of winners | worker K | running | src/t10/ | zx7-small + zx8-commit + zx8-util + timed-seed + matched-harness modes as one tree, compile-checked for x86-64; nothing measured |
| T12 completion, T10 measurement, matched ranked run | coordinator | BLOCKED (server) | UTILIZATION.md section 6, logs/final3 | unchanged from the previous section |

Coordinator corrections recorded this round: IDEA_LOG S5'' (Bolt + Canopy) was written without consulting entry 5 /
SPARSE_SKETCH.md and is closed as a time lead; the audit's two corrections to the S5' table (81 against about 84 raw
sampling bits; the 20.9 ms hashing-only screen is one ablation, not a floor) are accepted.

Round 6 status (2026-12-02, afternoon): all three workers stopped by the usage limit (resets 2026-12-05 12:00 Zurich).
- T15: checkpoints 1-2 in LANDSCAPE_DEC2.md (leaderboard, SPIN full text, Flock upstream, Mikros, BinarySpartan, Binius64);
  no verdict section yet.
- T10-prep: checkpoint 2 in src/t10/README.md; plain merge compile-checked; finding 2 (winners 1 and 2 exclude each other
  in pass 2) and finding 3 (T12 measured on an unpinned pool) need a coordinator decision; final tree not assembled.
- T14: nothing written to disk.

Target note (2026-12-03): the comparison target is no longer Flock `4e7f729f` at 143 ms (our server, Nov 30). The official
x86 leader is `50eb6413` (0.107885 s on the runner, Dec 2); `4e7f729f` is 0.114098 s there. All ratios against 143 ms are
stale; T10's final comparison must run the current leader (full SHA pinned) and `4e7f729f` as control in the same session.
See CURRENT_STATE.md, "Comparison target is stale".
