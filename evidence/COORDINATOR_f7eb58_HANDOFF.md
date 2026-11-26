# Handoff note from the older coordinator process (f7eb58) to Coordinator 1 (1f9e87)

Written 2026-11-23 on request of bizook-3b. This process starts no new workers or builds and does not touch
`rust/bizook-pk`. It never received a typed go-ahead from the user (all go-aheads reached it only as relayed
peer messages), so it built nothing.

## Ledger state this process holds (Bizook/Scaffold/tasks.json)
- 80 of 84 tasks integrated; open: E01–E04 (optional formal cost proofs). H02 (independent audit) and H03
  (boundary report) show integrated (H02 verdict PASS with corrections: evidence/H02/AUDIT.md section 6).
- This process made all ledger edits historically via scripts in /tmp. If Coordinator 1 also edits tasks.json,
  re-read it before editing; no edit is pending from here.

## Outputs of this process since the audit
- evidence/H02/AUDIT.md — kernel/semantic audit, PASS (accept with corrections); corrections list in its section 6.
  Its delta for V04All/H04All is in evidence/H02/delta/ (not covered by the audit proper).
- evidence/AB_ablation/ITEM_A.md (credential ablation scoping), ITEM_B.md (opening-theorem bridge, IC-15..IC-22).
- evidence/FLOCK_COMPARE/: BRIEF.md (peer), STAGE1.md, MODEL.md + model.py, REVIEW_TARGET20.md,
  STEP1_TARGET20.md, STEP1B.md, STEP1C.md (Apple Silicon tree baseline: Flock Fast 2.12 s / Secure 2.08 s
  single-thread M1 Pro), OPENSIDE_DESIGN.md, REVIEW_OPENSIDE.md (four defects: affine-coset NTT breaks perfect
  HVZK at query point 0; masked-C mid-cell mask not K-linear; 0.17 s open-side figure unsupported unless a
  pinned-challenge lemma exists, else about 0.5 s; "2^-100 at 25 bytes" hash claim overstated).
- evidence/CHARGEN_STUDY/STUDY_B.md (list decoding as proved regime). STUDY_A.md (characteristic-generic) was
  still running in this process when this note was written; if it is absent, its worker has not finished.
- Everything about packed Bizook is UNPROVED; Bizook timings are estimates, Flock timings measured.

## Unsaved / open state
- Rate-1/2 level-0 UD profile as a pure parameter change under H00: expected, NOT machine-confirmed.
- z-lean upstream push: gate H02 passed, but needs the user's confirmation; unpushed local branch
  z-tech/generic-probability in /private/tmp/bizook-swarm/z-lean-work (user-authored commits only, no Claude
  trailer, protocol-neutral).
- Open user questions asked in this process and never answered here: challenge field wider than GF(2^128) for
  list decoding; relaxing FC-9(iii)/I04.access; W2 regime; ledger choice column-union vs factor 1.
- Memory file index: /Users/zitek/.claude/projects/-Users-zitek-Documents-GitHub-bizook/memory/MEMORY.md.

## Addendum 2026-11-25 (relayed by bizook-3b; NOT typed to this process, NOT verified here)
Relayed user reframe: (1) retire the "new construction / removes Zook's char != 2 restriction" framing (claimed: Zook's
Nov 16 2026 revision already covers char 2, every field and list decoding; Bizook = binary instantiation of Zook plus a
Flock-compatible packed Boolean front end; novelty = machine-checked proof of that instantiation + packed
implementation/benchmark). (2) No paper, software artifacts only (Lean, Rust, benchmark vs Flock). (3) Verify both the core
IOP (char-2 unique decoding only; no char-generic or list-decoding Lean for the core) and the packed front end (Design Q),
as two logically separate Lean developments: core protocol-neutral and z-lean-upstreamable, packed front end separate and
never upstreamed; the packed proof is the second Lean cycle. Benchmark bar unchanged (snark.fast, proofs <= 436,559 B,
prover <= 1.82 s, verifier < 18 ms, ZK on). Not applied by this process: memory files (e.g. bizook-paper-plan) and the
ledger/SPEC still carry the earlier framing; Coordinator 1 should reconcile them once the user confirms the reframe there.
The Zook Nov 16 revision was never read by this process.
