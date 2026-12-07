# Brainstorm summary: shortening the Zook Lean proof through z-lean as a library (2026-12-04)

Session 16:57–22:49 CET (closed early at the user's request). Detail: FINDINGS.md (ranked findings, full schema), FINDINGS_WORKING.md
(evidence W01–W59), LITERATURE.md (308 indexed sources), LIBRARY_SKETCH.md (module layout, client
interface, upstream bundle), LOG.md (checkpoints), proto/ (compiled prototypes, README_E2E.md).
[M] = measured in this session; [A] = measured by a sub-agent from source; [E] = estimate.

## Top 10

| Rank | ID | Technique | Measured | Estimated |
|---:|---|---|---|---|
| 1 | F01 | Protocol as data: z-lean Stages + pilot IOP compiler; completeness composed through `seq`/`foreach` (`Steps`), FinalLaw by `rfl`, HVZK of `seq` and `foreach` blocks from per-row laws | Generic layer ≈760–780 lines (two counters; ≈885–899 with the HVZK-composition modules); clients: sumcheck 146+148 code lines (376 physical; +20 for CMvPolynomial) on top of the library layer, against ≈6,460 physical lines of z-lean's symbolic sumcheck proofs (computable Src not in scope); Zook-shaped rehearsal 104; variable-n fold 88; composite HVZK client MaskedSeq 97; all 33 prototypes and 6 pilots rebuilt from source at 22:39, standard axioms, no sorry | ≈1,500 lines a next client does not write; Zook's own saving unmeasured; refinement adapter 150–250 |
| 2 | F06 | Code layer: one CodeView, ArkLib bridge, retire unused z-lean LinearCodes | 539 adapter lines, 6,530 z-lean code lines with no client [A] | −750 to −900 |
| 3 | F05 | One probability carrier plus exact-law / affine-certificate pack | AffineCertificate prototype 96 [A]; SpotCheck switch law reused by a non-Zook client for +16 lines (W53) | ≈200 next-client lines |
| 4 | F03 | Reachability-gated dead-code removal plus CI gate | 4,300 dead code lines at 16:31; ≈960 of them already gone from the working tree by 22:24 (concurrent session; W55) | — |
| 5 | F07 | Challenge-file audit pipeline | audit surface 662 constants / 1,550 lines | — |
| 6 | F04 | Layouts as Equivs, not ℕ div/mod | R07 pairing 197 → 51 lines; the pad side landed concurrently in pin 86d6eb21 (CoordinateSplit) | ≈150 next-client lines |
| 7 | F02 | Verifier as one read expression; query rounds | 247 live read-set congruence lines; query-round verifiers with 1 and t gathered reads get FinalLaw by `rfl` (SpotIOP 115, SpotMany 110, SpotManyTight 126) | Zook saving ≈0–120 until the F01 port |
| 8 | F09 | Domain tactics (`idx`, grind layer, char-2 pack) | step_gamma 50 → 41; char-2 lemmas 11 → 3, 6 → 4, 3 → 1; automation ceiling 21% | 80–150 |
| 9 | F08 | Bad-event RBR layer: ArkLib bridge or port; namespace OracleSpec | co-import works; RandomOracle clashes with VCVio | ≈300 |
| 10 | F10 | Supersede Rev2: derive targets and ledgers from the schedule | 260 of 1,309 TargetsRev2 lines reached by the public theorems | Rev2 scaffolding −1,000+ |

## State of the work

- Nothing committed, pushed or published by this session; no edit to Zook or z-lean source.
- Update 23:19: the stage bundle is pushed to z-lean branch `z-tech/zook-proof-composition`
  (390b60e, 20149f3; the single branch for the VC and composition stack; worktree /private/tmp/zlean-stage-bundle). Held back: LoopLaw,
  LoopSplit, CastEnd, Reject (no client).
- Deliverables: planning/reusable-lean/brainstorm/ (untracked, bizook branch experiments-nov-2026).
- Prototypes: session scratch plus brainstorm/proto/ (byte-identical, 37 files, checked 22:45). Pilots:
  planning/reusable-lean/pilot/ (untracked).
- z-lean: local package checkout c5f0499. The manifest names 86d6eb21, moved by a concurrent
  session; c10fa0e4 and 86d6eb21 are on GitHub z-tech/z-lean, not checked out locally. ../z-lean is
  on z-tech/iop-knowledge at 7e64c7d; this session did not touch it.
- Earlier in the session `lake env` synced .lake/packages/sumcheck to the manifest of that time.
- Graphiti group zurkon: 45 episodes queued (also in graphiti_episodes.jsonl); ingestion confirmed
  by search for batches 3, 6, 7, 8 (W55), 12 and 15 (22:34–22:40).

## Decisions for the user

1. Upstream the stage bundle (≈760–780 lines, ≈885–899 with HVZK composition; LIBRARY_SKETCH) to z-lean as IOPKnowledge.Stage, with
   the example clients.
2. F22: re-base z-lean's SumcheckProtocol proofs on the stage layer (314 client code lines plus the
   library layer, against ≈6,460 physical lines of symbolic proofs; z-lean's owner decides).
3. Rev2: may the frozen spec change? The concurrent session already slims TargetsRev2 in the
   working tree (6+/418− against HEAD).
4. ArkLib vs z-lean boundary: code layer (F06), OracleSpec namespacing (F08), the leanerVM ArkLib
   pin (F21).
5. F07 and the affine corollary: deliverable or delete (F07 reworked concurrently; liveness stale).
6. Retire z-lean LinearCodes / MCA / RS modules without clients; check the new RowAgreement first.
7. Where the novel-basis code lives.
8. Where negative controls and statement tests live (outside the trusted path).
9. ObservableHistory: wire it into HVZK or delete it (D9).
10. HVZK composition for multi-phase blocks: per-phase coin split (product law 20, answer split 29, answer locality 21, loop law 24, loop split 28 lines;
    end-to-end client MaskedSeq, W56–W58) vs shared masks as in Zook (D1) (W51).

## Relation to the concurrent rewrite (Astra session; read 22:48 from planning/reusable-lean/RESUME.md:440–462)

Astra changed production; this brainstorm did not. Astra's audited result (its measurements, not
re-measured here): Zook 17,015 → 13,668 maintained lines (−3,347), z-lean +2,022 (pushed at 86d6eb2,
38 commits ahead of z-lean main 7238c11, checked with gh), net −1,325. The 4,132-job EC2 build, the five
statement and closure comparisons, and the axiom checks passed. The Zook changes are uncommitted in
the working tree.

What to keep:
- Keep Astra's tree as the production baseline. It is audited, and it already did parts of this list:
  - F03: ≈960 of the dead-listed lines are gone (W55);
  - F10: TargetsRev2 re-exports z-lean definitions;
  - D2/F07: BindingEncoding covers the square, padded, power-of-two and affine encodings;
  - F04: pad side (CoordinateSplit);
  - F05: shared encoded-fold bound and named simulation.
- Keep from this brainstorm what Astra names as its next step and its largest remaining duplication:
  soundness, honest execution and simulation each connect the same wire transcript to the stage
  state. That is F01, and the prototypes here are the missing composition layer:
  - completeness through `seq`/`foreach` (SeqLayout, SeqSteps, ForEach), measured on a Zook-shaped
    rehearsal;
  - FinalLaw by `rfl` (read-all, and query rounds in Zook's switch shape);
  - HVZK composition (ProductLaw2, AnswerSplit, AnswerLocal, LoopLaw, LoopSplit).
  Astra's proposed acceptance test fits as is: port one Zook segment with its boundary, delete the
  hand-written proofs, pass the five-statement audit.
- Superseded here by Astra's work: the D2 "delete F07" option; the F03 list where marked "gone"; the
  F10 question of whether Rev2 may change at all. Astra's prompt (REWRITE_PROMPT.md:5,7) does not freeze
  Rev2; it requires the five public statements and their definition closure to match the reference.
  So decision 3 above becomes: accept Astra's Rev2 edits, or restore the frozen file.
- Before upstreaming this bundle: rebuild it against 86d6eb2. It was built against c5f0499, and
  Stages changed only additively since then (W54). Re-run Liveness on Astra's tree before any
  further F03 cuts.
