# Brainstorm log

Start: 2026-12-04T16:57:07+0100

## Checkpoint 1 (+3 min, 17:00)
Read: RESUME.md (3,000-line target set 2026-12-04; 17,015 maintained code lines; pilot inventory), results.json, loc.py footprint.
Measured (scratchpad decls.py/an2.py/dup.py over maintained tree, excluding planning/):
- 2,440 declarations; 1,450 theorems = 11,615 lines; 753 defs = 2,785 lines.
- Theorem size histogram: 771 thms of 1-5 lines (2,425 lines), 515 of 6-15 (4,579), 142 of 16-40 (3,331), 22 over 40 (1,280). Size is many small lemmas, not long proofs.
- 273 theorems (779 lines) have trivial proofs (rfl / one simp-rw-unfold / alias application).
- Tactics: have 1329, rw 1240, omega 957, exact 719, rfl 607, simp only 586, simp 432, unfold 309; grind 0, fun_prop 0, aesop 10, gcongr 6.
- Textual near-duplicate proofs: only 632 lines in 24 clusters (duplication is structural, not textual).
- Frozen spec TargetsRev2 (1,309) + InterfacesRev2 (538) = 1,847 lines = 11% of maintained tree.
- V04 (416) vs V04All (500), H04 vs H04All: parallel five-size and nine-size profile files forced by frozen RS.V04profile over smrExps.
Pilot already covers: typed stage programs/schedules (StageProgram, StageContract), causal prefix-determined evaluation (CausalRounds), successive uniform block law (ObservedBlocks), read interpreter (ObservedVerifier), VC reads (ObservedCommitments), encoded fold family theorem (Upstreaming/EncodedFold).
Agents running: lit/lean_frameworks, lit/crypto_assistants, lit/proof_engineering, zlean_survey.
Next: mine R00/P01-P04/M02/TargetsRev2/C-files/F-files; draft FINDINGS.

## Note (+12 min)
Graphiti: 11 episodes added at ~16:50 still not visible after 10 min; newest processed episode in group zurkon is 2026-12-03 13:46 (queue backlog or stall). Re-check later; do not re-add.

## Checkpoint 2 (+15 min, 17:12)
Done: z-lean survey (zlean_survey.md); lit/lean_frameworks.md; lit/crypto_assistants.md.
Measured: audit surface 1,550 lines (W13); liveness: 4,320 dead lines (W15); grind prototype 6/7 (W01).
Confirmed duplicates: F07 vs Upstreaming/Lift (W09). ArkLib pin has rbrSoundness_of_badEvents (W14).
Findings W01–W15 in FINDINGS_WORKING.md. Waiting: lit/proof_engineering.
Next: prototype W02 round-step combinator on I06.step_gamma/step_fold in a scratch file; read lit files; ArkLib Spartan structure.

## Checkpoint 3 (+30 min, 17:27)
Done: lit/proof_engineering.md, lit/transport_refinement.md. Running: lit/arklib_client_study, lit/protocol_dsl.
Measured: W02 combinator NEGATIVE (46 vs 49 lines); W04 idx tactic 41 vs 49; W17 grind char-2 (3 lemmas);
W16 linters (13 unused, 57 deprecated); W18 round-kind matrix (~3,600 lines across 4-6 components).
lake comparator present in Lake 5.0 (needs bwrap/Linux).
Next: LIBRARY_SKETCH draft; Graphiti re-check; test @[simps]/congr! on a stage record; check pilot vs ArkLib overlap.

## Checkpoint 4 — 17:33 (+36 min; time label corrected after re-running date)
- Measured W03: grind absorbs step_gamma's transport chain (proto/StepGammaGrind.lean, elaborates,
  0 sorry) but saves no lines over `idx` alone (50 → 41 → 41 lines; 648 → 525 → 504 tokens).
- Discovered concurrent work in the working tree (17:09–17:24): z-lean pin moved to e37bbcb with
  Stages/TriangularObservation/EncodedFold/LinearCodes modules; Zook −2,228/+441 vs HEAD; MaskLayout,
  FoldProtocol, FrontProtocol new. W02 superseded (Application.refine), W07 done. Recorded in
  FINDINGS_WORKING "Measurement basis". Liveness/audit numbers are a pre-session (16:31) snapshot.
- step_fold prototype blocked: I06 source is newer than its olean; no lake build allowed.
- Next: refresh the library sketch statuses for e37bbcb; collect the three literature agents;
  literature on proof-repair / spec reduction while waiting; then LITERATURE.md and FINDINGS.md.

## Checkpoint 5 — 18:08 (+71 min)
- Measured:
  - W08: R07 level-0 pairing via finProdFinEquiv + Fin.sum_univ_add, proto/PairEquiv.lean.
    197 → 51 lines (HEAD) and 120 → 51 (concurrent working-tree rewrite). Identical statements by
    rfl; standard axioms only.
  - W14: ArkLib BadEvents co-imports with z-lean IOPKnowledge; z-lean RandomOracle's root
    OracleSpec clashes with VCVio (import failure, measured).
  - W28 automation baseline: hint-free automation closes 162 / 1,470 theorem statements (50 live,
    147 lines); with statement-definition hints 310 / 1,470 (157 live, 592 lines). Most of Zook's
    short lemmas are not generic glue.
  - W06: V04/V04All and H04/H04All are not textual duplicates (45 and 5 shared lines); the savings
    are dead profile code.
  - W12 corrected: the M02 projection layer is dead (liveness).
  - W27 downgraded: the decide facts are all dead; ≤47 live rfl lines.
- Integrated the three agent studies: probability_carriers (W21, W22), code_layer (W23, W24),
  agent_friendly_design (W25). New: W19 committed verifier, W20 challenge-file pipeline, W26
  modules, W29 held-out H03 proposal. Wrote LITERATURE.md (293 numbered entries + synthesis),
  DEAD_CANDIDATES.md (4,300 lines for review), lit/audit_and_snark_formalizations.md.
- Concurrent session: z-lean pin moved to ff99c8c (17:39) then 4865174 (17:48). Lift → Encoding,
  Model, MaskCoordinates, SpotCheck, PolynomialTest, GradedCoefficients. My `lake env lean` calls
  synced .lake/packages/sumcheck to the manifest each time.
- Graphiti: reachable, but the 11 episodes from earlier today are still unprocessed (newest
  processed episode 2026-12-03).
- Next: draft FINDINGS.md (ranked, full schema), then further prototypes on whatever ranks high but
  has thin evidence, then the Graphiti episodes and JSONL.

## Checkpoint 6 — 18:41 (+104 min)
- FINDINGS.md drafted and ranked (F01–F21, D1–D9). Consistency pass done after the reorder.
- Measured (all in proto/, scratch builds only, standard axioms only):
  - W30: c5f0499 moves. AffineOpening is used (C05 gammaRoot_holds). It is a soundness-side
    good-or-few certificate, not the W22 simulator law; I corrected my earlier mislabel in
    W30/F05/LIBRARY_SKETCH. ObservableHistory sits on code that was dead in the snapshot, with no
    new consumer (D9).
  - W31: three toy clients on z-lean Stages: FoldClient (62), SumcheckRound (45 → 41 with
    Reject), HalvingFold via foreach (66). Glue is 17–20 lines each. Library gaps found and
    prototyped: Reject (19, a verifier reject sink) and CastEnd (10, end-claim cast).
  - W32: the first instantiation anywhere of the pilot IOP compiler (StageContract/StageIOP/
    HonestStageIOP). E2EFold proves completeness + RBR KS with named extractor + query bound for
    the fold IOP at n = 2 in 104 lines; FinalLaw closes by rfl.
  - W33: variable n end to end. E2EFoldVar 163 lines + RepCursor 37 generic lines. ≈60 lines are
    cursor cast transport of one fixed pattern, so the library should state chain = Schedule.run.
- Literature: sub-agent gap sweep (15 entries, LITERATURE now 308). Most important: leanerVM has a
  5,684-line ArkLib RBR KS proof of Flock (verified via gh: Security.lean, flockSecurity, error
  table, refutation lemmas, same Lean/Mathlib/VCVio pins as Zook) → new F21. Also cslib-frontier
  (structural-recursion composition; sumcheck 322 lines) and GordieHowe (ProofClosure.lean gate,
  HVZK off exceptions).
- Concurrent session: pin → aa6e6fd1 (PrefixScan.projects = F14 simulation lemma; Stages.testPair).
  Not yet synced locally.
- Graphiti: the earlier episodes are now processed (facts dated 2026-12-04T15:58 exist).
- Next: HVZK path for Block (the main gap left in F01) — check GordieHowe's HVZKOffExceptions and the
  pilot ObservedBlocks before prototyping; then Graphiti episodes + JSONL; final report after 22:57.

## Checkpoint 7 — 19:14 (+137 min)
- Measured since checkpoint 6 (scratch builds; standard axioms only, checked with #print axioms):
  - W34–W36 (before 18:56): generic HVZK (`Authoring.hvzk`, 24 lines) + full `Fulfils` for the fold
    IOP; MaskedOpen HVZK in 8 lines; ProofClosure cross-check of F03 (2,425/2,428 agree);
    HeadRepeat transport (variable-n fold 162 → 106).
  - W37–W38: calibration (z-lean SumcheckProtocol ≈6,460 physical lines) and the sumcheck IOP client.
  - W39: generic `HeadRepeat.complete` (+42 library lines): sumcheck 174 → 146, fold 106 → 88; casts
    9 → 2 and 5 → 1. Pays back at two clients.
  - W40: MvPolynomial instance of the sumcheck `Oracle` (148 lines, structural recursion for
    hypercube sums; `total_eq` to the Boolean hypercube sum). Whole sumcheck: 294 lines vs ≈6,460.
    F22's estimate is closed.
  - SeqCursor (59 lines incl. 2 checks): cursors of `seq p q` (left/right phase) and
    `cursor_ge_length`. This closes the "(missing) past-the-end cursor lemmas" row and is the base for
    multi-phase clients.
- Concurrent session: pin → c10fa0e4 (HonestRounds.tracks, BlockLayout, TableExtension, …). Stages
  change additive only. Logged in FINDINGS (concurrency note, F04 status) and FINDINGS_WORKING.
- FINDINGS: F01 row/evidence updated (W39), F22 updated (W40), F21/F22 placed as unranked additions.
- Graphiti: duplicate search done (only the prompt itself was in group zurkon). 19 episodes
  queued, all exit 0, also saved as graphiti_episodes.jsonl. Later results go in a second batch.
- Next: compositional completeness for `seq` (time-boxed); then a final consistency pass; next
  checkpoint ≈20:00.

## Checkpoint 8 — 19:46 (+169 min)
- Measured since checkpoint 7 (all scratch builds, standard axioms checked with #print axioms):
  - W42: Zook's schedule (InterfacesRev2:345–364) maps to 9 top-level phases plus a nested
    per-level loop; HeadRepeat alone covers none of them.
  - ArkLib calibration: sequential composition is ≈7,100 lines on global `Fin (n+m)` indices.
  - W43: `complete_seq` (SeqComplete, 138) with the E2E client test (63). This corrected my 19:15
    design point, which said a structural-layout redesign was needed: indexing the right phase as
    `p.length + k` is cast-free.
  - W44: `Steps`/`steps_seq`/`complete_of_steps` (SeqSteps, 96) and `foreach` with varying claims
    (ForEach, 47). Loop client: 53 lines.
  - W45: read-all final read gives FinalLaw by `rfl` for any block (ReadAll, 12).
  - W46: ZookShape (104), Zook's back-half shape with toy rows, unconditional completeness.
- FINDINGS: F01 confidence 0.7 → 0.8 (score 400); F01 evidence, LIBRARY_SKETCH rows,
  LITERATURE calibration rows and the measured/estimated summary updated.
- Next: Graphiti batch 2 (W39–W46, correction of the 19:15 design point); then consider HVZK for
  composite blocks or a sublinear-read FinalLaw (F02) prototype; final pass from ≈22:15.

## Checkpoint 9 — 20:46 (+229 min)
- Measured since checkpoint 8 (scratch builds; #print axioms shows standard axioms only):
  - W47: the sumcheck instance for CompPoly's CMvPolynomial is a 20-line bridge over the
    MvPolynomial instance (eval_equiv, degreeOf_equiv). Whole sumcheck: 314 lines.
  - W48: SeqLayout (75) replaces SeqComplete (138); E2E through steps_seq is 73 lines. Upstream
    bundle sized at 763 lines (LIBRARY_SKETCH).
  - W49: SpotIOP (115), a one-cell verifier with FinalLaw by `rfl` (query-round pattern), one
    query, KS error 1 − 1/N.
- FINDINGS F01/F02 and LIBRARY_SKETCH updated for W49. This checkpoint is about 15 min late (the
  SpotIOP debugging ran over).
- Next: Graphiti batch 3 (W47–W49, F01 0.8); then HVZK for composite blocks or a check of Zook's
  query phase against the query-round pattern; final pass from ≈22:15.

## Checkpoint 10 — 21:25 (+268 min)
- W49 follow-up, W50 (measured): SpotMany (110 lines). `t` challenge-chosen reads, gathered and
  accumulated in Zook's switch shape, also give FinalLaw by `rfl`; query bound `t`; standard axioms.
  The switch round's soundness error is left trivial (1); that is stated in W50.
- Zook mapping by reading R00/P01: stage values are pointwise in rows, and the terminal check reads
  only at Q/S2. So the query-round pattern fits Zook's shape [E], but the saving for Zook as built
  needs the F01 port.
- Graphiti batch 3 queued (4 episodes, exit 0); graphiti_episodes.jsonl now has 26 lines.
- Next: Graphiti episode for W50; final consistency pass of FINDINGS / LIBRARY_SKETCH / LITERATURE
  from ≈22:15; final message after 22:57.

## Checkpoint 11 — 21:47 (+290 min)
- W51 (read): HVZK is already block-generic; what is missing is composing per-phase answer laws.
  This needs a coin-split design decision; Zook's shared masks are covered by D1.
- W52 (measured): full regression rebuild from source. 6 pilots + 26 prototypes have 0 errors and
  no sorry. 12 axiom-check files show standard axioms only. proto/ is byte-identical to the built
  sources. (My first rebuild run missed stg/ on the pilots' LEAN_PATH; corrected and rerun.)
- LIBRARY_SKETCH: SpotIOP/SpotMany in the examples list; the HeadRepeat row is updated (its
  sublinear-read rationale is superseded by W49–W50).
- Memory: pointer to the brainstorm deliverables added to zlean-reusable-library-goal.
- Next: final consistency pass (FINDINGS ranking vs sections, measured/estimated summary, top 10
  for the final message); keep working until 22:57.

## Checkpoint 12 — 22:21 (final pass)
- W53 (measured): SpotManyTight (126). The switch round's error is z-lean's
  SpotCheck.prob_zeta_le bound, +16 client lines; first measured reuse of SpotCheck outside Zook.
  SpotCheck.olean compiled in scratch from the c5f0499 source (absent from the package build).
- F02 confidence 0.5 → 0.6 (score 120, rank 7 unchanged).
- Final pass: F01 stale lines refreshed (sublinear, HVZK scope, bundle "then" step); the
  measured/estimated summary covers W45–W53; the top-10 table matches the sections (checked by
  script); proto/README_E2E.md rewritten with the build order, module-name mapping and the two
  locally compiled z-lean oleans.
- Graphiti: 31 episodes queued in group zurkon (batches 1–6); ingestion of batch 3 confirmed by
  search_memory_facts.

## Checkpoint 13 — 22:33
- W54/W55: the new pin 86d6eb21 was read for overlap (PerfectSimulation is only HVZK.lean's last
  step; CoordinateSplit is F04's pad side; RowAgreement belongs to F06; BindingEncoding extends
  D2). ≈960 of the 4,300 dead-listed lines are already gone from the working tree (concurrent
  session). F02's congruence figures stand on a crude recount.
- W56/W57 (measured): the HVZK composition path for `seq` blocks with per-phase coins.
  ProductLaw (34 standalone) / ProductLaw2 (20, corollary of JointLaw.prob_joint_of_fiber),
  AnswerSplit (29, cast-free split of an answer table at round m), and the end-to-end client
  MaskedSeq (97; 24 factorization + 22 zk). Standard axioms throughout. Bundle row 11 added
  (≈810–830 lines with it).
- FINAL_SUMMARY.md written (top 10, state, decisions); README_E2E updated; Graphiti at 38 episodes.

## Checkpoint 14 — 22:49 (session closed at the user's request, before 22:57)
- Since checkpoint 13:
  - W58: LoopLaw (24 + 5-line example) and LoopSplit (28): per-row laws and the loop answer table
    through `foreach`.
  - W59: AnswerLocal (21); MaskedSeq2 on it is 92 lines against 97.
  - Final regression at 22:39: 6 pilots + 33 prototypes, 0 errors, no sorry, standard axioms. 37
    proto files are byte-identical to the built sources.
  - Bundle ≈885–899 lines including the HVZK-composition row.
- Corrections: sumcheck comparison units (code vs physical); ArkLib comparison units; three W57
  overclaims; SpotCheck reuse claim scoped; F03 remaining lines are "at least ≈3,340".
- Added a comparison with the concurrent Astra rewrite to FINAL_SUMMARY.md (figures from RESUME.md;
  z-lean main 7238c11 is 38 behind 86d6eb21, checked with gh).
- Graphiti: 45 episodes in group zurkon, including corrections and this close. Astra's
  checkpoint figures were not uploaded.
