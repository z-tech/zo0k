# Working findings (unranked; ranked version goes to FINDINGS.md)

Counting conventions: "lines" = nonblank noncomment code lines (tools/loc.py convention); family
sizes from scratchpad declaration parser (heuristic, ±15%). Baseline: maintained tree 17,015 lines
(loc.py footprint, 2026-12-04 17:00, working tree incl. uncommitted edits).

## Measurement basis and concurrent work (added 17:33)
- Liveness, audit-surface and declaration-profile numbers (W05, W10, W13, W15) were taken from
  oleans built 15:56–16:31 and the sources as of 16:57. They are a pre-session snapshot.
- A concurrent session edited the working tree during this brainstorm (not by me):
  - z-lean pin 160549ab → e37bbcb (lakefile.toml/lake-manifest.json; commits 5462e7f..e37bbcb,
    17:13–17:23). e37bbcb exists only in .lake/packages/sumcheck, not in ../z-lean.
  - New z-lean modules: IOPKnowledge/Stages.lean (177: StageProgram Claim/Reduction/Application.refine/
    Block/repeat/foreach/Position/certified), EncodedFold (43), TriangularObservation (108),
    LinearCodes/{CodeSampling 116, InterleavedDistance 170, NovelBasisPad 121, NovelBasisRank 85}.
    The Upstreaming/ copies became 1-line shims or shrank.
  - Zook working tree vs HEAD: 21 files, +441/−2,228. M05 −463 (unif_at now instantiates
    TriangularObservation via new MaskLayout.lean, 116 lines), H00 −326 (per-part wrappers →
    Certified/certify), H04 −133, I06 −122/+71 (steps use StageProgram.Application.refine +
    new FoldProtocol.lean 211), P01 −143, S02 −105, F07 −115.
  - Consequence: I can no longer elaborate prototypes against the edited I06/M05 (oleans are
    older than the sources; `lake build` is off-limits). step_fold prototype not measurable.

## W01 Causal-by-construction transcript state (kills three congruence families)
- Where: verifier side R00 §5 ObsAgree.* (R00.lean ~100 lines), I06 §1/§3 *_eq/agree_* (~205),
  P01 Agree.* (~84), P02 §1 AgrC/*_congr (~99) + §2 prover congruence, P04 obsAgree/rowsAgree (~42),
  CommittedVerifier agreement (~44), truncation lemmas R00/S02 (~67). Heuristic family total ≈ 940 lines.
- Pattern: every derived object of the verifier/prover/simulator state is re-proved to depend only
  on rounds ≤ m (`AgrC m V V' → f V = f V'`), separately for each consumer and each agreement notion
  (challenges only / cells only / both / rows only).
- Technique: define state as a fold over a length-indexed prefix (`Seq Msg j → Seq Rand j → State j`)
  so prefix-determinacy is a typing fact; the only remaining lemma is `eval_step` (one per program).
- Status: PARTIAL — pilot/CausalRounds.lean (130 lines, eval/chain/eval_step, knowledgeSound,
  complete), pilot/StageProgram.lean. Not used by production.
- Fallback technique if the TView design stays: automation. PROTOTYPE (measured 2026-12-04):
  `unfold AgrC at h; grind [defs]` re-proves 6/7 sampled P02 congruence lemmas (eps_congr,
  alpha_congr, alpha_eq, theta_congr, thetas_congr, stageBase_mono) in 1–2 lines each; failure:
  sigma1_congr needs structure eta on FrontPub. Inductive ones (stageIn_kerσ_congr, 34 lines) are
  out of reach of grind. File: scratchpad/proto/GrindCongr.lean.
- LIVENESS CHECK (17:48): the name-matched family (105 theorems, 629 code lines by the declaration
  parser) is 594 live / 35 dead, so these are load-bearing, not dead weight. Size classes: 218 lines in
  lemmas of ≤5 lines, 276 in 6–15, 135 in 16+ (largest stageIn_kerσ_congr 34, colsAt_congr 23,
  termOK_congr 23, obsAgree 21).
- Effect (estimate): moved 0; duplicates eliminated up to ~600–900 if causal state replaces TView in
  all consumers; adapter overhead: a one-time refinement theorem (TView chain = causal chain), est.
  150–250 (pilot StageZookRefinement is 94 for the front only). Client obligations saved for next
  protocol: all prefix lemmas.

## W02 Generic round-step combinator for RBR soundness steps
- Where: I06 step_lam/eta/fold/switch/gamma/term (39–69 lines each, 298 total) + S02 round1/
  roundStep_eps/roundStep_alpha (126). RESUME lists it (507 lines affected).
- Skeleton shared by all: (1) 4–6 index facts by omega; (2) previous claim false at fixView via
  prev_not/claim_of_Dcl'/Dcl_iff/agree_prev; (3) roundKind lookup → field_equiv E; (4) hκ0 by
  positivity; (5) transport claim from full view to fixView via a rewrite chain of *_eq lemmas;
  (6) local bound C06.prob_*_le through prob_le_via.
- Technique: a z-lean lemma `roundStep_of_local` whose premises are exactly (kind, transport-claim
  map `next ⇒ local predicate on E c`, previous-claim falsity ⇒ local falsity, local probability
  bound). Steps (1),(3),(4),(5) disappear into the combinator + a simp set; client supplies
  only (2)/(6) content.
- Status: listed in RESUME "next reductions"; no implementation in any z-lean branch (zlean_survey.md).
- PROTOTYPE (MEASURED, NEGATIVE): proto/RoundStepCombinator.lean. `roundStep_field` (18 lines)
  factors prev_not / next_claim / field_equiv / prob_le_via. `step_gamma'` through it is 46 lines vs
  the original 49 (saves 3). The local Prev/Next predicates must be spelled out (~11 lines) because
  higher-order unification cannot infer them from the bound (tested: proto RSC2 fails with
  "don't know how to synthesize implicit argument"). Net over six field rounds ≈ 0.
- UPDATE 17:33: superseded by the concurrent session's StageProgram.Application.refine (z-lean
  e37bbcb IOPKnowledge/Stages.lean:37), which I06.step_fold/switch now use in the working tree
  together with FoldProtocol.lean. It wins where mine lost because the predicates come from the
  stage's own Claim/Reduction records rather than being restated (consistent with the conclusion
  below). Status: done in working tree (uncommitted) + z-lean e37bbcb; not measured by me.
- Conclusion: a thin combinator over the current TView/claimAt representation does not pay. The
  savings are in the representation: transport rewrites disappear only with causal state (W01) and
  the predicates must be generated from a stage program (pilot StageProgram) or bad-event form (W14).

## W03 Simp/grind attribute set for transport rewrites
- Where: rewrite chains `rw [hθ, hmsg, wordAt_eq hA _ s j' hm, kerAt_eq hA ..., thetaList_eq ...,
  runAt_eq ...]` in every I06 step; similar in P02 §8 transfer.
- Technique: tag the agreement lemmas `@[simp]` with `Agree` side conditions discharged by
  `simp (disch := omega)` or register them as grind E-matching patterns `@[grind =]`; then each chain
  is `simp (disch := grind) [agree_full ...]`. Complements W01 if TView stays.
- Status: new. Effect: small per site (3–6 lines × ~15 sites), but removes the need to name lemmas.
- PROTOTYPE (MEASURED): proto/StepGammaGrind.lean (step_gamma_grind2). On top of `idx`, the final
  transport chain (`change R00.gammaClaim …`, `rw [stageIn_eq_of …] at hcl`, the FEnd/W2w/kEnd/σ2End/
  runEnd rewrites) is replaced by `simp only [R00.claimOfKind, R00.gammaClaim] at hcl` + one
  `grind [FEnd_eq, W2w_eq, kEnd_eq, σ2End_eq, runEnd_eq, cell_full, foldIdx]`. Elaborates, 0 sorry.
  Same counting script for all three: original 50 lines / 648 tokens / 6 rw / 1 change / 8 omega;
  idx 41 / 525 / 5 / 1 / 0; idx+grind 41 / 504 / 3 / 0 / 1.
- Reading: grind adds no line saving over idx on this proof (−4% tokens). Its value is robustness:
  no `change` to a spelled-out goal, no ordered rewrite chain. Worth it only as part of an
  attribute set the library ships (@[grind =] on the *_eq agreement lemmas), not per proof.

## W04 Index arithmetic tactic
- Where: 957 omega calls; 42 standalone index lemmas (~188 lines, heuristic) in P02, I06, M02, I02,
  P01; inline `have h : n + 1 = foldIdx … := by unfold foldIdx at hn ⊢; omega` lines everywhere.
- Technique: a `round_idx` macro = `simp only [foldIdx, switchIdx, blindIdx, stageBase_eq] at *; omega`
  or grind with `@[grind]` on stageBase_ge/foldIdx defs; or derive indices from the schedule
  (RESUME "derive indices and read locations from the same schedule", I02 603 lines).
- Status: new as a tactic; schedule-derived indices are in RESUME.
- PROTOTYPE (MEASURED): proto/GrindIndex.lean: one macro
  `idx := first | omega | grind [blindIdx_eq_last, stageBase_ge, foldIdx, Shape.S, List.length_pos_iff,
  blind_lt_rounds]` closes all sampled index goals of step_gamma and step_fold (incl. the
  "n+1 = foldIdx … ∧ stageBase … ≤ n+1" pair). proto/StepGammaIdx.lean: step_gamma with its index
  `have` block deleted and `(by idx)` at use sites elaborates; 41 lines vs 49 (−16%). Elaboration
  time unchanged within noise (32 s file incl. imports vs 38–41 s for comparable files).
- Effect: ~8 lines per step proof × ~9 I06/S02 steps + similar blocks in P02/P03/M02 ≈ 80–150 lines;
  macro 3 lines. Applies immediately, no representation change. Also used by any next client.

## W05 Trivial glue lemmas (273 theorems, 779 lines)
- 44 rfl lemmas (112 lines), 104 single simp/rw/unfold (312), 104 alias/application (255),
  21 unfold+close (100).
- Technique: (a) replace unfolding lemmas by `@[simps]`/equation lemmas (`f.eq_1`) or `@[simp] def`;
  (b) delete aliases and use the original name (RESUME rule: compatibility aliases are fine, but each
  is a client line); (c) `abbrev`/`@[reducible]` where the lemma only unfolds.
- Caution (RESUME lesson): @[simp]/@[reducible] declarations used by simp don't show in proof terms;
  deletion must use the compiled dependency graph and close keep-sets under simp usage.
- Effect (estimate): 250–450 lines; low risk; mechanical.

## W06 Frozen spec duplication (decision for the user)
- TargetsRev2 1,309 + InterfacesRev2 538 = 1,847 lines (11%); both frozen. V04/V04All, H04/H04All
  duplicate profile work because frozen RS.V04profile quantifies over the five-element smrExps.
- Technique: a Rev3 spec that states the public capstone once, parameterized by the size list, and
  derives intermediate targets from the schedule instead of hand-writing 40+ intermediate targets.
- Status: RESUME "derive intermediate statements and error ledgers from the schedule" (3,916 lines
  in that group). Needs user decision to unfreeze/supersede Rev2.
- MEASURED 17:47: the parallel files are not textual duplicates. V04 567 vs V04All 666 normalized
  code lines share 45 identical lines (46 modulo numerals); H04 60 vs H04All 69 share 5. Liveness
  (16:31 snapshot, code lines): V04 0 live / 387 dead; V04All 76 live / 404 dead; H04 52/58;
  H04All 34/37; V01 4/127 (per-round query bounds superseded). So the saving comes from deleting
  dead profile readings (W15), not from unifying the five-size and nine-size statements; the
  unification only matters if Rev2 itself is superseded.

## W07 Block-triangular uniform-image lemma for HVZK
- Where: M05.unif_at (129 lines, largest proof): bijection from two injections; strong induction
  over coin order; nested tuple projections `z.1.1.2.2.2.2.1`.
- Technique: z-lean lemma "if observe = sequential composition of blocks, each block's map at fixed
  prefix is an additive surjection onto its canonical image (with kernel complement), the joint law
  of the observations is uniform on the canonical set" + named-record coin/view types (structures
  with `deriving Fintype` via Mathlib's DeriveFintype) instead of nested products.
- Status: PARTIAL — pilot/ObservedBlocks.lean (UniformImage, append, appendMask, run_uniform),
  z-lean IOPKnowledge/JointLaw.lean (67 lines); BoundaryLaw shows why the joint law (not marginals)
  is required. RESUME item 3.
- UPDATE 17:33: done in working tree by the concurrent session: z-lean e37bbcb
  IOPKnowledge/TriangularObservation.lean (108) + Zook MaskLayout.lean (116: `Coordinate` inductive
  with `deriving Fintype`, `layout : Tuple T ≃ ∀ i, T i`, `rank` order) + M05 −463 lines. This is
  exactly the named-coordinate + triangular-law shape proposed here. Remaining: none from me.

## W08 Layouts as Equivs instead of ℕ div/mod
- Where: InterfacesRev2 layoutCol/placeLevel0/placeNext/msgCell (raw ℕ indices with `/`, `%`,
  dite on bounds); R07 re-proves div/mod facts (div_mod_unique 12, mul_add_lt 4, div_of_mul_add 4,
  mod_of_mul_add 2) and cell lemmas (msgCell_body 10, msgCell_car 14, msgCell_placeLevel0' 25,
  pair_placeLevel0 80, pos_lt 12); mul_add_lt duplicated in M02. 31 div/mod lemma uses in
  InterfacesRev2, M02, P00, R07 (grep).
- Technique: a z-lean `Layout` combinator: `Fin K ≃ Fin body ⊕ Fin κ ⊕ Fin carried`,
  `Fin (m*B) ≃ Fin m × Fin B` (Mathlib finProdFinEquiv/finSumFinEquiv); placement = `e.symm ∘ Sum.elim`;
  readback lemmas are `Equiv.symm_apply_apply`. Pad surjectivity becomes surjectivity of a
  projection. The switch "body/pad/carried identity" is an Equiv equation.
- Constraint: InterfacesRev2 is frozen; a bridge `msgCell = layout-read` would be needed (one lemma).
- Effect (estimate): ~120–180 lines in R07/P00/M02; new library ~60–90 lines; reusable by any
  protocol with interleaved/padded message layouts (WHIR, Ligero, Blaze).
- PROTOTYPE (MEASURED, 17:43): proto/PairEquiv.lean re-proves R07's `pair_placeLevel0` and
  `msgCell_placeLevel0'` with statements identical by `rfl` (type_of% check), only standard axioms,
  elaborates (≈16 s incl. imports). Method: split the RHS range into body/carried blocks,
  reindex each block with Mathlib `finProdFinEquiv`, split `Fin K = Fin body ⊕ Fin κ ⊕ Fin carried`
  with `Fin.sum_univ_add`, and evaluate `msgCell` on a packed index via two 3-line lemmas
  `divNat_pack`/`modNat_pack` (from `finProdFinEquiv.symm_apply_apply`). No div/mod uniqueness and no
  hand-built bijection (`Finset.sum_bij_ne_zero`). Code lines (same counter for all):
  - HEAD R07 block div_mod_unique..pair_placeLevel0: 197 lines, 16 helpers.
  - Concurrent working-tree rewrite (17:39, `sum_region` + finProdFinEquiv, keeps msgCell_body/car
    and the div/mod helpers): 120 lines.
  - Prototype: 51 lines (divNat_pack 3, modNat_pack 3, msgCell_bodyBlock 4, msgCell_carBlock 6,
    pair_placeLevel0 22, msgCell_placeLevel0' 13). All 12 remaining HEAD helpers become unused:
    no use after line 185 of R07 or in any other file (M05 uses M02's own mul_add_lt).
- Split: duplicates eliminated ≈146 lines vs HEAD (≈69 vs the working tree); moved: the two pack
  lemmas (6 lines) are generic → z-lean Layout or a Mathlib PR; adapter 0; client obligation saved
  for the next client: any column-major/padded layout pairing becomes ≈25 lines.
- Related, done in the pin: z-lean ff99c8c IOPKnowledge/MaskCoordinates.lean (`blocks :
  (Fin (width*rows) → F) ≃ (Fin rows → Fin width → F)`, `shear`), from the concurrent session.
- Not applied to the working tree (rule: no edits). Offer to the user / concurrent session.

## W09 Duplicate pullback package (confirmed duplicate bodies)
- UPDATE: the liveness pass (proto/liveness.tsv) shows F07 is entirely unreachable from the public
  theorems, and Upstreaming/Lift is not imported by Zook.Char2. So the choice is not "consume Lift"
  but "is the affine/pullback corollary a deliverable at all?" — decision for the user. If yes:
  keep Lift (move to z-lean IOPKnowledge), delete F07's copy. If no: delete both (F07 302 lines in the
  working tree after the concurrent −115).
- F07.lean (pullbackIOP, pullbackState, complete_pullback, knowledgeSound_pullback 13,
  zeroKnowledge_pullback 8, queryComplexity_pullback 4, condProb_mono 7, pullbackModel 19 …)
  duplicates Upstreaming/Lift.lean (comp, pullback, Complete/QueryComplexity/ZeroKnowledge/
  KnowledgeSound/Fulfils.pullback, condProb_mono). Lift is imported only by the Upstreaming barrel.
- Technique: make F07 consume Lift (or move Lift to z-lean IOPKnowledge and consume it there).
- Effect (estimate): duplicates eliminated ~45–60 lines; adapter ~5–10 (F07 has its own
  pullbackState record vs Lift's Encoding record). Low risk.

## W10 Card-target scaffolding layer
- TargetsRev2: 42 target-like defs (237 lines) + 47 examples; Work files: 72 scaffolding
  declarations (target*, pre*, *_iff_pre, *preRepair_false, *_premises, named_*) = 560 lines,
  including 130 lines of `p0#_preRepair_false` (proofs that ORIGINAL card targets were false).
- Origin: per-task contracts for the proof swarm. For a library client these are coordination
  artifacts, not protocol content.
- Technique: after migration to a schedule-derived proof (W01/W02/RESUME item 1), delete card
  targets and their `target` wrappers; keep a small number as named regression checks.
- Effect: up to ~600–800 lines once the capstone no longer routes through them; depends on W06
  decision (TargetsRev2 frozen).

## W11 Two spec generations side by side
- GenericTargets.lean vs Targets.lean both define Candidate, ConstraintSystem, capstoneFor;
  V04 vs V04All; H04 vs H04All. Name-collision scan: 35 short names defined in ≥2 files (374 lines),
  incl. index lemmas switchIdx_lt, stageBase_succ/mono/ge, foldIdx_lt/pos, switchIdx_pos
  (repeated in M02, P02, I06, I02, R00, P01).
- Technique: one schedule-index module (feeds W04); retire superseded generations via the
  RenameEquivalence check.

## W12 Generic "view = function of read history" and HVZK from the answer law
- M02 Entry/roundEntries/history/answersOfHistory/entryAnswer/fillOf/projectView/run_history/
  view_eq_projectView/simOf_eq_projectView (~80 lines) is protocol-neutral; it uses z-lean
  Query.ReadsWithin.
- Technique: z-lean theorem: if the verifier reads within R(ρ), HVZK with simulator S follows from
  "the joint law of (ρ, answers on R(ρ)) under the honest prover equals S's law" (the projectView
  argument once). Client supplies only the answer law (which W07 proves).
- Status: new as a library theorem (check z-lean branches; IOPKnowledge/Query has readThenDecide,
  overlay, AgreeOn, run_eq_of_agreeOn which are the ingredients).
- Effect (estimate): ~60–90 lines moved+deduplicated; next client saves the whole projection layer.
- CORRECTION 17:47 (liveness): the M02 projection layer is unreachable from the public theorems
  (proto/liveness.tsv: Entry, roundEntries, history, answersOfHistory, entryAnswer, fillOf,
  projectView, run_history, view_eq_projectView, simOf_eq_projectView all live = 0). The capstone's
  HVZK goes through M08/M05's joint law directly. So for Zook this is dead code (listed in
  DEAD_CANDIDATES.md), not a duplicate to extract; the "moved+deduplicated" estimate above is
  withdrawn. The library theorem remains a candidate for the next client only (no Zook evidence of use).
- ADDED 17:45, measured sizes of the read-set congruence family the same technique subsumes on the
  verifier side (declaration parser, pre-session snapshot): P01 14 lemmas / 103 lines (Agree.*,
  viewOf_cell_congr 12, termChecks_congr 13, termOK_congr 23, decisionCore_congr 5 …), P04
  obsAgree 21 + rowsAgree 14 + honest_agreeOn_psi 7 = 42, R00 ObsAgree.* + stage congruences 19 /
  111. Total 256 lines. With the verifier written as one read expression (pilot ObservedVerifier;
  z-lean Query.readThenDecide/AgreeOn/run_eq_of_agreeOn), "accept depends only on cells in the read
  set" is one library lemma; what remains per client is the read expression itself.
- grind check: the ≤2-line congruences are already one-liners (`h.1 2 (by norm_num) hm`), so grind
  only pays by deleting such lemmas and calling grind at use sites; the 6+-line ones are structured
  premise lists (termOK_congr: 11 bullets of read-set membership) that grind does not shorten.

## W13 Audit surface measured: 1,550 lines; most of the frozen spec is outside it
- MEASURED 2026-12-04 (brainstorm/proto/AuditSurface.lean, output proto/audit.tsv): constants
  reachable from the types of corollary_profileAll, corollary_profileAll_both,
  capstone_profileAll128 through definition bodies (never proofs), project-owned modules
  (Zook, Review, Upstreaming, z-lean libraries): 662 constants (503 defs, 92 theorem statements,
  25 inductives), 1,550 code lines with source ranges.
- By module: InterfacesRev2 370 (of 538), TargetsRev2 260 (of 1,309), M02 159, R00 137, P00 117,
  IOPKnowledge.Contract 103, IOPKnowledge.Security 67, Review.ProofTargets 56, V04All 41,
  TargetsProfiles 38, F03 30, F02 24, P05 23, P01 23, rest < 20 each.
- Consequences: (a) ~1,050 TargetsRev2 lines and ~170 InterfacesRev2 lines are not part of what
  the public theorem means; they are proof scaffolding even though they are frozen. (b) The
  statement closure includes the named prover (P00), verifier claim chain (R00) and simulator
  (M02): the auditor must read 413 lines of Work files to understand the statement. A protocol
  description DSL that generates prover/verifier/simulator from one schedule shrinks exactly
  this part. (c) Proof-size reduction never changes the audit surface; report both numbers.
- Technique: adopt "audit surface" as the second headline metric next to client lines; gate
  library changes on it (SpecFingerprint already walks the same closure).

## W14 Use ArkLib's bad-event RBR layer (already in Zook's dependency pin) — architecture decision
- Fact (checked in .lake/packages/Arklib at the pinned 51a35e4, Nov 17): ArkLib/OracleReduction/
  Security/BadEvents.lean (174 lines) proves `rbrSoundness_of_badEvents`: client gives a bad-challenge
  predicate per round, a deterministic `hterminal` (no bad event ∧ stmt ∉ lang ⇒ verifier rejects)
  and a per-round bound on the fresh bad event at a FIXED prefix. `seqCompose_rbrKnowledgeSoundness_
  of_guarded` exists at the pin (used in Sumcheck/Spec/General, RingSwitching ProductSumcheck).
  0 `sorry` tokens in ArkLib/OracleReduction at the pin. `hvzk_of_witness_independent` is NOT at the
  pin (it is on ArkLib main per lit/lean_frameworks.md).
- Relevance: Zook's per-round proofs spend most lines on prefix fixing and probability transport
  (W01–W03); the bad-event formulation removes conditional-probability plumbing from the client:
  the probability part is "Pr_c[bad i stmt (tr ++ c)] ≤ ε i" at a fixed prefix (pure Schwartz–Zippel
  / code bound), the rest is deterministic falsity propagation.
- Size reference (lit/lean_frameworks.md, ArkLib main): Spartan 3,425 lines, Plonk 3,606, FRI 9,194,
  Binary Basefold 19,465, Sumcheck 11,755.
- Options: (a) depend on ArkLib's OracleReduction for the security layer and bridge to the frozen
  IOPContract statement once; (b) port the bad-event theorem shape into z-lean IOPKnowledge
  (Mathlib-only, ~150 lines) keeping IOPContract; (c) status quo. Interop hazard (zlean_survey.md):
  z-lean declares OracleSpec/OracleComp at ROOT namespace, clashing with VCVio's root declarations,
  so (a) requires namespacing z-lean's RandomOracle first.
- Do NOT build "special soundness ⇒ RBR knowledge soundness": false in general (Block et al., ePrint
  2023/1256, lit/crypto_assistants.md).
- Status: decision for the user (z-lean-vs-ArkLib boundary).

## W15 Dead declarations measured: 4,363 lines unreachable from the public theorems
- MEASURED 2026-12-04 (proto/Liveness.lean → proto/liveness.tsv; roots: corollary_profileAll,
  corollary_profileAll_both, capstone_profileAll128, CommittedVerifier.{checked_of_verify,
  binding_break_of_verify, verify_honest, accepts_honest, forestComplete}; edges: constants used in
  types AND proof terms; owned = Zook/Review/Upstreaming). Non-internal declarations: 1,571 live
  (9,608 lines), 939 dead (4,320 lines) + 16 dead @[simp] (43 lines; simp rfl-lemmas may be used
  invisibly — keep). Line attribution only for uniquely matched declarations (lower bound).
- Dead by bucket: negative controls/counterexamples 838 lines (89 decls); profiles/budgets/readings
  (five-size V04, readings B/C, cost tables) 1,257 (270); card targets / frozen spec 450 (168);
  schedule/tests 64 (55); other = candidate dead code 1,754 (373).
- Largest "other" items: R07.stageEnd_holds 35, P01.decisionCore_muOnly 34, C07.eq_decSpec_of_dc 34,
  C07.sum_triCoeffs 31, R05.frontHat_inj 30, M01.frontObs_frontObsInv 29, M04.avg_comp_of_uniform 24
  (0 uses), M02.qSpec_holds 24, M02 history/projectView family (~60; superseded route), F07 model
  transport (~60; W09), C07 Berlekamp–Welch adapters, R05 bijection family (~100).
- Technique: dead-code pass driven by this graph; keep negative controls in a separate test target
  (counted in the 500-line checks budget) rather than inside proof modules; delete superseded
  routes; for each "other" item check whether it is a frozen card obligation (then it goes with W10).
- Also measured: 488 live theorems used exactly once (4,795 lines). Inlining them saves only headers
  (~2–3 lines each) and hurts readability: NOT recommended except for aliases (W05).
- Effect: deletion of the "other" bucket after review: up to ~1,750 lines; plus 1,257 profile lines
  if the five-size frozen statement is retired (W06); negative controls move, not vanish.

## W16 Hygiene pass (small)
- MEASURED: `lake env lean -Dlinter.unusedVariables.analyzeTactics=true -Dlinter.unusedTactic=true`
  on I06, P02, P03, M05, R00, M02, P04, P01: 13 unused bindings (e.g. hκ0 twice in I06, h4, hb, hk);
  57 uses of deprecated lemmas (dif_pos/dif_neg/if_pos/if_neg/List.take_succ) in R00 and P03.
- Effect: ~15 lines; prevents breakage at the next Mathlib bump (v4.36 needed for ArkLib main).
- Technique: enable these linters in lakefile [leanOptions] for the maintained tree; CI gate.

## W17 grind handles characteristic-2 ring identities and branchy algebra (measured)
- MEASURED: proto/GrindAlgebra.lean (+ scratch Char2Grind.lean with plain Mathlib):
  `grind` proves (a+b)^2 = a^2+b^2, a+a = 0, a−b = a+b, 3-term square expansions under Mathlib's
  `[Field F] [CharP F 2]` (the Lean.Grind IsCharP bridge works out of the box at v4.35).
  Production lemmas re-proved: R04.frontStep_eq_decode 6→4 lines (drops `have h2 : (2:F)=0` and the
  linear_combination); R08.lamC2_ne_zero 3→1 (`grind [lamC2_eq]`); M01.sm23_algebra 11→3
  (`simp only [...]; split_ifs <;> grind`, the four omega index haves disappear).
- Candidates: ~70 short ring/linear_combination/CharTwo proofs (list in scratch; R04, R05, R07, R08,
  M01, C05, P02, R00, V0x). Expected 20–40% of their lines.
- CALIBRATION (18:08, from the W28 hinted sweep): 86 theorems use ring/linear_combination/CharTwo/
  two_eq_zero/add_self_eq_zero (1,362 code lines; the algebra is usually one step inside a larger
  proof). Hinted grind closes the whole statement for only 7 of them (49 lines: R08.eL_ne_zero 12,
  M01.sm23_algebra 11, R07.eL3_eq_PhiLam 9, R04.frontStep_of_rep 7, I06.PhiLam_zero 4,
  M01.stageUni_one_one 3, R03.eqPoly_comm 3). The gain comes from replacing algebra steps inside
  proofs (as in the three hand-measured cases), not from deleting lemmas. The "20–40%" figure
  applies to those algebra steps and is still an estimate; a per-step measurement was not done.
- Statement-guard tooling (lit/transport_refinement.md, checked locally): `lake comparator` ships
  with Lake 5.0 / Lean 4.35 ("every named theorem in the solution proves the same statement as the
  challenge, uses no axiom outside the permitted list, accepted by the kernel"). Needs bubblewrap
  (Linux) — on macOS only with --inadvisably-no-sandbox; run in Linux CI. Could replace parts of
  tools/SpecFingerprint.lean + checks/RenameEquivalence.lean for theorem statements (definitions
  inside statements still need the closure fingerprint). `lake shake` (import minimization) ships too.

## W18 The round-kind × property matrix (why protocol-as-data pays)
- MEASURED (declaration-name heuristic over Work/ files; undercounts):
  kind            claims(R)  completeness(P)  soundness(I/S)  privacy(M)  codes(C)  budgets(V)
  front/ε/α        36d/338l      20d/86l        22d/251l     19d/179l      –        1d/8l
  λ                12d/60l        –              8d/158l        –          –       12d/51l
  η                22d/108l       5d/92l         4d/61l         –         4d/57l     –
  fold             28d/253l      16d/93l        10d/129l      5d/45l    11d/125l   2d/7l
  switch           10d/96l        7d/62l        13d/149l      9d/65l     7d/107l   4d/30l
  γ/blind           3d/31l       16d/119l        8d/89l       1d/13l     4d/75l     –
  terminal          2d/14l       17d/177l        8d/77l       4d/33l     4d/54l    5d/31l
  ≈3,600 lines carry a round-kind name, each kind spread over 4–6 property components.
- Interpretation: every round is described once per property (claim form, honest step, soundness
  step, privacy block, code lemma, budget row). A single round record (message type, challenge,
  update, reads, mask map, local error, local honest invariant) consumed by generic interpreters
  removes the per-property restatement; the per-round MATH (code bound, polynomial identity) stays.
- Status: pilot StageProgram/StageContract/HonestStageIOP/ObservedBlocks/ObservedVerifier cover each
  interpreter separately; no single record feeds all of them yet (RESUME acceptance test).

## W19 Committed verifier as a generic "authenticate a public read set" wrapper
- Where: Zook/Char2/CommittedVerifier.lean (202 raw lines; 115 live code lines, 1 dead, per liveness
  snapshot). Zook-specific parts: `oracles` (:18), `requested` (:21), `address` (:27, the round-kind →
  (oracle,row,col) map) and the call to `P01.verifier` in `verify` (:72). Generic parts: `batch`,
  `Opening`, `openedRow`, `claim`, `checked_of_verify`, `binding_break_of_verify`, `committed`,
  `honestOpening`, `honest_values`, `openedRow_honest`, `verify_honest` (≈110–130 lines, estimate by reading).
- Status: PARTIAL. pilot/ObservedCommitments.lean (147 lines) is the generic version over a read
  expression `e.reads` with `route` (requested/batch/Reply/claim/cell/checked/evaluate/honest/
  evaluate_honest/break_of_different_outputs); RESUME.md:260 lists the port (1,046 lines affected, with R00).
- Effect (estimate): moved ≈110–130 → z-lean VectorCommitment/Kilian layer; duplicates eliminated ≈110
  (Zook keeps ≈40 lines of address/requested + one instantiation); adapter ≈10–20 (Zook's `Proofs`
  table ↔ read expression). Client obligations saved for the next client: the whole commit/open/
  binding-break layer, ≈100+ lines. Reuse: any IOP compiled with Merkle/VC (Ligero, Blaze, WHIR, FRI).
- Risk: low. Must keep `verify` readable for auditors (it is in the audit surface).

## W20 Challenge-file audit pipeline (spec reduction + tooling)
- Where: the trusted statement today is TargetsRev2 + InterfacesRev2 (1,847 lines) plus the Work
  definitions they reach. The audit-surface measurement (W13) gives 662 constants / 1,550 lines actually
  reached by corollary_profileAll and the CommittedVerifier theorems. tools/SpecFingerprint.lean
  and scripts/CheckAxioms.lean exist.
- Technique: generate one `Challenge.lean` per client holding only the public statements and the
  closure of definitions they reference (proto/AuditSurface.lean already computes the closure). Check
  it with `#print axioms` + `lean4checker --fresh` in CI, and with `lake comparator` (Linux) or SafeVerify
  for releases (lit/audit_and_snark_formalizations.md #2–#4). Everything else (Rev2 card targets,
  readings, negative controls) moves out of the trusted path.
- Status: new as a pipeline; the measurement tool exists (proto/AuditSurface.lean).
- Effect (estimate): no proof lines saved. Audit reading drops from 1,847 spec lines to ≈1,550 reached
  lines, and further as W12/W18 generate the prover/verifier/simulator from shorter descriptions.
  The next client gets a template rather than a frozen-spec convention.
- Risk: comparator needs Linux; SafeVerify not tested here.

## W21 One probability carrier for clients: `IOPContract.prob`/`condProb` (ℚ counting)
- Where: z-lean Contract.lean:42,46 (prob/condProb; 122 uses in Zook, 89 in IOPKnowledge); seedProb
  (120 uses in LinearCodes, 13 in Zook); probEvent/probOverChallenges (sumcheck only); z-lean's own
  PMF/OracleComp in VectorCommitment/Kilian; VCVio `Pr{$ᵗ}` in Zook C03.lean:257 and I00.lean.
  Bridges: prob↔seedProb (ProbBridge.lean:24,78,87), prob→VCVio (I00.lean:58,74,80); product-coins ↔
  sequential `$ᵗ` is an empty section (I00.lean:88-92). (lit/probability_carriers.md §1.)
- MEASURED (agent, re-checked by me for AffineCertificate only): `decide +kernel`/`rfl` evaluate
  concrete `prob`/`condProb` values (scratchpad/prob/Dec.lean); `seedProb` does not (Dec2.lean).
  VCVio fc54dd3d is now measure-valued (ℝ≥0∞); Mathlib v4.35 deprecated PMF.uniformOfFintype.
- Technique: clients state everything in `prob`; seedProb stays internal to LinearCodes; probEvent
  retired; one optional bridge module to VCVio/ArkLib (≈40 lines moved from Zook I00) + missing
  product↔sequential bridge (≈20 lines, estimate).
- Status: PARTIAL (prob is already the contract carrier). Effect (estimate): moved ≈40, new ≈20,
  duplicates: retire probEvent; client obligation saved: no carrier conversions (C03 spends ≈200 lines
  on unit conversion with ArkLib, see W23). Reuse: every client.
- Risk: ArkLib's proximity-gap results are ENNReal/ℝ≥0; one conversion layer remains (W23).

## W22 Exact-law lemma pack for simulators (affine certificate B·S = A and friends)
- Where: HVZK proofs (M02/M05/M08); literature: lit/protocol_dsl.md (affine masking certificate),
  lit/probability_carriers.md §4.
- Existing on prob: prob_bijective (ProbBridge.lean:96), prob_comp_equiv, prob_masked_surjective
  (ProbBridge.lean:102), prob_joint_of_fiber, prob_map_eq, TriangularObservation.simulate.
- Missing (each ≤15 lines, estimate from the prototype): shift by a constant; product of
  independent uniforms; marginal of a uniform product; affine image uniform on a coset; the
  certificate "B∘S = A ⇒ law(Aw + Bρ) = law(Bρ)" (general, matrix B*S = A, public-coin form); finite
  union bound for prob.
- PROTOTYPE (MEASURED): proto/AffineCertificate.lean (96 lines; copied from scratchpad/prob) elaborates
  with no errors, warnings or sorry; standard axioms only (agent's report; I re-ran the elaboration
  at 17:45: clean). All are thin wrappers over existing z-lean lemmas.
- Effect: new library ≈70 lines; client obligation saved: a linear-masking HVZK argument becomes
  "exhibit S with B·S = A" (a matrix identity, often `decide`/`ext; simp`). Reuse: any masked
  sumcheck / Ligero-style ZK, Spartan+ZK, Libra-style masking.
- Risk: low.
- UPDATE 17:50: partly done by the concurrent session in pin 4865174 IOPKnowledge/SpotCheck.lean:
  prob_prod_eq_sum_div, prob_prod_fst/prob_prod_snd (product marginals), prob_const, linForm +
  linForm_surjective, prob_affine_eq_inv, query-tuple laws (prob_forall_mem, prob_pass_two,
  prob_zeta_*). Still missing vs the prototype: shift by a constant, coset image, the named affine
  certificate (B·S = A, matrix and public-coin forms), finite union bound.

## W23 Code layer: one CodeView, ArkLib bridge, retire unused z-lean LinearCodes
- Source: lit/code_layer.md (agent; line counts measured from source, savings estimated).
- Measured facts:
  - Zook's ArkLib-facing adapter is ≈539 code lines: C03 255 for a 4-line target, of which ≈200
    convert units (absolute ℕ radius + ℚ count vs ArkLib relative ℝ≥0 radius + ENNReal); C07 121
    (Berlekamp–Welch) + 96 (coefficient recovery); C01 ≈59; C02 77; C00 35.
  - z-lean LinearCodes: 12,470 physical / 8,047 code lines; Zook uses ≈1,023 (NovelBasis*,
    CodeSampling, Uniform, SuffixMask, seedProb); ≈6,530 code lines have no client (MCA, RS, the
    LinearCode class, InterleavedDistance, examples).
  - z-lean MCA_unique_decoding_bound duplicates ArkLib isMCAGenerator_of_isMDSGenerator
    (MDSGenerator.lean:878) with an ArkLib bound at least as tight.
- Technique: Mathlib-only `CodeView F ι K := ⟨gen⟩` with enc/encI/Close/agree/decSpec and
  capabilities as Props (Inj, UniqueDec, CA, PadSurj); an optional ArkLib bridge (`IsRS α`,
  uniqueDec_of_isRS, ca_of_isRS, bwDecoder_DC); untested cheaper route through ArkLib DG25
  `e_ε_correlatedAgreementAffineLinesNat` (absolute radius + count), estimated −60–80 more in C03.
- Effect (estimate, agent): moved ≈520–560; library added ≈450–550; Zook no-consumer code deleted
  ≈150; duplicates deleted ≈60–80; adapter remaining ≈60–90 (Zook) + ≈60 (bridge); net C00–C09
  (1,909 lines) −750 to −900. z-lean retirement ≈6,530 (≈6,900 with Algebraic).
- Status: new as a design (C01 design note in RESUME); backlog C05 (generic interleaved distance)
  should close (ArkLib minDist_interleavedCodeSet).
- Decision for the user: retire z-lean MCA/RS/class/InterleavedDistance (public-good library
  scope), and where novel-basis code lives (z-lean, CompPoly and ArkLib-Binius-via-CompPoly all
  have a copy).

## W24 Verbatim duplicates of library facts (small, measured by reading)
- C06.prob_mono = IOPKnowledge.Conditioning.prob_mono (verbatim; confirmed by me, C06.lean:59 vs
  Conditioning.lean:39). Others from lit/code_layer.md §5 (agent): C06.prob_of_never → z-lean
  prob_eq_zero_iff; C03.mem_projected_iff → ArkLib mem_projectedCodeSubmod_iff;
  C02.hammingDist_col_le, C07.colDist_le_of_close → Mathlib hammingDist_comp_le_hammingDist;
  C02.disagreeRows_comm/triangle (already one-line wrappers of hammingDist_comm/triangle);
  C07.close_one_iff → ArkLib hammingDist_fin_one; C05.enc_sub, C05.encInter_lin,
  C09.blinderLin_holds, foldEnc_holds → one linear map. C00 §3–5,7 (≈140 lines) and C02.u_of_rs:
  no consumer outside their own files. C07 module doc advertises nonexistent SolverSpec/decoderWith.
- Effect: ≈40–80 lines duplicates + ≈140 dead (estimate). Technique for CI: `tryAtEachStep`/`exact?`
  pass to flag lemmas that duplicate library facts (lit/agent_friendly_design.md rule 10).

## W25 Library governance rules from agent-oriented proof engineering
- Source: lit/agent_friendly_design.md (47 entries; agent). Rules with evidence that apply here:
  1. One small frozen statement file is the only human-reviewed artifact (seL4 spec 4,900 vs 200,000
     proof lines ≈2.5%; Zook ≈9% by the agent's count) — same as W20.
  2. Statement tests ship with each security definition: non-vacuity witness and a known-bad
     protocol that must fail (Zook already has negative controls; W15 counts 838 dead lines of them —
     they are statement tests, keep them but outside the trusted path).
  3. Keep helper chains shallow: agent success drops with helper depth (VeriSoftBench 38%→21%; Vero
     83.9%→50.6% at depth ≥4) — argues against W05's "inline everything" and for named mid-level lemmas.
  4. Curate, do not accumulate: admit a library lemma after ≥3 uses (curated 5,940-decl library 85% vs
     merged 17,145-decl 65%).
  5. CI gates: statement match, axiom allowlist, lean4checker, no sorry, no raised heartbeats
     (Zook: 0 maxHeartbeats overrides today, measured by grep), dead-code and duplicate detection.
  6. ArkLib already ships AGENTS.md/CONTRIBUTING.md/docs/skills/discharge-lemmas.md with an
     audit–freeze–discharge–verify workflow; adopt rather than invent.
- Status: partly practiced (frozen spec, negative controls, CheckAxioms). Effect: process, not lines.

## W26 Lean module system for the library API (`module` + `@[expose]` only on contract definitions)
- Where: z-lean (all modules); Zook's 305 `unfold` calls (grep, Work + Char2, pre-session), most
  frequent targets foldIdx 22, Shape.S 18, LevelShape.K 14, disagreeRows 10, switchIdx 9, Shape.K2 9,
  prob 8, Shape.levelAt 8 (measured by grep).
- Technique: Lean 4 `module` files; only definitions whose unfolding is part of the contract get
  `@[expose]`; clients use API lemmas (`foldIdx_eq`, `prob_def`) instead of `unfold`. Proof/doc edits
  no longer trigger downstream rebuilds (lit/proof_engineering.md entry on modules).
- Status: new. Effect: no direct line saving (estimate: the 65 index unfolds become `idx` calls, W04);
  removes the fragile-unfold class and shrinks the surface agents see. Cost: a one-time pass over
  z-lean; Mathlib-style `simp` API lemmas must exist first.
- Risk: medium (module system interaction with `decide +kernel` on profile tables must be checked:
  kernel reduction of non-exposed definitions).

## W27 `@[simps]`/`abbrev` for projection lemmas; `decide +kernel` tables for profile facts
- Where: 180 Zook theorems whose whole proof is rfl / `simp only [...]` / `unfold` / `decide`
  (483 lines; declaration parser, pre-session): 43 pure `rfl` (113 lines), 50 `decide` (114 lines),
  87 simp/unfold-only (≈256 lines).
- Technique: `@[simps]` on stage/record definitions generates the projection lemmas the 43 rfl theorems
  state by hand; profile `decide` facts collapse into one table per profile checked by
  `decide +kernel` (W06/W15: most profile readings are dead anyway).
- Status: new. Effect (estimate): duplicates eliminated ≈80–110 of the 113 rfl lines; ≈60–90 of the
  decide lines merge into tables; the simp-only lemmas stay (they are the simp API) unless dead.
  Adapter: `@[simps]` attributes, ≈1 line per record. Reuse: any client with stage records.
- Risk: low; `@[simps]` names differ from the hand names, so callers need renaming.
- LIVENESS CHECK (17:48, same snapshot): pure-rfl theorems 47 live / 66 dead lines; `decide`
  theorems 0 live / 109 dead. So `@[simps]` saves at most ≈40–47 live lines, and the decide facts are
  a W15 deletion, not a table refactor. Downgraded: low value for Zook; keep as a library convention.

## Note on W14 (added 17:46)
- ArkLib also has the error-ledger summation: `sum_seqComposeChallengeIdxToSigma`
  (ProtocolSpec/SeqCompose.lean:700; lit/arklib_client_study.md), "High for the summation; the
  concrete profile numbers remain client code".

## Note on W14 (added 17:49): co-import measured
- proto/CoImport.lean: `import ArkLib.OracleReduction.Security.BadEvents` + `IOPKnowledge.ClaimChain`
  + `IOPKnowledge.Query` elaborates; `Verifier.rbrSoundness_of_badEvents` (namespace `Verifier`,
  BadEvents.lean:149) and `IOPContract.IOP` both resolve. A bridge module is technically possible now.
- proto/CoImport3.lean: ArkLib BadEvents + z-lean `VectorCommitment.Properties.Probability.RandomOracle`
  FAILS: "environment already contains 'OracleSpec' from VCVio.OracleComp.OracleSpec" (z-lean
  RandomOracle.lean:85 declares `structure OracleSpec` at root). Measured hazard: namespace z-lean's
  OracleSpec/OracleComp/QueryLog before any client imports both (cost: a rename pass in z-lean
  VectorCommitment/Kilian; no proof changes expected, estimate).

## Concurrent work log (continued)
- 17:39 pin ff99c8c: IOPKnowledge/Encoding (Lift upstreamed, W09), Model (generic capstone record),
  MaskCoordinates (blocks Equiv, shear).
- 17:48 pin 4865174: IOPKnowledge/SpotCheck (214), PolynomialTest (105), LinearCodes/
  GradedCoefficients (102). My `lake env lean` calls made lake sync .lake/packages/sumcheck to each
  new manifest rev (17:39 ff99c8c, 17:49 4865174); no source file was changed by me.
- pin c5f0499 (seen 18:16): IOPKnowledge/AffineOpening (61) consumed by C05 (`measurement_cert`,
  `gamma_count` -> `gammaRoot_holds`); IOPKnowledge/ObservableHistory (131) consumed by M02
  (history/answersOfHistory/fillOf/run_history become 1-line shims; M02 diff vs HEAD +10/-117,
  C05 +48/-47; C05.target, dead in the snapshot, deleted).

## W28 Automation baseline: how much does hint-free automation close? (measured, negative)
- Method (17:55): for every theorem in the 75 Zook modules with oleans (1,470 theorems, from
  proto/liveness.tsv), elaborate `example : type_of% @T := by intros; first | rfl | omega | decide |
  (simp_all; done) | grind` with maxHeartbeats 40000 (proto/auto_gen.py, auto_score.py; results
  proto/auto_sweep.txt; run time 96 s).
- Result: 162 / 1,470 statements closed (11%). Of these 50 are live (147 code lines) and 112 dead
  (273 lines). By module: Profiles 25, R1CSIndex 12, Control 12, Bsm2 11, R1CSBridge 10, V01 8,
  V04All 8, I02 6. Size: 123 of the 162 are ≤3-line lemmas. For I02+P02 alone: 7 / 98 (16 lines).
- Reading: Zook's 771 ≤5-line theorems are NOT generic glue that out-of-the-box automation
  re-derives; they encode facts about Zook's own definitions. So any saving from automation
  depends on the library shipping annotated definitions (`@[grind =]`/`@[simp]` stage equations,
  W03/W04/W26), and on representation changes (W01, W18), not on "just use grind". This lowers the
  confidence of the proof_engineering/agent_friendly claim "automation closes small steps so glue
  never gets a name" for this codebase.
- Upper bound on immediate deletion: ≤147 live lines could be replaced by hint-free automation at
  call sites; realistically less, since callers use these lemmas as rewrite rules.
- FOLLOW-UP (18:06): simulate an annotated library. For each theorem, pass the non-reducible,
  non-projection Zook definitions named in its statement as hints: `simp_all [defs]` / `grind [defs]`
  (proto/Hints.lean extracts them; proto/auto_gen_hinted.py; results proto/auto_sweep_hinted.txt;
  run time 4 min 18 s). Result: 310 / 1,470 closed (21%); live 157 theorems / 592 code lines.
  Newly closed vs hint-free: 151 theorems, 107 live, 445 live lines (R00 12, P02 11, M01 9, M02 9,
  I06 7, S02 7, R07 5 …). About 40 examples still fail on hint errors (reducible P02.HV,
  P05.zookVerifier …), so the true figure is slightly higher.
- Conclusion: statement-level definition hints roughly double what automation closes, but ≈79% of
  theorem statements still need their human-written proof. Ceiling for "delete the lemma, call
  grind at the use site": ≈590 live lines (6% of the 9,608 live lines), and lower in practice,
  because many of these lemmas serve as rewrite rules for larger proofs. The big savings must come
  from representation (W01, W18, W08 Equiv reindexing), not from automation alone.

## W29 A third held-out client for the code/commitment layers (measurement method)
- Existing held-out clients (planning/reusable-lean/heldout): H01 triple-product sumcheck (proof
  180–297 lines; accepted in results.json) and H02 masked batched sum (166 lines: completeness,
  RBR KS 1/|F| via ClaimChain, full-view HVZK error 0 via ProbBridge.prob_bijective +
  JointLaw.prob_joint_of_fiber, negative control).
- Checked by reading (18:07): the modules the concurrent session added in pins e37bbcb..4865174
  (Stages, EncodedFold, TriangularObservation, Encoding, Model, MaskCoordinates, SpotCheck,
  PolynomialTest, GradedCoefficients) give H02 no meaningful shortcut. Its only candidate,
  `batch_bound` (17 lines), would need SpotCheck.prob_affine_eq_inv, which is stated over challenge
  vectors with an `= 0` event and would need a conversion as long as the saving. H02 is already
  library-shaped.
- Gap: no held-out client exercises the layers where the new library mass is: encoded rows, a fold
  through a code, Merkle/VC commitment with spot-checked columns (CodeSampling, SpotCheck,
  EncodedFold, VCContract), Encoding pullback, the Model capstone record.
- Technique: freeze an H03 spec before the next library round. Suggested shape: a Ligero/Brakedown-
  style one-fold IOP for a linear relation over a generic field, with an RS code via ArkLib, t
  spot-checked columns, the committed verifier through VCContract, and HVZK by a masking row. It
  states the same four properties in the IOPContract model, plus a negative control.
  Measure the proof size against the RESUME budget categories.
- Status: new (proposal). Effect: none on Zook. It turns "next-client savings" from an estimate into
  a measurement. Cost: one frozen spec (≈100–150 lines, written by the lead/user, not by a solver).
- 17:56 pin c5f0499: IOPKnowledge/AffineOpening (61: Observation, Certificate, Certificate.add/count)
  and IOPKnowledge/ObservableHistory (131: Entry, roundEntries, history, entryAnswer,
  answersOfHistory, fillOf, agreeOn_fill, run_history). ObservableHistory is M02's projection layer
  moved upstream; working-tree M02 now imports it. CAUTION: in my 16:31 liveness snapshot that layer
  was unreachable from the public theorems (W12 correction). Unless the working tree now routes
  HVZK through it, this moves dead code into the library ("moving is not compression"; RESUME rule).
  Re-run proto/Liveness.lean after the next build to check.
- Working-tree consumers of the new modules (grep 18:09): C04 SpotCheck (exports prob_zeta_eq/le),
  C05 AffineOpening, C06 EncodedFold.Code/count + SpotCheck.paired, C07 GradedCoefficients
  (triCoeffs), R02 PolynomialTest, M01 MaskCoordinates, M02 ObservableHistory, M05
  TriangularObservation.simulate, FoldProtocol/FrontProtocol Stages. So the concurrent session is
  executing parts of W07, W08 (coin side), W09, W22 (SpotCheck affine law only; AffineOpening is soundness-side, see W30) and W23/W24.

## W30 Liveness of the c5f0499 moves (measured 18:17 on the 15:56 olean snapshot + grep of today's source)
- **AffineOpening: used.** `C05.gammaRoot_holds` is live (liveness.tsv live=1) and now goes through
  `gamma_count`/`measurement_cert`, which build `AffineOpening.Certificate`. CORRECTION (18:24, by
  reading AffineOpening.lean): this is a soundness-side counting certificate. A blinded linear
  measurement under a common random scalar is either one affine function or has ≤ e bad challenges,
  closed under addition. It is NOT W22's simulator law B·S = A, which is still missing from z-lean. Effect: moved ≈45 lines [M, diff],
  duplicates eliminated 0, adapter ≈20 lines (`measurement`, `measurement_good`) [M, by reading],
  client obligations saved: none yet (one client).
- **ObservableHistory: moved code that the capstone does not reach.** In the snapshot every M02 history
  declaration was dead: `Entry`, `history`, `fillOf`, `agreeOn_fill`, `run_history`, `projectView`,
  `view_eq_projectView`, `simOf_eq_projectView` all live=0. Today's source adds no consumer outside M02:
  M03 only `open`s the names (line 52) and mentions them in a docstring; P04/M07 mention them in comments.
  Effect: moved ≈117 lines [M], obligations saved 0, and the library gained 131 lines whose only
  client is a dead layer.
  - Caveat: the oleans predate the move. A rebuild plus a rerun of Liveness.lean would confirm this.
- **Decision for the user:** either wire ObservableHistory into the HVZK proof (W12: HVZK from the
  answer law, which is what it was written for) or delete the M02 layer and treat the z-lean module as
  having no client. As it stands it violates the "library examples are non-trivial / used" rule.

## W31 Next-client test on z-lean Stages (measured 18:19)
- proto/FoldClient.lean: Stages compiled into scratch from the pin (8.97 s); the client elaborates
  in 2.19 s and `#print axioms` gives only propext/Classical.choice/Quot.sound.
- Size: 62 code lines = 36 math + 17 glue + 9 header/namespace. The glue is the Claim (3), fold
  definitions (5), the Reduction record (8) and the protocol plus certified (4).
- Coverage on the pin: per-round conditional soundness for every position (`Block.certified`).
  Missing on the pin, present in pilot: flattening plus `compiled_knowledge` (StageContract 197,
  StageIOP 55). Missing everywhere: completeness, HVZK and the query bound for a Block (the pilots
  HonestStageIOP/ObservedBlocks/ObservedVerifier cover these separately and are not wired to Block).
- Caveat: a toy. It has no prover messages (Msg = Unit) and fixed-length state, so it does not
  exercise message-dependent claims or dependent state sizes. foreach exists for the latter but is
  untested here.
- 18:21, second client proto/SumcheckRound.lean (one sumcheck round with a prover message g, degree
  check, claim h(0)+h(1)=v reduced to h(r)=g(r)): 45 code lines = 17 math (the bad set has ≤ d points,
  through z-lean `FiberConditioning.card_fiber_le_natDegree`) + 20 glue (claims 8, verifier update 2,
  Reduction record and certified 10) + header. Standard axioms only, 1.9 s.
- **Interface gap found (measured by writing the client):** `Reduction.advance` is total, with no
  reject outcome. A failed verifier check must be encoded as an output state that is false by
  construction, here `(h, r, h(r)+1)`, which relies on `1 ≠ 0`. Every client with a verifier check
  repeats this.
  - Proposed fix: either `advance : A.State → Msg → Rand → Option B.State`, with `none` read as
    `valid = false`, or a library `Claim.withReject` that adds a sink state. Library cost ≈15 lines
    [E]; the client saves 1–3 lines per checking round and avoids a soundness-relevant encoding trick.
- 18:21 fix prototyped: proto/Reject.lean (19 lines: `Claim.withReject`, `checked`,
  `prob_checked_le`) elaborates; proto/SumcheckRound2.lean, the same client on it, elaborates on the
  first try. Client 45 → 41 lines [M]; the false-claim trick and the empty-branch proof are gone.
  Library adapter 19 lines [M]. Break-even is about 5 checking rounds, and every IOP client has them.
- 18:22, third client proto/HalvingFold.lean: the fold with state size 2^(n-j) at stage j, built
  with `Block.foreach` (Zook's halving-fold shape). It elaborated on the first try, standard axioms
  only. It is 66 code lines against 62 for the fixed-size version. The dependent sizes cost 4 lines:
  the stage arithmetic `2^(n-j) ≤ 2·2^(n-(j+1))`, discharged by `omega` after a `pow_succ` rewrite.
  - Ergonomic note: the composed protocol's end type is `claim (2^(n-n))`, not `claim 1`, because
    `n - n` is not definitionally `0` for a variable `n`. A client that needs the final claim at
    size 1 needs a cast. A library `Block.castEnd (h : B = B')` with a `run` lemma would cover it
    (≈10 lines [E]).
  - Conclusion for F01 [M]: on the soundness side, the Stages interface carries three different
    round shapes (fixed state, prover message plus check, dependent sizes) at 17–20 glue lines per
    client. Each client's math is 17–36 lines and needs no library-specific restatement. The
    remaining client cost sits in the missing layers (schedule bound, completeness, HVZK, reads),
    not in Stages itself.
- 18:25 cast gap closed: proto/CastEnd.lean (`Block.castEnd`, `castEnd_rfl`, `length_castEnd`,
  `certified_castEnd`; 10 code lines) elaborates; proto/HalvingFoldEnd.lean gives
  `protocol1 : Block (claim F (2^n)) (claim F 1)` and its length in 4 client lines [M]. (The
  HalvingFoldEnd import `HalvingFoldMod` is HalvingFold.lean compiled under that module name.)
- Library additions the three client tests ask for, all prototyped: Reject (19) + CastEnd (10) =
  29 lines [M]. Plus upstreaming the pilot schedule/completeness/reads layers: StageContract 197,
  StageIOP 55, HonestStageIOP 62, ObservedVerifier 70 = 384 lines [M, wc], already written.

## W32 First end-to-end instantiation of the pilot IOP compiler (measured 18:32)
- Fact [M, grep 18:28]: no file in bizook, the pilots or the z-lean pin instantiated
  `StageContract.compiled_knowledge`, `StageIOP.Authoring.knowledge/queries` or
  `HonestStageIOP.LocalProver.complete`; only their definitions existed.
- proto/E2EFold.lean: the fold test as a public-coin IOPContract IOP. Round 1 sends the oracle f,
  then two fold rounds (n = 2, concrete). Relation `w = x`. The pilot layers (CausalRounds,
  StageProgram, StageContract, ObservedVerifier, StageIOP, HonestStageIOP) compiled unchanged against
  the c5f0499 Stages, in scratch.
- Proved, standard axioms only, 3.3 s: `complete` (perfect completeness), `knowledge`
  (z-lean `KnowledgeSoundWith` with the named first-message extractor; per-round error read off the
  AST), `queries` (query complexity `len`).
- Size: 104 code lines on top of FoldClient's 62 (the shared math).
  - Claims, row 0 and block: 14. `len`/`Rnd`: 4. Layout record: 17. Final read expression: 6.
  - Honest prover, FinalLaw, queries, invariant and completeness: 37. Knowledge: 4.
  - Cursor lemmas (`drop_done`, `drop_add`, `cursor_past`, `msg_past`, `rand_past`): 14. These are
    library material.
  - So a toy client gets the three IOP properties for ≈166 lines in total, ≈90 of them glue.
- What worked without effort: FinalLaw by `rfl`. The first-round premise is FoldClient's
  `round_sound` up to definitional unfolding. The query bound is one line.
- Friction found (each a library item):
  1. Past-the-end cursors: `Layout` must be total in j, but `(p.cursor (j+3)).head.Rand` does not
     reduce for a variable j. That forces the drop lemmas plus `cast`. Fix: library lemmas
     `Cursor.drop_add`, `drop_done` and `Block.cursor_ge_length` (≈14 lines [M]), or a `Layout`
     defined only for j < length.
  2. Elaboration order: passing `(law := …)` by name inside `refine` hit a 200k-heartbeat isDefEq
     timeout. With `?law`, closed afterwards, the whole file elaborates in 3.3 s. Fix: reorder LocalProver.complete's arguments
     or state `law` last.
  3. Completeness needs one case per round (3 cases here). For a variable n that becomes an
     induction over repeatBlock cursors; tested 18:37, see W33.
  4. No ZK: Authoring has no HVZK path (ObservedBlocks is not wired to Block).

## W33 Variable-length loop end to end (measured 18:37)
- proto/E2EFoldVar.lean: the same fold IOP with n fold rounds, n a variable. Proves `finalLaw`,
  `complete`, `queries` and `knowledge` (z-lean KnowledgeSoundWith with named extractor), standard
  axioms only, ≈2–5 s per run.
- Generic support written for it, proto/RepCursor.lean (37 lines, library material, compiled first
  try): `Schedule.rep`, `rep_append`, `Block.schedule_repeat`, `Block.length_repeat`,
  `Cursor.drop_add`, `Cursor.drop_rep`.
- Client size 163 lines (vs 104 for n = 2) on top of the 62-line math file. Sections:
  - claims/row0/block 19; cursor facts 14; layout 14 (casts for the challenge type, which is F
    before the end and Unit after);
  - transport lemmas `head_advance` + `valid_cast` 12 (generic once generalized over the row; each is
    `subst h; rfl`);
  - iteration helpers 9; FinalLaw via `evalS` (cursor-indexed state, cast to the claim state, equals
    the iterated fold) + `chain_eq` 36; final read, honest prover and author 25; completeness 29;
    knowledge 4.
- Lessons [M]:
  1. The cursor-indexed compiler is usable for variable-length loops, but the client pays ≈60 lines
     of cast transport (cursor facts, transport lemmas, the cast parts of evalS/complete). The
     pattern is fixed: rewrite the cursor to `⟨claim, more row t⟩`, then `subst; rfl`. So it belongs
     in the library: a theorem "chain (compile) at j+1, transported = Schedule.run of the first j+1
     rows" would let clients reason by structural recursion (cslib-frontier makes the same design
     point, lit/gap_sweep.md).
  2. `rw` fails on goals whose implicit `Stmt` was inferred as `claim0.State` rather than
     `Fin N → F`, which are defeq but not syntactically equal. `refine (congrArg _ lemma).trans ?_`
     works. Library statements should fix `Stmt` explicitly.
  3. Inv must not pattern-match on j, because `p.length` is not a numeral for variable n. Using
     `(j = 0 → HEq s x)` inside one predicate works.
- Library additions the end-to-end tests ask for [M sizes]: RepCursor 37 + Reject 19 + CastEnd 10,
  plus the pilot layers (384). Generalizing head_advance/valid_cast and adding chain_eq_run is
  ≈40–60 lines [E]. That would cut this client's 163 lines to ≈100 [E].

## Concurrent work log (continued, 18:40)
- Pin aa6e6fd1 (lakefile.toml:27 and lake-manifest.json): 2 commits after c5f0499 on GitHub
  z-tech/z-lean (committed 17:34Z). New: IOPKnowledge/CubicConstraint (54), MonotoneSearch (63),
  PrefixScan (31; `projects` = one-step simulation, F14), Stages +24 (`Application.testPair`),
  Folding +14, LinearCodes/CoordinateSplit (27), QueryBudget (53), RowAgreement (89). It is not in
  .lake/packages/sumcheck yet; my next `lake env` call would sync it. My scratch prototypes were built
  on c5f0499's Stages, which aa6e6fd1 only extends (testPair), so they stay valid.

## W34 HVZK path for the stage compiler and a full `Fulfils` contract (measured 18:43)
- proto/HVZK.lean (24 lines incl. header; theorem ≈15): `Block.Authoring.hvzk`. If, for every
  challenge vector ρ, the honest read answers have the same law as `sim x ρ y` (y uniform), then
  `a.toIOP.ZeroKnowledge R (fun _ => 0)`. The simulator samples ρ itself. The proof is
  `JointLaw.prob_joint_of_fiber` plus `abs_nonpos_iff`. This is W12's "HVZK from the answer law"
  for compiled read expressions; it makes the dead M02/ObservableHistory route unnecessary for
  new clients.
- proto/E2EContract.lean (14 lines): `E2E.fulfils`, the full z-lean contract
  `(author F N).toIOP.Fulfils (w = x) κ 0 len` for the toy fold IOP (n = 2): completeness, RBR KS with
  named extractor, HVZK, queries. Standard axioms only. The HVZK is trivial (the relation makes the
  witness public; the simulator replays the honest answers on x). This is the first `Fulfils` instance
  produced through the stage compiler [M].
- proto/MaskedOpen.lean (59 lines, a separate one-round IOP; prover sends w + c, c uniform, the
  verifier reads every cell): the HVZK theorem is 8 lines, one translation bijection
  (`prob_comp_equiv (Equiv.addLeft w)`) plus unfolding [M]. It again needed the 9-line past-the-end
  cursor workaround (W32 friction 1), now seen in every end-to-end client.
- Effect on F01: the pilot layers + Reject + CastEnd + RepCursor + HVZK give all four contract
  properties for a client. Library additions measured: 384 (pilots) + 19 + 10 + 37 + 24 = 474 lines,
  all prototyped, compiling on c5f0499 [M].

## W35 Independent cross-check of the dead-code measurement (measured 18:47)
- proto/ZookClosure.lean: GordieHowe's scripts/ProofClosure.lean (Apache-2.0, Sharp & Grubbs; read in
  full before running; it only reads the environment and prints), adapted to Zook's eight public
  roots and the Zook/Review/Upstreaming prefixes. Run with `lean` directly on the saved LEAN_PATH,
  with no lake call and no package sync, on the same 15:56–16:31 oleans. 118 s. Output proto/closure.tsv.
- Result: 1,479 of 2,485 user-facing declarations used; 1,006 unused; 5,412 physical lines of unused
  declarations (ranges include docstrings and blank lines; my 4,320 figure counts code lines only).
- Agreement with proto/liveness.tsv: 2,425 of the 2,428 names both list (99.9%). No declaration that
  ProofClosure calls unused is live in mine. Three that mine calls dead it calls used (`G06R2.I04.access`,
  `instReprRoundKind.repr`, `G06R2.Profiles.smr24`). Its `owner` map counts a declaration as used when
  only a generated constant of it is reached, which is the conservative choice. 39 extra unused names
  are match splitters (10 lines).
- Consequence for F03: the measurement is confirmed by an independent tool. For the CI gate, adopt
  ProofClosure's design (owner mapping, per-module report) instead of my ad hoc Liveness.lean.

## W36 Generic transport for "head row + repeated row" (measured 18:50)
- proto/HeadRepeat.lean (80 code lines, library material, compiled on the first or second try):
  for `block row0 a n = seq (atom row0) (repeatBlock (atom a) n)` it supplies `length`,
  `cursor_succ`, the state/msg/rand type equations, `step_cast`/`advance` (one transported step),
  `valid_cast`/`valid`, a layout builder from per-row decoders and coin equivalences, a cast-free
  `run`, and `eval_run` / `valid_run` ("the compiled program, transported, is the cast-free run").
- proto/E2EFoldVar2.lean: the variable-n fold IOP rewritten on it. 106 code lines against 162 for
  E2EFoldVar (same counter) [M]; `cast` occurrences 13 → 4 (completeness only). Standard axioms only.
  The FinalLaw is now `valid_run` + a cast-free `run_eq` induction.
- So the W33 estimate (≈100) was close: 56 client lines saved for 80 generic lines. The library
  pays back from the second client with this shape (sumcheck rounds, fold rounds, query rounds all
  have it).
- Still manual in the client: the completeness step for repeated rows (the 4 casts). A generic
  `HeadRepeat.complete` taking an invariant on `C.State` preserved by `a.advance` with the honest
  message would remove ≈15 more lines [E].

## W37 Calibration: z-lean's own sumcheck vs other formalizations (measured 18:51, wc on the pin)
- z-lean SumcheckProtocol (pin c5f0499): Src 1,202 + Properties/Theorems 830 + Lemmas 4,248 + Events 183
  ≈ 6,460 physical lines for completeness + soundness of the symbolic sumcheck over computable
  CMvPolynomial (plus IP/ 1,245 for #SAT and inner product; the multilinear prover and bridge are
  1,521). It does not use IOPKnowledge's Stages/ClaimChain; only SoundnessLemmas/AgreementBridge touch
  IOPKnowledge.
- cslib-frontier: 322 lines for LFKN sumcheck on a 752 + 432-line generic layer [A]. Isabelle AFP:
  ≈1,050 generic + ≈640 instance [A].
- Reading: much of z-lean's size is representation cost (CMvPolynomial lemmas, Eval 529, Degree 483,
  Hypercube 381). A sumcheck on Stages/HeadRepeat against an abstract round-polynomial interface
  would be the second library client, and a direct size comparison. Attempted next (W38).

## W38 Second library client: sumcheck as an IOP on the stage layer (measured 18:56)
- proto/SumcheckIOP.lean: the m+1-round sumcheck with degree bound d as a public-coin IOPContract IOP.
  The statement is the claimed sum, the messages are d+1 coefficients per round, and the polynomial is
  abstracted as `Oracle` (honest round polynomials with degree, locality, start, step and last laws;
  the Isabelle AFP pattern, lit/gap_sweep.md #6).
- Proves: `complete` (perfect completeness), `knowledge` (KnowledgeSoundWith with extractor, per-round
  error d/|F| from the AST), `queries` (d+1 per round). Standard axioms only; 2–5 s.
- Size: 176 code lines. Interface 10; claim and advance 12; round soundness math + row record 42;
  IOP layout/decision/FinalLaw 22; honest prover, FinalLaw, queries, knowledge 22; completeness 60.
  HeadRepeat grew to 86 lines (added `message_cast`/`challenge_cast`, which this client needed).
- Comparison (same scope: completeness + soundness):
  - z-lean SumcheckProtocol ≈6,460 lines (computable CMvPolynomial, W37);
  - cslib-frontier 322 (concrete polynomials, on a 1,184-line generic layer) [A];
  - Isabelle AFP ≈1,050 generic + ≈640 instance [A];
  - here 176 + an `Oracle` instance for MvPolynomial that is NOT written (Isabelle's instance is
    ≈640; estimate 150–300 in Lean/Mathlib [E]).
- Friction (same as W32/W33): `rw` fails across defeq-but-not-syntactic types (`(claim O).State` vs
  `Option …`, `layout O` abbrev). `congr 1` + `exact` with explicit `(Msg := …) (Rand := …)` works.
  Completeness is the largest part (60 lines); a generic `HeadRepeat.complete` would cut it [E ≈30].
- Meaning for F01 [M]: a second, real protocol fits the stage layer with no change to the pilot
  layers or HeadRepeat beyond two cast lemmas. Its glue (layout, decision, FinalLaw, knowledge) is
  ≈45 lines.

## W39 Generic completeness for "head row + repeated row" (measured 19:00)
- proto/HeadRepeat.lean grows from 86 to 128 code lines [M]. It now adds `inv` and `complete`. The
  client supplies an invariant on the head claim's state (`I0`) and one on the row claim's state per
  round (`I k`). It proves four cast-free facts: initial, the head step, the repeated step
  (`a.advance` with the honest decoded message) and finish. The lemma does the cursor transport
  through `advance`, `message_cast`, `challenge_cast` and `valid`.
- Effect on the two clients (same counter as W33/W36: nonblank, noncomment code lines) [M]:
  - SumcheckIOP 174 → 146 (proto/SumcheckIOP2.lean): `tstep`, `valid_any` and the cast-carrying
    `Inv` are gone. One cast-free `pstep` lemma serves both the head and the repeated step. `cast`
    occurrences 9 → 2.
  - E2EFoldVar2 106 → 88 (proto/E2EFoldVar3.lean): completeness is one term of 9 lines. `cast`
    occurrences 5 → 1.
  - 46 client lines saved for 42 library lines: the lemma pays back at two clients and is net
    positive from the third. Standard axioms only (checked with #print axioms on both `complete`s).
- Running total for the head-repeat family, against the cast-per-client baseline (E2EFoldVar,
  162 lines) [M]: a variable-n fold IOP is now 88 lines, a sumcheck IOP 146 lines, on 128 + 37
  (RepCursor) library lines.
- Lesson (applies to F01's upstream plan): every glue piece that carries a cursor-indexed type
  belongs in the library as a pair: a transport lemma, plus a theorem stated over the row's own types.
  Clients then never name `(p.cursor j).input.State`.

## W40 The sumcheck client made concrete: an MvPolynomial instance of `Oracle` (measured 19:09)
- proto/SumcheckMv.lean, 148 code lines (188 physical) [M], against the W38 estimate of 150–300.
  For `p : MvPolynomial (Fin (m+1)) F` with every `degreeOf i p ≤ d`:
  - the round polynomial is a partial hypercube sum. It is defined by structural recursion on the
    number of variables left to sum (`HP`/`H`, one coordinate overwrite per step), so no Finset
    bijection is needed for the five `Oracle` laws;
  - `deg` comes from a 20-line `natDegree_aeval` (`as_sum` + `aeval_monomial` + `monomial_le_degreeOf`);
  - `start`/`step`/`last` follow from `eval_HP` (evaluation commutes with the recursion) and
    `H_congr` (the sum depends only on the coordinates not yet summed). Each is a 3-line proof;
  - `total_eq` [M]: the claimed sum is `∑ b : Fin (m+1) → Bool, eval (bit ∘ b) p`. 35 lines, one
    `Fin.consEquiv` step per variable. `complete_hypercube` states completeness with the relation
    written that way.
  - `SCMv.knowledge`, `SCMv.complete_hypercube`, `SCMv.total_eq`: standard axioms only. Compiles in
    about 3 s.
- Whole sumcheck, client side: 146 (IOP on HeadRepeat, SumcheckIOP2) + 148 (polynomial instance) =
  294 code lines, 376 physical [M]. Generic layers underneath: HeadRepeat 128 + RepCursor 37 + pilots
  384, plus pin Stages.
- Comparison, same scope (completeness + round-by-round soundness of sumcheck over a multivariate
  polynomial):
  - z-lean SumcheckProtocol ≈6,460 physical lines [M, W37];
  - cslib-frontier 322 on a 1,184-line layer [A];
  - Isabelle AFP ≈1,050 + ≈640 [A].
  - Caveats: z-lean's is computable (CMvPolynomial) and states its soundness through its own event
    lemmas. Mine is noncomputable Mathlib MvPolynomial, with the error read from the stage AST. The
    ≈20× gap is mostly representation cost plus the absence of a stage layer, not a difference in
    the property proved [E].
- Consequence: F22's open estimate is closed. Re-basing z-lean's sumcheck on the stage layer is
  ≈300 client lines plus a decision on CMvPolynomial: keep it as a computable refinement
  proved equal to the Mathlib evaluation, or drop it.

## Concurrent log: pin c10fa0e4 (seen 19:10)
- lake-manifest.json now pins sumcheck at c10fa0e4. It is on GitHub z-tech/z-lean, not yet in
  .lake/packages/sumcheck (still c5f0499). There are four commits after aa6e6fd1 (17:42Z–18:07Z):
  - IOPKnowledge/HonestRounds.lean (19 lines): `tracks`, an honest-trace replay where the actual
    state equals the residual claim indexed by (challenges consumed, variables left). It is the
    generic form of the induction in my sumcheck completeness (`pstep` iterated). It is
    complementary to `HeadRepeat.complete`, which does the cursor transport but not the residual
    indexing. A sumcheck client on both would state `I k` as `s = residual k (m-k)`.
  - IOPKnowledge/BlockLayout.lean (99): ragged physical offsets, `lookup` in disjoint intervals,
    `emit`/`get`/`covers` for bodies with boundary tokens. It is F04's territory (layouts), done as
    list offsets, not Equivs. F04's status is now "partial in pin c10fa0e4 (ragged layouts)".
  - TableExtension (97), CodecInterpolation (34), NovelEvaluation (58), CoordinateSplit +29,
    VectorCommitment/Contract/AuthenticatedBatches (65).
  - Stages.lean +24: `Application.testPair` only, additive. The stage prototypes (HeadRepeat,
    HVZK, Reject, CastEnd, RepCursor, examples) are unaffected [E, by diff; not compiled against
    c10fa0e4].

## W41 Generic cursors for sequences and past the end (measured 19:13)
- proto/SeqCursor.lean, 59 code lines including 2 checks [M]. It provides:
  - `Cursor.appendTail`;
  - `drop_done`, `tail_length_drop`, `drop_length`;
  - `Block.cursor_ge_length`: every cursor at or past the length is `done`;
  - `drop_append_le/ge`;
  - `Block.cursor_seq_left` (j ≤ p.length: p's cursor with q appended) and `Block.cursor_seq_right`
    (`(seq p q).cursor (k + p.length) = q.cursor k`);
  - `input_seq_left/right`.
- Checks: the repeat past-the-end lemma (E2E.cursor_past's generic form) is one line, and
  HeadRepeat's `cursor_succ` is two.
- Why it matters: every end-to-end client so far wrote its own past-the-end and phase lemmas
  (E2E 18 lines, RepCursor's `drop_rep`, HeadRepeat's `cursor_succ`). With these, a multi-phase
  protocol (Zook: zero-check rounds, transition, fold rounds) gets each phase's cursor from the
  phase's own block. What remains is a compositional completeness theorem for `seq` [E 80–150].

## W42 Zook's schedule as stage blocks: what the library must cover (read 19:17)
- InterfacesRev2.lean:345–364 defines Zook's rounds as a list of `RoundKind`s indexed globally
  (`roundKind r = (schedule ℓ sh).getD (r-1) .barrier`; physical lengths `len r = (roundKind r).cells`):
  - front: `commitW1, maskSum, front 1..ℓ, commitW2, gadget`;
  - back, per level s: `fold s 1..μ_s`, then `switch s` (no switch after the last level);
  - end: `blinders, terminal`.
- As a Block it is
  `seq [atom commitW1, atom maskSum, repeat front ℓ, atom commitW2, atom gadget,
        foreach levels (s ↦ seq (repeat (fold s) μ_s) (atom switch s)), atom blinders, atom terminal]`:
  9 top-level phases, a nested per-level loop whose row parameters vary with s, and 3 repeated row
  kinds.
- Consequence for F01 [M by reading; size E]: HeadRepeat (one head row plus one repeated row)
  covers none of Zook's phases on its own. Zook needs (a) compositional `seq` completeness and FinalLaw,
  which wait on the structural-layout design point (W41, F01), and (b) a `foreach` transport for
  varying rows. Stages already has `foreach` for soundness. Until (a) and (b) exist, the F01
  saving for Zook stays an estimate. The measured HeadRepeat/SumcheckIOP numbers apply to
  sumcheck-shaped clients, and to Zook's front and fold phases once composition exists.
- Global-index arithmetic in Zook today: the frozen `len`, `Rand` and `roundKind` are ℕ-indexed. That
  is the same style that makes the pilot `Layout` non-compositional. A structural schedule would
  also remove the `getD … .barrier` padding and its past-the-end reasoning.

## W43 Compositional completeness for `seq` (measured 19:37)
- proto/SeqComplete.lean, 138 code lines [M]. It provides:
  - generic HEq transports along cursor equalities (`advance_heq`, `advance_appendTail_heq`,
    `valid_heq`; each closed by `subst; cases; rfl`);
  - `cursor_seq_right'` (offset-left form), `cursor_more` (cursors before the end are `more`),
    `head_seq_left/ge`;
  - `Block.Layout.seq`, which builds the sequence layout from `wp : p.Layout Msg Rand` and
    `wq : q.Layout (Msg (p.length + ·)) (Rand (p.length + ·))`;
  - `complete_seq`.
- The client's obligations are stated only over each phase's own cursors:
  - `Ip` on `p.cursor j` with `hp.Memory j`;
  - `Iq` on `q.cursor k` with `hp.Memory (p.length + k)`;
  - `stepP`/`stepQ` with the phase layouts' own decoders;
  - one glue fact at the boundary (HEq of the two boundary states);
  - finish.
- The trick: index the right phase as `p.length + k`. Then `Memory (p.length + (k+1))`,
  `Msg (p.length + (k+1))` and the prover's `prepare (p.length + k)` output types agree
  definitionally, so no index cast reaches the client. Checked in Lean: `Msg (n+k+1)` is accepted
  as `Msg (n+(k+1))`, while `Msg ((k+1)+n)` is rejected. This corrects the 19:15 design point,
  which said a structural-layout redesign was needed.
- Client test proto/E2ESeq.lean (63 lines): the E2E fold IOP rebuilt as `seq (atom row0)
  (repeat round 2)`. It compiled on the first try. FinalLaw closes by `rfl` through the composed
  layout, and the glue is `cases hs`. Of the 5 casts, 4 are past-the-end layout entries via a
  3-line `past` helper. Size is neutral against E2E (≈60 corresponding lines); the gain is phase
  independence. Standard axioms only for `E2ESeq.complete` and `complete_seq`.
- Remaining for Zook (W42): a `foreach` analogue for rows that vary with the level, and a
  compositional FinalLaw. With `complete_seq`, a nested `foreach s, seq (repeat fold) switch`
  reduces to `complete_seq` inside a `foreach` induction [E 100–200 lines].

## W44 Steps as a composable predicate; `foreach` with varying claims (measured 19:41)
- proto/SeqSteps.lean (96 code lines) [M]:
  - `Prep` (the honest prover's memory and `prepare`) and `Prep.shift o`, which is cast-free
    because `o + (j+1)` reduces to `(o+j)+1`;
  - `Steps h p wire I`, step preservation through every round of a block;
  - `AtStart`/`AtEnd`, the invariant on the boundary claim's own state type, via HEq;
  - `steps_seq`, plus `atStart_seq`/`atEnd_seq`;
  - `complete_of_steps`: IOP completeness from AtStart + Steps + "AtEnd ⇒ valid".
- proto/ForEach.lean (47 lines) [M]. `loop claims row n = foreach claims n (row ·)`, where
  `row i : Block (claims i) (claims (i+1))` may itself be a composite block. It provides
  `loopLayout` (each row's layout at its offset), `loopI`, `loop_glue`, `steps_loop` (by induction
  through `steps_seq`), `atStart_loop` and `atEnd_loop`. The client gives:
  - for each row and any offset `o`: a layout, an invariant and `Steps`;
  - `link0` (initial predicate ⇒ row 0 start);
  - `link` (row i end ⇒ row i+1 start), both on the boundary claim's own state.
- Client test proto/LoopClient.lean (53 lines): a loop of halving folds with claim
  `claim (2^(n0-i))` changing every row (Zook's fold shape). It proves IOP completeness, given
  the FinalLaw of the chosen final read, from one row step (5 lines) and two one-line links.
  Compiled on the first try; casts appear only in past-the-end layout entries. Standard axioms
  only (`LoopClient.complete`, `steps_loop`).
- Zook-shape status (W42) [M]: `seq` (W43/W44), `foreach` with varying claims and composite
  rows (W44), head + repeat (W36/W39). The one remaining generic piece is a compositional
  FinalLaw (`chain` of the composed program = the final read). HeadRepeat has it for its shape
  (`valid_run`); the general form is not built [E 80–150, by analogy with SeqComplete].
- Library total for the composable completeness path [M]: SeqCursor 59 + SeqComplete 138 +
  SeqSteps 96 + ForEach 47 = 340 lines on top of the pilots (384) and RepCursor (37).
  SeqComplete's `complete_seq` is now a special case of `steps_seq` + `complete_of_steps` and
  could be dropped (−50 lines [E]).

## W45 FinalLaw for any block with the read-all verifier (measured 19:43)
- proto/ReadAll.lean (12 lines) [M]: `readAll p start wire x ρ` gathers every cell and runs the
  compiled chain on the answers. `readAll_finalLaw` proves FinalLaw for any block by `rfl`.
  proto/LoopClient2.lean then gives the halving loop unconditional completeness (standard axioms).
- So for any composite block (seq, foreach, repeat; varying claims) the library now yields:
  - completeness from per-row Steps (W44);
  - FinalLaw by `rfl` with the read-all verifier;
  - RBR knowledge soundness through StageIOP's `knowledge`, given the first-round bound;
  - a query bound equal to the whole proof.
- What is left client-side: a sublinear final read. Its FinalLaw says the chain's decision depends
  only on the read cells, which is F02's locality obligation; for Zook that is the stage-by-stage
  `decisionCore_congr` work (247 lines today). So the compositional-FinalLaw gap (W44) reduces to
  F02.

## W46 Rehearsal of Zook's back-half shape on the composable path (measured 19:45)
- proto/ZookShape.lean (104 code lines) [M]: `loop claims level (n0+1)`, where each level is
  `seq (loop (μ+1) same-size folds) (halving switch)`, with claim `claim (2^(n0-i))` changing per
  level. That is Zook's `foreach s, seq (repeat (fold s) μ_s) (switch s)` (W42), with toy
  HalvingFold rows in place of Zook's rounds.
- It proves unconditional IOP completeness with the read-all verifier (`readAll_finalLaw`).
  Standard axioms only, about 2 s to elaborate, and casts appear only in the past-the-end entries
  of the one-round layout. The client writes: one atom layout (11 lines) and one atom step
  (5 lines), reused at every offset; and level glue, start and end (≈25 lines), stated on claims'
  own states with `HEq`. The rest is plumbing.
- API lesson [M]: with constant families (`len = fun _ => 0`), the implicit `len`/`Rnd` of
  `loopLayout`/`steps_loop` meet `?len (o + j) =?= 0`, which higher-order unification cannot
  solve. Passing `(len := len) (Rnd := Rnd F)` fixed every error. Before upstreaming, make the
  families explicit or bundle them in one structure. Similarly, `levelStart` needed the shifted
  prep passed explicitly once.
- What this shows for F01 on Zook: the composition machinery handles Zook's loop and phase
  structure with nested offsets and varying claims, at small client cost. What it does not show:
  Zook's actual round math, its sublinear verifier (F02), or HVZK for composite blocks. For HVZK,
  `Authoring.hvzk` is generic over blocks but needs the per-ρ law of the read answers.

## W47 Sumcheck for CompPoly's computable CMvPolynomial (measured 19:47)
- proto/SumcheckCMv.lean (20 code lines) [M]. It uses CompPoly's `fromCMvPolynomial` with
  `eval_equiv` and `degreeOf_equiv` (Multivariate/MvPolyEquiv/Eval.lean:53, 64) to provide:
  - `SCCMv.oracle` for `P : CMvPolynomial (m+1) F` with `P.degreeOf i ≤ d`;
  - `total_eq` (claimed sum = `∑ b, P.eval (bit ∘ b)`, CompPoly's computable evaluation);
  - `knowledge` and `complete_hypercube`.
  Standard axioms only. The W40 estimate for this bridge was 50–150 lines.
- Whole sumcheck over z-lean's representation: 146 + 148 + 20 = 314 client lines, against ≈6,460
  physical lines in z-lean SumcheckProtocol [M].
- Caveat: z-lean's prover and verifier are computable and run under `#eval`; this IOP's honest
  prover is noncomputable (Mathlib polynomials). A computable prover proved equal to the IOP
  prover would be extra work [E], if `#eval` matters.

## W48 Dropping `complete_seq` (measured 19:49)
- proto/SeqLayout.lean = SeqComplete without its completeness section: 75 code lines, against
  138 [M]. SeqSteps compiles unchanged on it (as SeqSteps2).
- proto/E2ESeq2.lean re-proves the E2E fold completeness through `steps_seq` +
  `complete_of_steps` in 73 lines, against 63 with `complete_seq` [M]. Standard axioms only.
- Recommendation: upstream SeqLayout + SeqSteps. `complete_seq` is optional sugar (63 library lines
  for 10 client lines per two-phase client).

## W49 A sublinear verifier on the composable path (measured 20:45)
- proto/SpotIOP.lean (115 code lines, standard axioms only for `complete`, `queries`, `knowledge`).
  Shape: `seq (atom row0) (atom spot)`. The prover sends an oracle `f : Fin N → F`. The verifier
  reads ONE cell at a random position and compares it with the statement.
- [M] FinalLaw is `rfl`, even though the final read is a single cell, not read-all. It works
  because the query round's `advance` touches only the cell the verifier reads: the boundary state
  carries the oracle, and the query round evaluates it at the challenge.
- [M] Query bound: 1 per round, proved generically through `card_le_card_of_injOn`.
- [M] RBR knowledge soundness: the extractor is the oracle, with error 1 − 1/N for the spot round.
  Completeness goes through `complete_of_steps` with a 5-clause invariant.
- Design pattern this suggests: **query rounds**. Boundary states carry the oracles. Every
  verifier query is the `advance` of a final query round, evaluated at its challenge. Then FinalLaw
  is definitional and F02's locality obligation does not arise. Locality is needed only when an
  advance computes over the whole oracle but the verifier reads part of it.
- [E] Whether Zook's query phase (several queries, RS proximity, fold consistency at the queried
  positions) fits this pattern without a large state is untested. Zook's committed and
  read-set congruence work (F02) stays relevant until that is shown.

## W50 Query rounds with several challenge-chosen reads and accumulation; Zook's switch shape (measured 21:24)
- proto/SpotMany.lean (110 code lines; `finalLaw`, `queries`, `complete`, `knowledge` use standard
  axioms only). Shape: `seq (atom row0) (atom sw)`. The prover sends `f : Fin N → F`. The switch
  challenge is `t` positions `Q` and weights `ζ`. The next claim is the running value
  `Σ_q ζ_q (f(Q_q) − x(Q_q))`, valid iff 0. This mirrors Zook's switch `run += Σ ζ_q F_s[Q_q]`
  (R00.lean:251–270).
- [M] The final read `gather (fun q => read ⟨0, Q q⟩) |>.map (recompute run)` gets FinalLaw by
  `rfl`: `gather`'s eval is `fun q => f (pos q)` by definition, so chain and read expression reduce
  to the same term.
- [M] Query bound `t` (card_biUnion_le + card_singleton); completeness through `complete_of_steps`.
- Caveat: the switch round's soundness error is left at the trivial 1. A tight bound is a separate
  `prob` lemma, which was not the test.
- Zook mapping, by reading R00 (not ported) [E]:
  - Stage values are pointwise in rows: `FEnd y = wordAt … y` folds `st.word y` (R00.lean:249–261).
  - The terminal check reads `G_a`, `F_{S−1}`, `G2`, `W2` only at `Q`, `S2` (P01 termOK, P01.lean:91).
  - So Zook's decision has the query-round shape: if the boundary states carry the oracles, and
    the switch and terminal rounds evaluate them at their challenge positions, the final read is
    a `gather` over M02's read list and FinalLaw holds by `rfl`. The 247 lines of read-set
    congruences (P01 14 / 103, P04 42, R00 19 / 111) would then not be written by a client that
    starts on this path.
  - For Zook as built, the TView representation stays, so the saving needs the F01 port. The F02
    Zook-saving range is unchanged (≈0–120 [E]); for a next client it moves towards the full 247.
- Build-time lesson [M]: `show (∑ q, _ : F) = 0` against an opaque `advance` made one build run for
  10 minutes. Stating `sw_honest` with `show F from …` and proving it separately builds in seconds.

## W51 HVZK for composite blocks: what is actually missing (read 21:28)
- proto/HVZK.lean `Authoring.hvzk` is stated for an arbitrary `p : Block A B`, so `seq`/`foreach`
  blocks get HVZK (error 0) from it unchanged [M, by reading the statement].
- The client obligation is the per-challenge answer law: for every ρ and test, the honest answers'
  law equals a simulator's. For a composite block this law is NOT derived from the parts' laws today.
- Deriving it needs a design decision. Either prover coins split per phase (`Coins = Π phases`) and
  answers to one phase's reads depend only on that phase's coins, giving a product law through
  `JointLaw.prob_joint_of_fiber`. Or masks are shared across phases, as in Zook (mask columns span
  levels), and only a triangular argument (D1, TriangularObservation) applies.
- [E] For Zook the shared-mask case is the relevant one, and D1 already covers it in the working
  tree. A product-law combinator would serve next clients with per-phase masks. ≈40–60 lines [E].
  Not prototyped.

## W52 Regression rebuild of every prototype from source (measured 21:46)
- Rebuilt in dependency order from source in scratch, against the z-lean checkout c5f0499
  (.lake/packages/sumcheck; the later pins aa6e6fd1/c10fa0e4 are not checked out locally):
  - the 6 pilots (planning/reusable-lean/pilot/, untracked; byte-identical to the scratch copies);
  - 26 prototypes (RepCursor … SpotMany, the sumcheck chain, E2E variants).
  All have 0 errors and no `sorryAx`.
- 12 axiom-check files (`*_ax.lean`: E2E, EC, EV, EV2, EV3, FC, HF, MO, SC, SC2, SMv, SR) plus the
  inline `#print axioms` of E2ESeq(2), LoopClient(2), ZookShape, SpotIOP, SpotMany and SumcheckCMv
  report only propext / Classical.choice / Quot.sound.
- All 28 proto/*.lean files that have a scratch counterpart are byte-identical to the built
  sources.
- Reproduction caveat: the package build has no IOPKnowledge/Stages.olean. Scratch keeps one
  compiled at 18:18 from the pinned source (stg/IOPKnowledge/), so LEAN_PATH must include that
  root. proto/README_E2E.md gives the recipe.

## W53 SpotMany with z-lean's switch law as the round error (measured 21:57)
- proto/SpotManyTight.lean (126 code lines; `finalLaw`, `queries`, `complete`, `knowledge` use
  standard axioms only). It replaces W50's trivial switch error 1 by
  `((N−1)/N)^t · (1 − 1/|F|) + 1/|F|`, proved with z-lean's existing
  `IOPKnowledge.SpotCheck.prob_zeta_le` (pin c5f0499), instantiated with r = f − x, a = 0,
  A = N − 1.
- [M] Client cost of the tight bound: +16 lines (110 → 126). The probability math is the library
  lemma, written for Zook's switch and reused unchanged by a different client. Checked by grep at
  22:33: no other .lean file in z-lean c5f0499 or in planning/ (held-out H02 included) imports
  SpotCheck, so this is its first reuse outside Zook within that scope.
- [M] The proof elaborated on the first try (one stale `omit` aside). The pilot's `prob` and
  SpotCheck's `prob` are the same carrier (F05's single-carrier point holds here).
- Reproduction: the package build has no IOPKnowledge/SpotCheck.olean either. It was compiled in
  scratch from the c5f0499 source (stg/IOPKnowledge/SpotCheck.lean, a copy).

## W54 Overlap check against the newest pin 86d6eb21 (read 22:22)
- Fetched with gh api (read only): IOPKnowledge/PerfectSimulation.lean (18 lines) and
  CheckedSearch.lean (69 lines).
- PerfectSimulation.named_of_law: an exact law of every test on the full view gives advantage 0.
  That is only the final step of proto/HVZK.lean. The prototype's content, deriving the law from
  the per-challenge law of the read answers (JointLaw.prob_joint_of_fiber) for a compiled read
  expression, is not in the pin. No re-proposal: HVZK.lean's last line could call named_of_law
  when upstreamed (≈1 line saved [M by reading]).
- CheckedSearch (ok/no/abort outcomes for configuration search) does not touch F01–F22.
- Encoding, CoordinateSplit and RowAgreement were not read in this pass. D2 (Encoding) was already
  done in pin ff99c8c; the 86d6eb21 change adds "injective statement encodings with total witness
  recovery" (commit title).
- Read afterwards: LinearCodes/CoordinateSplit (66; source/pad LinearEquiv split, window sums) is the
  pad side of F04. LinearCodes/RowAgreement (105; interleaved errors/agreement/decoding on Mathlib
  hammingDist) belongs to F06's code layer. Both statuses are updated as concurrent work.
- Encoding in 86d6eb21 (+38 lines): `BindingEncoding` (injective statement map, total decoder,
  `iff` for every encoded witness) with `toEncoding`. The working-tree Zook F02.lean uses
  `IOPContract.BindingEncoding`, and Review/Encoding.lean is 25 lines shorter against HEAD
  (contents removed). D2 is updated; this is concurrent work, not this session's.
- Bundle recount (22:24): codelines.py gives 777 for the same files that the W33 counter gave 763
  (pilots 403 vs 384). This is a counter difference; the files are unchanged since W52.
  LIBRARY_SKETCH quotes ≈760–780.

## W55 How much of the F03 dead list the concurrent session has already removed (measured 22:24)
- Script: for each DEAD_CANDIDATES entry, look for a declaration keyword followed by the
  entry's last name component in the current file.
- [M] 152 of 770 entries, 960 of 4,300 code lines, are no longer declared there. By file: F07 113,
  TargetsRev2 110, H00 81, V04 75, M02 70, M01 67, V04All 39, H04All 37, C07 31, F04 31.
- Working tree against HEAD over Zook/Review/Upstreaming: 67 files, 1,710+/7,418−.
- By-name lookup cannot separate deleted from moved (for example, to z-lean) or renamed. Treat ≈960 as
  an upper bound on deletions of listed dead code. Re-run Liveness before applying F03.
- F02 check (22:25): a crude recount of declarations named *congr*/*Agree* in today's P01/P04/R00 gives
  P01 16 decls / ≈116 lines, P04 2 / ≈27, R00 23 / ≈139, ≈282 in total. This counter includes dead
  declarations and some trailing comments. W12 measured 247 live lines with liveness. Same order of
  magnitude after the concurrent edits (P01 43+/143−, P04 61+/134−, R00 195+/156− against HEAD), so
  F02's figures stand; liveness was not re-measured.

## W56 Product law for answers from independent coin blocks (measured 22:27)
- proto/ProductLaw.lean (34 code lines including a one-time-pad check; standard axioms only;
  compiled on the first try). `prob_pair_law`: if block 1's answers f₁(c₁) have the law of s₁ and
  block 2's f₂(c₂) the law of s₂ (each for every Bool test), then (f₁ c₁, f₂ c₂) under uniform
  (c₁, c₂) has the law of (s₁ y₁, s₂ y₂) for every test on the pair. Check: two one-time pads
  w_i + c_i are jointly uniform.
- This is the probability core of W51's per-phase option. It closes the "≈40–60 lines [E]" estimate
  for the core: 34 [M], ≈15 if upstreamed as a corollary.
- Overlap, found by reading JointLaw: the helper `prob_snd_law` is z-lean's
  `JointLaw.prob_joint_of_fiber` with a constant fiber (up to factor order). Upstreaming should
  derive `prob_pair_law` from it plus a swap (≈15 lines [E]) rather than add a parallel lemma.
- Still [E] and not prototyped: the adapter from a `seq` block's compiled answers to the pair form
  (answers split by phase, honest coins split per phase), then `Authoring.hvzk`. For Zook,
  whose masks span phases, D1's triangular argument stays the relevant tool.
- Adapter estimate refined by reading the pilot (HonestStageIOP.lean:10–30). Coins enter only
  through `LocalProver.initial : Stmt → Wit → Coins → Memory 0`, and `replay` threads memory through
  the rounds. Per-phase HVZK therefore needs:
  (a) a generic split of a `seq` block's read answers by round index (j < p.length vs ≥), ≈20–30
      lines [E];
  (b) a client lemma that, with `Coins = C₁ × C₂`, phase-k answers depend only on `cₖ` (memory
      carries the other block untouched), ≈10–20 lines per client [E].
  Then `prob_pair_law` and `Authoring.hvzk` close it.
- Measured 22:28: proto/ProductLaw2.lean derives `prob_pair_law` from z-lean's
  `JointLaw.prob_joint_of_fiber` (two constant-fibre applications plus two `Equiv.prodComm` swaps)
  in 20 code lines, statement included; standard axioms; first try. This replaces the "≈15 [E]"
  above with 20 [M]. Upstream this form; ProductLaw.lean (34) is the standalone version.
- Measured 22:29: proto/AnswerSplit.lean (29 code lines; standard axioms). `split`/`join` of an
  answer table at round m (`Fin.castAdd`/`Fin.natAdd`/`Fin.addCases`). The right half lives on the
  shifted families `fun i => len (m + i)` with no cast, the same offset-left fact as W43.
  `join_split` holds, and `prob_table_law` composes per-phase answer laws into the law of the whole
  `m + n`-round table for every test. Adapter (a): 29 [M] against the 20–30 [E] estimate.
- Still open for a full composite-block HVZK theorem:
  (i) rewriting the compiled answers as `join (split a)`: one `join_split` rewrite, since the seq
      block's table already has `m + n` rounds (corrected 22:30 from "≈10–20"; ≈3 lines [E]);
  (ii) the per-client factorization: each half of `split a` is a function of its own phase's
      coins (for fixed ρ) [E ≈10–20 per client]. This is the only remaining real obligation.

## W57 End-to-end HVZK of a composite block from per-phase laws (measured 22:32)
- proto/MaskedSeq.lean (97 code lines; `MaskedSeq.zk` uses standard axioms only). Block
  `seq (atom row) (atom row)`. Phase k opens `w_k + c_k` with its own coins (`Coins = C₁ × C₂`); the
  verifier reads every cell of both phases. HVZK (error 0) is proved through `Authoring.hvzk`, the
  answer law composed by `AnswerSplit.prob_table_law` from two per-phase one-time-pad laws
  (`Equiv.addLeft`).
- [M] Client cost split: per-phase factorization (pf, answers, `answers_eq` via
  `run_readThenDecide_snd`, `indep₁`/`indep₂`, `decompose`) 24 lines; the `zk` theorem 22 lines;
  the rest is the block, layout and author (≈50, as in MaskedOpen, 58 for one phase).
- The per-client factorization came in slightly above W51/W56's estimate: 24 lines [M], including
  answer plumbing, against 10–20 [E]. The composition path for HVZK is complete on a toy:
  ProductLaw2 (20) + AnswerSplit (29) as library, 46 lines of client proof.
- API lessons [M]:
  - `rw` fails when `split`'s implicit `m`/`n` come from `(proto).length` rather than the literal
    `1`. Close those steps with `exact congrArg ev (… .trans decompose …)`, which checks up to
    definitional equality.
  - `answers` was typed `QueryAnswers … (1 + 1)` to meet `split` at `m + n`. Tested at 22:35
    (scratch MaskedSeqLit.lean): with the literal `2`, only `join_split` fails (`?m + ?n =?= 2`),
    and passing `(m := 1) (n := 1)` fixes it; `zk` then uses standard axioms only [M]. So library
    lemmas at `m + n` should take `m`/`n` explicitly.
- Caveat [E, not tried]: a direct proof for this toy (one `Equiv.addLeft` on the product group) is
  probably shorter.
  The composition route pays off when the per-phase laws come from different arguments.
  For Zook, whose masks span phases, D1 remains the tool [E].

## W58 Per-row laws compose through `foreach` (measured 22:36)
- proto/LoopLaw.lean (24 code lines; standard axioms; compiled on the first try). Rows with independent
  coin blocks; coins, answers and simulator draws of the first n rows are nested pairs
  (`Nest T (n+1) = Nest T n × T n`, the shape of `loop (n+1) = seq (loop n) (row n)`).
  `prob_loop_law`: per-row answer laws give the law of all n rows' answers for every test, by
  induction through `ProductLaw2.prob_pair_law`.
- Measured 22:37: proto/LoopSplit.lean (28 code lines; standard axioms; first try) is the loop's
  answer-table recursion. `splitLoop`/`joinLoop` apply AnswerSplit at every `(loop n).length`
  boundary (`loop (n+1)` unfolds to `seq (loop n) (row n)`, Stages.lean:82), landing in
  LoopLaw's `Nest` of per-row tables on offset families; `joinLoop_splitLoop` holds. The earlier
  ≈20–30 [E] is replaced by 28 [M]. What remains per client is the per-row factorization (as in
  MaskedSeq, 24 lines for two phases).
- Final regression (22:39): with SpotCheck, SpotManyTight, ProductLaw, ProductLaw2, AnswerSplit,
  MaskedSeq, LoopLaw and LoopSplit added, 6 pilots + 33 prototypes rebuild from source with 0
  errors and no sorry. The 12 axiom-check files report standard axioms only. Every proto/*.lean
  with a scratch counterpart is byte-identical (22:40).
- 22:41: LoopLaw.lean gained a non-trivial example (one-time pads on n independent rows are jointly
  uniform for every test; 5 lines, so 29 in total; the bundle figures count the 24 library lines).
  LoopSplit was rebuilt against it, standard axioms.

## W59 Generic answer locality for split tables (measured 22:44)
- proto/AnswerLocal.lean (21 code lines; standard axioms). A compiled read expression's answer at
  round j is `if pos ∈ byRound e j then some (pf j pos) else none` (`answers_round`).
  `split_fst_local`/`split_snd_local`: each half of `AnswerSplit.split` of the answers depends only
  on that phase's proof strings.
- This is the generic part of MaskedSeq's 24-line factorization. A client is left with "phase k's
  honest proof strings depend only on c_k". Measured 22:45: proto/MaskedSeq2.lean, MaskedSeq
  rewritten onto it (`answers_eq` dropped; `indep₁`/`indep₂` each one line plus statement), is 92
  lines against 97, standard axioms. So the factorization is 24 → 19 lines [M], a modest gain on
  a two-phase toy; it grows with the number of phases.
- Bundle row 11 becomes ProductLaw2 20 + AnswerSplit 29 + AnswerLocal 21 + LoopLaw 24 + LoopSplit 28
  = 122 lines; bundle ≈885–899 (two counters).
