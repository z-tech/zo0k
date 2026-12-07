# Findings: techniques for shrinking the Zook proof through a modular ZK-proof library

Ranked list. Session: 2026-12-04, from 16:57 (planning/reusable-lean/brainstorm/clock.txt). Working
notes with full evidence are in FINDINGS_WORKING.md (W-numbers). Literature: LITERATURE.md.
Proposed layout: LIBRARY_SKETCH.md. Dead-code list for review: DEAD_CANDIDATES.md.

## How to read this file

- **[M]** = measured in this session on Zook (prototype, script or count, path given).
  **[E]** = estimate (method given). **[A]** = measured by a sub-agent from source, not re-run by me
  unless stated.
- Every effect is split four ways, as the brief requires:
  - **moved**: code that moves into the library.
  - **dup**: duplicate bodies eliminated.
  - **adapter**: shim or bridge overhead added.
  - **client**: obligations the *next* client no longer writes.
  Moving lines is not counted as a saving.
- Measurement basis:
  - Liveness, audit surface and declaration counts come from oleans built 15:56–16:31 and from the
    sources as of 16:57. Code lines are counted by a scratch declaration parser, ±15% against
    tools/loc.py.
  - Baseline: 17,015 maintained lines (RESUME, 17:00). Liveness: 1,571 live declarations
    (9,608 lines) and 939 dead (4,320 lines), reachable or not from corollary_profileAll,
    corollary_profileAll_both, capstone_profileAll128 and the five CommittedVerifier theorems.
- **Concurrent work.** A second session edited the working tree and moved the z-lean pin six times
  during this brainstorm: 160549ab → e37bbcb (17:23) → ff99c8c (17:39) → 4865174 (17:48) →
  c5f0499 (17:56) → aa6e6fd1 (in lakefile/manifest by 18:39; on GitHub z-tech/z-lean, committed
  17:34Z; not yet in .lake/packages/sumcheck or ../z-lean) → c10fa0e4 (manifest by 19:10; four commits
  18:42–19:07 CET adding BlockLayout, HonestRounds, TableExtension, CodecInterpolation,
  NovelEvaluation, AuthenticatedBatches; Stages only gains `testPair`, additive). Then 86d6eb21
  (manifest by 22:20; 20:46Z; CheckedSearch, Encoding, PerfectSimulation, CoordinateSplit, RowAgreement),
  with TargetsRev2 re-exporting z-lean definitions (see F10). Where it has already done something, the status says "done in pin <rev>" or
  "done in working tree (uncommitted)". The new commits exist only in .lake/packages/sumcheck;
  they are in no ../z-lean branch. aa6e6fd1 is on GitHub z-tech/z-lean (checked with gh api).
- Ranking key: (next-client savings × confidence) / cost. Zook line counts break ties.

## Top 10 at a glance

### Ranking basis [E]

IDs are stable labels; the rank column gives the order. Scores are rough, so the inputs are listed
for the user to correct. Columns:
- **next-client lines saved**: lines a Zook-sized next client would not write.
- **conf**: confidence, 0–1.
- **cost**: 1 = hours, 2 = days, 3 = weeks.
- **auditor/maintenance effect**: for auditor-facing items.

| ID | next-client lines saved [E] | conf | cost | (saved × conf) / cost | auditor / maintenance effect |
|---|---:|---:|---:|---:|---|
| F01 | ≈1,500 (prefix lemmas, round-kind restatement) | 0.8 (was 0.5; 0.7 at 18:56 after W31–W38; 0.8 at 19:44 after W43–W45: `seq`, `foreach` with varying claims and read-all FinalLaw compose, which covers Zook's schedule shape) | 3 | 400 | generated objects shorten the audit surface |
| F06 | ≈800 (code layer and adapters) | 0.6 | 2.5 | 190 | z-lean −6,530 unused lines [A] |
| F05 | ≈200 (carrier conversions, simulator bridging) | 0.8 | 1 | 160 | — |
| F03 | 0 directly (CI gate prevents accumulation) | 0.9 | 0.5 | — | Zook −4,300 dead lines at 16:31 [M], ≈960 of them already gone from the working tree by 22:24 (W55); certain and cheap |
| F07 | template only | 0.9 | 0.5 | — | trusted reading = 1,550-line closure [M] |
| F04 | ≈150 (padded or interleaved layouts) | 0.9 | 1 | 135 | Zook −146 [M] |
| F02 | ≈400 (locality, query bound, commit layer) | 0.6 (was 0.5; 21:48 after W49–W50: query-round verifiers need no locality lemmas, measured on toys) | 2 | 120 | committed layer −110 [E] |
| F09 | ≈150 (index and char-2 side goals) | 0.8 | 1 | 120 | small [M] |
| F08 | ≈300 (RBR bookkeeping, ledger sum) | 0.4 | 2 | 60 | decision |
| F10 | ≈100 (template; legacy is Zook-specific) | 0.7 | 2 | 35 | Zook −1,000+ spec scaffolding [E]; decision |

Items with no score (F03, F07) are placed by their auditor or maintenance effect, which is certain and cheap.

Unranked additions (19:00): F21 (leanerVM's Flock proof shares Zook's toolchain; align pins and
share the code layer) and F22 (re-base z-lean's own SumcheckProtocol on the stage layer: a complete
MvPolynomial sumcheck in 294 code lines (376 physical) vs ≈6,460 physical lines [M], 19:09; 314 over CMvPolynomial, 19:47). Both depend on F01
and F06 decisions, so they rank with them rather than alone.


| Rank | ID | Technique | Category | Key evidence | Status |
|---:|---|---|---|---|---|
| 1 | F01 | Protocol as data with causal state; one description, many interpreters | abstraction | ≈3,600 lines carry a round-kind name across 4–6 components [M]; 594 live prefix-congruence lines, but the front calibration (72 vs a 94-line refinement) is neutral for Zook [M]; three toy clients on Stages need 17–20 glue lines each; the first end-to-end clients reach the full `Fulfils` contract (fixed n) and completeness + RBR KS + queries for variable n (88 lines) and for an m-round sumcheck (146 + 148 lines over MvPolynomial); completeness composes through `seq` and `foreach` with varying claims (SeqSteps 96, ForEach 47; loop client 53 lines) [M] | partial: pin Stages (soundness only); pilots (384) + prototypes (HeadRepeat 128, RepCursor 37, HVZK 24, Reject 19, CastEnd 10) give all four properties, first instantiated today; composition through `seq`/`foreach` (SeqLayout 75, SeqSteps 96, ForEach 47, ReadAll 12), query-round sublinear verifiers (W43–W50) and HVZK of a `seq` block from per-phase laws (ProductLaw2 20 + AnswerSplit 29; client MaskedSeq 97, W56–W57); rebuilt from source at 21:46 (W52); nothing upstreamed |
| 2 | F06 | Code layer: one CodeView, an ArkLib bridge, retire unused z-lean LinearCodes | abstraction / literature-import | 539 adapter lines [A]; 6,530 z-lean code lines with no client [A] | new (design); decision |
| 3 | F05 | One probability carrier plus an exact-law/affine-certificate pack | composition theorem | AffineCertificate prototype elaborates (96 lines) [A, re-run]; `prob` kernel-evaluable [A] | partial: pin 4865174 SpotCheck; B·S = A law still missing |
| 4 | F03 | Reachability-gated dead-code removal plus CI gate | dead-code | 4,300 dead code lines listed [M]; independent tool agrees on 99.9% of declarations [M] | new (list ready, not applied) |
| 5 | F07 | Challenge-file audit pipeline (statement closure, lean4checker, comparator) | spec reduction | audit surface 662 constants / 1,550 lines [M] | new (tool exists: proto/AuditSurface.lean) |
| 6 | F04 | Layouts as Equivs (finProdFinEquiv reindexing), not ℕ div/mod | definitional design | R07 pairing 197 → 51 lines, same statements [M] | new; coin side done (MaskLayout, MaskCoordinates) |
| 7 | F02 | Verifier as one read expression; read-set congruence, query bound and committed verifier generated | abstraction / composition | committed verifier 115 live lines, ≈110–130 generic [E]; read-set congruences 247 live lines [M], Zook saving uncertain (≈0–120) [E]; query-round verifiers with 1 and `t` gathered reads get FinalLaw by `rfl` (SpotIOP 115, SpotMany 110) [M] | partial: pilot ObservedVerifier/ObservedCommitments; query-round pattern prototyped |
| 8 | F09 | Domain tactics: `idx`, a z-lean grind attribute layer, a char-2 pack | tactic/automation | step_gamma 50 → 41 [M]; char-2 lemmas 11 → 3, 6 → 4, 3 → 1 [M]; automation ceiling 21% [M] | new |
| 9 | F08 | Bad-event RBR layer: bridge to ArkLib or port it; namespace z-lean OracleSpec first | composition theorem | co-import works with IOPKnowledge [M]; RandomOracle clashes with VCVio [M] | decision |
| 10 | F10 | Supersede the Rev2 spec: derive intermediate targets and ledgers from the schedule | spec reduction | Rev2 1,847 lines; 260 of 1,309 TargetsRev2 lines in the audit surface [M] | decision |

---

## F01 Protocol as data with causal state: one description, many interpreters
- **Category:** abstraction. W18 + W01.
- **Where it applies:**
  - Every round kind is restated in 4–6 property components: I06 step_* (I06.lean:583–844),
    S02 rounds, P00 prover kinds, M02 readsOfKind/psiKind, R00 claimOfKind, V01 per-round queries.
  - Prefix-congruence lemmas: R00 ObsAgree.* (R00.lean §5), I06 *_eq/agree_*, P01 Agree.*,
    P02 AgrC/*_congr (P02.lean:53–206), P04 obsAgree/rowsAgree, truncation lemmas in R00/S02.
  - The state type is R00.TView (R00.lean:106), a total view with defaults outside the prefix.
- **Status:** partially done. Soundness side in the pin. Completeness, FinalLaw, HVZK and composition
  through `seq`/`foreach` and query-round sublinear verifiers prototyped in brainstorm/proto
  (W31–W50), not upstreamed. HVZK is block-generic; the per-phase product law is proved (W56,
  20 lines as a corollary of JointLaw.prob_joint_of_fiber; answer-table split 29 lines; end-to-end composite
  HVZK client MaskedSeq 97 lines, 46 of them proof, W57); the adapter from a `seq` block's answers to it is open (W51).
  - z-lean pin e37bbcb `IOPKnowledge/Stages.lean` (177 lines: Claim, Reduction,
    Application.refine, Block, repeat/foreach, Position, certified).
  - Working tree (uncommitted): I06 steps use `Application.refine` with the new FoldProtocol.lean
    (211) and FrontProtocol.lean (67).
  - Pilots: CausalRounds (130), StageProgram, StageContract, HonestStageIOP, StageZookRefinement
    (front only, 94).
  - The TView representation and the congruence families are still in production.
- **Effect:**
  - [M] ≈3,600 lines carry a round-kind name, spread over 4–6 components per kind.
  - [M] The prefix-congruence family is 105 theorems / 629 lines, of which 594 are live: 218 lines
    in lemmas of ≤5 lines, 276 in 6–15, 135 in 16+. Largest: stageIn_kerσ_congr 34,
    colsAt_congr 23, termOK_congr 23, obsAgree 21.
  - CALIBRATION [M] (18:13): the front stage's prefix-congruence lemmas are 16 lemmas / 72 live
    lines (P02 eps/alpha/tau/sigma1/sigma2Init/frontMsgAt/f2H/aAt/bAt_congr, R00 frontSumAfter_*,
    start0_agree, S02 frontRun_congr, P00 frontPt/frontMsgOf_congr). The pilot that makes the front
    causal and proves it equal to production (StageZookRefinement) is 94 lines. So swapping
    congruences for per-stage refinement is roughly neutral for Zook. The earlier "dup up to
    600–900" figure is withdrawn.
  - CLIENT TEST [M] (18:19, proto/FoldClient.lean, standard axioms only, 2.2 s): a toy n-round fold
    equality test written against z-lean Stages (pin c5f0499) is 62 code lines: 36 of them math
    (fold of a nonzero difference has ≤1 bad challenge, as a `prob` bound) and 17 glue (Claim,
    Reduction record, `repeatBlock`, `certified`). Per-round soundness against an adaptive adversary
    costs the client 3 lines once `sound` is proved. On the pin it does NOT yet get: the schedule-level
    bound (pilot StageContract.compiled_knowledge + StageIOP, 252 lines, not upstreamed), completeness,
    ZK, the query bound, or an `IOPContract` instance. So the client claim holds for soundness only.
    Upstreaming StageContract/StageIOP is the named next step, not a new design.
  - CLIENT TEST 2 [M] (18:21, proto/SumcheckRound.lean): one sumcheck round with a prover message is
    45 code lines (17 math, 20 glue). It exposed one gap: `Reduction.advance` has no reject outcome,
    so a failed check must be encoded as a false-by-construction claim. Fix: an `Option`-valued advance
    or `Claim.withReject`. Prototyped (proto/Reject.lean, 19 lines [M]); the client on it is 41 lines
    [M], with no encoding trick.
  - CLIENT TEST 3 [M] (18:22, proto/HalvingFold.lean): the halving fold via `Block.foreach` (state size
    2^(n-j)) is 66 lines and elaborated on the first try. Dependent sizes cost 4 lines. The only gap
    is the end type `claim (2^(n-n))`. Closed by proto/CastEnd.lean (10 lines [M]); the client then
    states `Block (claim (2^n)) (claim 1)` in 4 lines.
  - END-TO-END TEST [M] (18:32, proto/E2EFold.lean, W32): the first instantiation of the pilot IOP
    compiler anywhere. It proves completeness, RBR knowledge soundness with the named extractor and
    the query bound for the fold test as an IOPContract IOP (n = 2), standard axioms only. It costs
    104 lines on top of the 62-line math file. FinalLaw closes by `rfl`.
    - Friction: past-the-end cursors need 14 lines of drop lemmas plus `cast` (library material;
      generic form now in proto/SeqCursor.lean, `cursor_ge_length`, W41).
      Passing `law` by name times out (use `?law`). (HVZK path: added in W34.)
  - VARIABLE n [M] (18:37, proto/E2EFoldVar.lean + RepCursor.lean, W33): the same three theorems for
    n fold rounds, n a variable. 163 client lines + 37 generic cursor lines (`schedule_repeat`,
    `drop_rep`, …), standard axioms only. ≈60 of the 163 lines are cast transport through the
    cursor-indexed chain, all of one pattern (`rewrite cursor; subst; rfl`). A library
    `chain = Schedule.run` theorem plus generalized transport lemmas would bring the client to ≈100
    [E]. MEASURED 18:50 (W36): proto/HeadRepeat.lean (80 generic lines: layout builder, cast-free
    `run`, `eval_run`, `valid_run`) brings it to 106 lines (E2EFoldVar2), with 4 casts left.
  - HVZK + FULL CONTRACT [M] (18:43, W34): proto/HVZK.lean, a generic `Authoring.hvzk` (≈15 lines,
    from `JointLaw.prob_joint_of_fiber`): the per-ρ law of the read answers gives HVZK with error 0.
    proto/E2EContract.lean derives `Fulfils` (all four properties) for the fold IOP in 14 more lines.
    proto/MaskedOpen.lean shows a masked client's HVZK obligation is an 8-line translation-bijection
    proof.
  - SECOND CLIENT [M] (18:56, proto/SumcheckIOP.lean, W38): sumcheck as an IOP (completeness, RBR KS
    with extractor at d/|F| per round, query bound) in 176 lines (174 on the W33 counter; 146 after W39)
    against an abstract round-polynomial
    interface, on HeadRepeat with two new cast lemmas. For scale: z-lean's own SumcheckProtocol is
    ≈6,460 physical lines of proofs (over computable CMvPolynomial), cslib-frontier 322 on its generic layer, Isabelle ≈1,690.
    Not included: an MvPolynomial instance of the interface (est. 150–300 [E]).
  - GENERIC COMPLETENESS [M] (19:00, W39): `HeadRepeat.complete` takes cast-free invariants on the
    claims' own states, one step lemma per row kind, and a finish lemma. Sumcheck goes from 174 to 146
    lines (proto/SumcheckIOP2.lean) and the variable-n fold from 106 to 88 (proto/E2EFoldVar3.lean).
    `cast`s left in the clients: 2 and 1. The library side costs 42 lines (HeadRepeat 86 → 128). So
    46 client lines are saved for 42 library lines: break-even at two clients.
  - SEQUENCES [M] (19:13, W41): proto/SeqCursor.lean (59 lines) gives `cursor_ge_length` and the
    left/right phase cursors of `seq p q`, so each phase of a multi-phase protocol gets its cursor
    from its own block.
  - COMPOSITIONAL `seq` [M] (19:37, W43): proto/SeqComplete.lean (138 lines) proves `complete_seq`.
    The client gives one layout per phase (`wp : p.Layout Msg Rand`,
    `wq : q.Layout (Msg (p.length + ·)) (Rand (p.length + ·))`), one invariant per phase over that
    phase's own cursor states, step facts per phase, one HEq glue fact at the boundary, and finish.
    `Block.Layout.seq` builds the sequence layout. Standard axioms only. Client test
    proto/E2ESeq.lean: the fixed-n fold IOP re-proved as `seq (atom row0) (repeat round 2)` in 63
    lines (FinalLaw by `rfl` through the composed layout; glue is `cases hs`). That is neutral against
    E2E's ≈60 corresponding lines; the gain is that phases are independent.
    CORRECTION of the 19:15 design point: Lean does reject `Msg (k+n+1)` → `Msg ((k+1)+n)` [M], but
    indexing the right phase as `p.length + k` avoids the mismatch (`p.length + (k+1)` reduces to
    `(p.length+k)+1`). So no structural-layout redesign is needed; the existing global-index `Layout`
    composes.
  - `foreach` WITH VARYING CLAIMS [M] (19:41, W44): proto/SeqSteps.lean (96: `Prep.shift`, `Steps`,
    `steps_seq`, `complete_of_steps`) + proto/ForEach.lean (47: `loopLayout`, `steps_loop` by
    induction). Client test proto/LoopClient.lean (53): halving folds with `claim (2^(n0-i))`
    changing every row; completeness from one 5-line row step and two one-line links. Rows may be
    composite blocks. `complete_seq` becomes optional sugar: SeqLayout (SeqComplete without it) is 75
    lines, and the E2E client via `Steps` is 73 lines instead of 63 (W48).
  - FINALLAW [M] (19:43, W45): proto/ReadAll.lean (12 lines) proves FinalLaw by `rfl` for any block
    with the read-all verifier. A sublinear final read's FinalLaw is the locality obligation of F02,
    unless the verifier is built from query rounds (W49–W50 below).
  - SUBLINEAR (W49, 20:45): a one-cell verifier (SpotIOP, 115 lines) gets FinalLaw by `rfl` when
    the query is the `advance` of a final query round over a state that carries the oracle; one
    query, KS error 1 − 1/N [M]. Zook's query phase has this shape by reading R00/P01 (W50) [E].
  - W50: `t` gathered reads with accumulation (Zook's switch shape) also give FinalLaw by `rfl`
    (SpotMany, 110 lines [M]).
  - ZOOK SHAPE (W42, read from InterfacesRev2.lean:345–364): 9 top-level phases plus a nested
    per-level loop (`foreach s, seq (repeat (fold s) μ_s) (switch s)`). HeadRepeat alone covers
    none of them.
  - ZOOK-SHAPED REHEARSAL [M] (19:45, W46): proto/ZookShape.lean (104 lines) composes
    `foreach level, seq (μ+1 folds) switch` with claims changing per level, using toy HalvingFold
    rows. Unconditional completeness (read-all verifier), standard axioms. API lesson: make
    `len`/`Rnd` explicit, because higher-order unification fails on constant families. Not shown:
    Zook's round math, its sublinear verifier (shape rehearsed separately in W50/W53), and the
    composition of per-phase answer laws for HVZK (W51). Zook's own line saving remains an estimate.
  - CALIBRATION [M, wc/grep at local arklib-head c2a741b]: ArkLib composes on global `Fin (n+m)`
    round indices. Its sequential-composition machinery (Composition/Sequential/** +
    ProtocolSpec/SeqCompose) is ≈7,100 physical lines (wc) with no `sorry`; General.lean alone has 57
    cast/dcast/▸ occurrences and SeqCompose.lean 46. The Stages route (structural blocks, offset-left
    indexing) composes completeness in ≈340 prototype code lines. Units (physical vs code) and scopes differ: ArkLib also composes
    oracle reductions and soundness notions.
  - UPSTREAM BUNDLE [M sizes] (19:49, W48): LIBRARY_SKETCH "Proposed upstream bundle" lists 763 lines (777 with the other counter; ≈760–780)
    (pilots 384 + RepCursor 37, SeqCursor 59, SeqLayout 75, SeqSteps 96, ForEach 47, ReadAll 12,
    HVZK 24, Reject + CastEnd 29), with example clients; HeadRepeat (128) is optional. Sublinear
    final reads need no new module when built from query rounds (W49–W53). This replaces the 18:56
    next step (HeadRepeat + pilots + examples).
  - [E] moved ≈0 (the math stays). dup for Zook: uncertain, roughly neutral on the congruence
    families once refinement lemmas are counted; any Zook gain comes from deleting the per-property
    restatement of round kinds (the ≈3,600-line matrix), which is unmeasured. adapter: one refinement theorem (generated chain = TView chain), 150–250 lines
    (pilot front-only refinement is 94). client: no prefix lemmas and no per-property restatement
    of round kinds; a client writes one record per round kind (see LIBRARY_SKETCH, minimal client
    interface).
- **Reuse:** every multi-round IOP: sumcheck/zero-check, FRI/WHIR/STIR folding, Ligero/Brakedown,
  Spartan, GKR.
- **Evidence:**
  - Pilots in planning/reusable-lean/pilot/; z-lean Stages.lean.
  - lit/protocol_dsl.md: ArkLib interaction layer C2, Böhler et al. TyDe 2026 (B9, Lean), ITrees C1.
  - lit/crypto_assistants.md A4 (CryptHOL locales).
  - lit/audit_and_snark_formalizations.md #1 (Bailey–Miller: a 150-line record and an 80-line
    tactic, six SNARKs in ≈3,000 lines).
- **Risk / cost:**
  - High cost: the refinement theorem, plus migrating the frozen statements by the seL4 "fastpath"
    pattern (lit/transport_refinement.md #2).
  - Measured warning (W02): a thin combinator over the current TView representation does not pay.
    step_gamma' was 46 vs 49 lines, because higher-order unification cannot infer Prev/Next. The
    savings need the representation change.
  - Bailey–Miller warn that rigid records plus heavy tactics cost build time; keep named
    intermediate lemmas.
  - No axioms.

## F06 Code layer: one CodeView, an ArkLib bridge, retire unused z-lean LinearCodes
- **Category:** abstraction / literature-import. W23 + W24.
- **Where it applies:**
  - Zook C00–C09 (1,909 lines). ArkLib-facing adapters [A]:
    - C03: 255 lines for a 4-line target, ≈200 of them unit conversion;
    - C07: 121 (Berlekamp–Welch) + 96 (coefficient recovery);
    - C01 ≈59, C02 77, C00 35.
  - z-lean LinearCodes: 12,470 physical / 8,047 code lines. Zook uses ≈1,023; ≈6,530 have no
    client (MCA, RS, the LinearCode class, InterleavedDistance, examples) [A].
- **Status:** new as a design (C01 design note in RESUME; sketch in lit/code_layer.md §4.2).
  The working tree has begun consuming the library: C06 EncodedFold.Code/count + SpotCheck.paired,
  C07 LinearCodes.GradedCoefficients, C04 SpotCheck.
  Pin 86d6eb21 (concurrent, 20:46Z) adds LinearCodes/RowAgreement (105 lines: interleaved-code
  errors, agreement and decoding on Mathlib's hammingDist), read 22:22. Check it against the
  proposed CodeView before retiring any LinearCodes module.
- **Effect** [A/E]:
  - moved ≈520–560; library added ≈450–550.
  - dup ≈60–80, plus ≈150 Zook code with no consumer.
  - adapter ≈60–90 (Zook) + ≈60 (bridge).
  - Net C00–C09: −750 to −900.
  - z-lean retirement ≈6,530 code lines.
  - client: a code family plus capability proofs (U, CA, PAD); RS via ArkLib.
  - Measured verbatim duplicate (me): C06.prob_mono = Conditioning.prob_mono (C06.lean:59 vs
    Conditioning.lean:39).
- **Reuse:** every code-based IOP.
- **Evidence:**
  - lit/code_layer.md (§2.3 adapter sizes, §3.2 MCA comparison with ArkLib
    isMCAGenerator_of_isMDSGenerator, MDSGenerator.lean:878, §5 duplicates).
  - Untested cheaper route: ArkLib DG25 `e_ε_correlatedAgreementAffineLinesNat` (absolute radius
    and count), est. −60–80 more in C03 [A].
  - Checked by me (18:14) at the ArkLib pin:
    - `ReedSolomon_ProximityGapAffineLines_UniqueDecoding` (DG25/ReedSolomon.lean:44) gives the
      property for RS with ε = n and any absolute e ≤ UDR. That matches Zook's frozen CA count
      shape (InterfacesRev2.lean:267: `card {θ | ∃ v, Close w v (u0 + θ·u1)} ≤ e`).
    - The DG25 definition (DG25/Basic.lean:92) is still stated with `Pr{let r ← $ᵗ F}[…] > ε/|F|`
      in ℝ≥0 and the line (1−r)·u₀ + r·u₁. A probability→count conversion and the
      reparametrization u₁ ↦ u₁ − u₀ remain, plus the interleaved lift (DG25/MainResults.lean,
      R_star card form). So the route trims C03 but does not remove the conversion layer.
    - The two `sorry` hits in MainResults (lines 486, 1123) are comments.
  - C03 is 329 nonblank lines including docstrings (my count); the agent's 255 counts code only.
- **Risk / cost:**
  - Medium–high. Two decisions for the user: retire z-lean MCA/RS/class/InterleavedDistance, and
    where novel-basis code lives (z-lean, CompPoly and ArkLib-Binius-via-CompPoly all have a copy).
  - Backlog C05 (generic interleaved distance) should close: ArkLib minDist_interleavedCodeSet covers it.

## F05 One probability carrier plus an exact-law/affine-certificate pack
- **Category:** composition theorem. W21 + W22.
- **Where it applies:**
  - Carriers: IOPContract.prob/condProb (z-lean Contract.lean:42,46; 122 Zook uses), seedProb
    (LinearCodes, 13 Zook uses), probEvent (sumcheck), z-lean PMF/OracleComp (VC/Kilian),
    VCVio Pr (C03.lean:257, I00.lean).
  - Bridges: ProbBridge.lean:24,78,87 and I00.lean:58–80. The product-coins ↔ sequential bridge
    is an empty section (I00.lean:88–92) [A].
- **Status:** partially done.
  - prob is already the contract carrier.
  - Pin 4865174 SpotCheck (product marginals, prob_const, linForm_surjective, prob_affine_eq_inv,
    query-tuple laws).
  - (Pin c5f0499 AffineOpening is a soundness-side good-or-few certificate for blinded linear
    measurements, used by C05; it is not the simulator law below.)
  - Still missing vs the prototype: shift by a constant, coset image, the named affine certificate
    (B·S = A, in matrix and public-coin forms), a finite union bound on prob.
- **Effect:**
  - [A] `decide +kernel`/`rfl` evaluate concrete prob/condProb values; seedProb does not.
  - [A, re-run by me 17:45] proto/AffineCertificate.lean: 96 lines, no errors or sorry, standard
    axioms only.
  - [E] moved ≈40 (Zook I00 → an optional z-lean VCVio bridge); new ≈20 (product ↔ sequential) +
    ≈40 (the remaining exact laws). dup: retire probEvent. adapter: one bridge module.
  - client: a linear-masking HVZK argument becomes "exhibit S with B·S = A", a matrix identity
    checkable by decide or ext/simp.
- **Reuse:** masked sumcheck, Spartan + ZK, Libra-style masking, any HVZK with additive masks.
- **Evidence:**
  - lit/probability_carriers.md; lit/protocol_dsl.md D1–D4 (Belaïd et al., Bordes–Karpman);
    lit/crypto_assistants.md A1, A6 (SSProve r_uniform_bij, Firsov–Unruh).
  - z-lean SpotCheck.lean.
- **Risk / cost:** low. ArkLib's proximity-gap results are ℝ≥0/ENNReal, so one conversion layer
  remains (F06).

## F03 Reachability-gated dead-code removal plus a CI gate
- **Category:** dead-code. W15 + W25 (rule 10) + DEAD_CANDIDATES.md.
- **Where it applies:** DEAD_CANDIDATES.md lists every unreachable declaration with file:line and
  size. Buckets (heuristic) [M]:
  - candidate dead code: 513 declarations / 2,635 lines.
  - profile/readings: 178 / 1,023.
  - negative controls/statement tests: 35 / 458.
  - card targets/wrappers: 43 / 183.
  - Examples: V04 (all 387 code lines dead), V04All (404 of 480 dead), V01 (127 of 131; per-round
    query bounds superseded), F07 (all dead), the M02 projection layer (Entry … simOf_eq_projectView,
    all dead), C00 §3–5/7 (≈140, [A]), all 109 `decide` profile facts.
- **Status:** new. Tooling exists: proto/Liveness.lean (Name-level reachability through types and
  proof terms) and lake shake. Not applied: no edits in the working tree.
  - Concurrent progress, measured 22:24 by name lookup in the current working tree: 152 of the 770
    listed declarations (≈960 of 4,300 code lines) are no longer declared where the list put them
    (largest: F07 113, TargetsRev2 110, H00 81, V04 75, M02 70, M01 67). The concurrent session
    deleted, moved or renamed them; by-name lookup cannot tell these apart. At least ≈3,340 listed lines
    remain. Re-run Liveness before applying anything.
- **Effect:**
  - [M] 4,300 code lines unreachable from the public theorems (≈25% of the maintained tree).
  - dup 0; moved 0; adapter 0.
  - client: none directly. A CI gate stops the next client accumulating unreachable glue, and the
    auditor's tree shrinks by the same amount.
  - Statement tests and negative controls should move out of the trusted path, not be deleted
    (W25 rule 2).
- **Reuse:** every client; the gate is project-independent (roots = public theorems).
- **Evidence:** proto/liveness.tsv; DEAD_CANDIDATES.md; lit/proof_engineering.md #11;
  lit/agent_friendly_design.md rule 10.
  - INDEPENDENT CROSS-CHECK [M] (18:47, W35): GordieHowe's ProofClosure.lean, adapted
    (proto/ZookClosure.lean), on the same oleans agrees with my liveness on 2,425 of 2,428
    declarations. It finds 1,006 unused (5,412 physical lines incl. docstrings). Use its design for
    the CI gate (lit/gap_sweep.md #7).
- **Risk / cost:**
  - Low cost. Caveat from the Liveness header: rfl-lemmas used only by `simp`/`dsimp` may not
    appear in proof terms, so check rows with simp=1 by hand.
  - Files changed after 16:31 are marked "stale" in the list; re-run Liveness.lean after the next
    build before acting.
  - Watch-out: the concurrent session moved the M02 projection layer into z-lean as
    ObservableHistory (pin c5f0499) and M02 now imports it. In the 16:31 snapshot that layer was
    dead. Checked 18:17 (W30, D9): no new consumer in today's source (M03 only `open`s the names),
    so as of now it is dead code moved upstream, pending a rebuild and a rerun of Liveness.

## F07 Challenge-file audit pipeline
- **Category:** spec reduction. W13 + W20.
- **Where it applies:** the trusted statement today is TargetsRev2 + InterfacesRev2 (1,847 lines)
  plus the Work definitions they reach. tools/SpecFingerprint.lean and scripts/CheckAxioms.lean exist.
- **Status:** new as a pipeline. The closure tool exists (proto/AuditSurface.lean).
- **Effect:**
  - [M] The audit surface reached by the public theorems is 662 constants / 1,550 lines.
    By file: InterfacesRev2 370 of 538, TargetsRev2 260 of 1,309, M02 159, R00 137, P00 117,
    IOPKnowledge.Contract 103. 413 lines are Work-file definitions of the named prover, verifier and
    simulator.
  - No proof lines saved. Auditor reading drops from 1,847 spec lines plus unknown closure to a
    generated `Challenge.lean` of ≈1,550 lines [M], shrinking further as F01/F02 generate the
    named objects.
  - client: a template instead of a frozen-spec convention.
- **Reuse:** every client.
- **Evidence:**
  - lit/audit_and_snark_formalizations.md #2–#4 (Lean "Validating Proofs" levels, SafeVerify,
    comparator);
  - lit/agent_friendly_design.md rule 1 (seL4 spec/proof ≈2.5%);
  - lit/transport_refinement.md #3.
- **Risk / cost:**
  - Low. comparator needs Linux (bubblewrap); SafeVerify is untested here.
  - Keep `decide +kernel`, not native evaluation, so lean4checker and comparator stay applicable.

## F04 Layouts as Equivs, not ℕ div/mod
- **Category:** definitional design. W08.
- **Where it applies:**
  - R07 level-0 pairing block, R07.lean:41–184 in the working tree (HEAD: div_mod_unique …
    pair_placeLevel0, 16 helpers).
  - Frozen layoutCol/placeLevel0/msgCell (InterfacesRev2.lean:435–457).
  - M02.mul_add_lt (M02.lean:481) and the M05 uses; P00 placement.
- **Status:** new for message cells; prototype measured. Pin c10fa0e4 (19:10) adds BlockLayout
  (ragged list offsets with interval lookup, 99 lines), which covers variable-width blocks but not the
  Equiv reindexing proposed here. Pin 86d6eb21 (concurrent, 20:46Z) adds LinearCodes/CoordinateSplit
  (66 lines: source/pad split as a LinearEquiv, window sums), the pad side of this proposal, read
  22:22 (W54). The message-cell reindexing (R07 pairing) is still open. The coin side is done:
  - working-tree MaskLayout.lean (an inductive Coordinate with `layout : Tuple T ≃ ∀ i, T i`);
  - pin ff99c8c IOPKnowledge/MaskCoordinates (`blocks : (Fin (width*rows) → F) ≃ (Fin rows → Fin width → F)`).
  - The concurrent session also rewrote R07 at 17:39 with `sum_region` + finProdFinEquiv
    (120 lines), keeping the div/mod helpers.
- **Effect:**
  - [M] proto/PairEquiv.lean re-proves `pair_placeLevel0` and `msgCell_placeLevel0'` with
    statements identical to R07's by `rfl` (type_of% check) and only the three standard axioms;
    elaborates in ≈16 s. Code lines on one counter: HEAD 197, working tree 120, prototype 51.
    All 12 remaining HEAD helpers become unused (no other users; M05 uses M02's own mul_add_lt).
  - dup ≈146 vs HEAD (≈69 vs the working tree) [M]. moved: the 6-line divNat_pack/modNat_pack
    pair (generic → z-lean Layout or a Mathlib PR). adapter 0.
  - client: any column-major/padded pairing becomes ≈25 lines [E, from the prototype].
- **Reuse:** interleaved/padded message layouts (WHIR, Ligero, Blaze, Brakedown, FRI batching).
- **Evidence:** proto/PairEquiv.lean; FINDINGS_WORKING W08; Mathlib finProdFinEquiv,
  Fin.sum_univ_add.
- **Risk / cost:** low. Not applied to the working tree; offer it to the concurrent session.

## F02 Verifier as one read expression; read-set congruence, query bound and committed verifier generated
- **Category:** abstraction / composition theorem. W12 (read-set part) + W19.
- **Where it applies:**
  - P01 read-set congruences: viewOf_cell_congr (P01.lean:303), Agree.obs (:331),
    termChecks_congr (:373), termOK_congr (:387), decisionCore_congr and others.
  - P04 obsAgree/rowsAgree.
  - R00 ObsAgree.* and the stage congruences.
  - Zook/Char2/CommittedVerifier.lean: generic batch/Opening/openedRow/claim/checked_of_verify
    (:83)/binding_break_of_verify (:95)/committed/honestOpening/verify_honest (:145). Zook-specific
    parts: oracles (:18), requested (:21), address (:27), and the P01.verifier call in verify (:72).
- **Status:** partially done.
  - pilot/ObservedVerifier.lean: read expression → decision, answer table, distinct read set, query bound.
  - pilot/ObservedCommitments.lean (147 lines): the generic committed verifier, binding-break extraction.
  - z-lean Query (readThenDecide, AgreeOn, run_eq_of_agreeOn) and VCContract.
  - RESUME.md:260 lists the port (1,046 lines affected, together with R00).
  - W49 (20:45, scratch SpotIOP, 115 lines [M]): on the composable path a one-cell verifier gets
    FinalLaw by `rfl` when each query is the `advance` of a final query round. Locality then costs
    nothing for that verifier. Zook's decisionCore reads full views, so it does not fit as written [E].
  - W50 (21:24, SpotMany, 110 lines [M]): the same holds for `t` challenge-chosen reads gathered
    and accumulated (Zook's switch shape `run += Σ ζ_q F_s[Q_q]`). R00's stage values are pointwise
    in rows, so a client built on this path avoids the read-set congruence family; Zook as built
    keeps it until the F01 port [E].
  - W53 (21:57, SpotManyTight, 126 lines [M]): the switch round's error is z-lean's
    `SpotCheck.prob_zeta_le` bound, +16 client lines; SpotCheck reused unchanged by a non-Zook client.
- **Effect:**
  - [M] Read-set congruence family: P01 14 lemmas / 103 lines, P04 42, R00 19 / 111; 247 live of 256.
  - [M] CommittedVerifier: 115 live code lines.
  - [E] moved ≈110–130 (the generic committed layer → z-lean VectorCommitment/Kilian). dup: ≈110
    (CommittedVerifier). adapter: ≈10–20 (Zook `Proofs` table ↔ read expression). client: "accept
    depends only on cells in the read set", the query bound, authenticated reads and binding-break
    extraction all come from one read expression.
  - Nuance, checked 18:12 by reading P01 and the pilots. Zook's verifier is
    `readThenDecide R decisionCore`, and decisionCore is computed from full views (R00.stageIn on
    viewOf pf ρ). So its locality (decisionCore_congr, P01.lean:413) has to be proved stage by stage;
    that is what the 247 lines do.
    - Locality is free only when the decision is built as a read expression: pilot ObservedVerifier
      `Expr` carries `local_eval` and composes through read/map/pair/gather.
    - What remains is "Expr.eval = Zook's stage value", one lemma per stage kind (F14).
    - Calibration: pilot ZookTerminal (45 lines: Expr definition + correctness) replaces
      termOK_congr + termChecks_congr (36 lines), roughly neutral for Zook.
    - So for Zook the read-set congruence saving is uncertain (≈0–120 of the 247 lines [E]). The
      solid Zook saving is the committed layer (≈110); the larger saving is client-side, where no
      locality proofs are written at all.
- **Reuse:** any IOP compiled with Merkle/VC (Ligero, Blaze, WHIR, FRI, Spartan + PCS).
- **Evidence:**
  - Pilots above; z-lean IOPKnowledge/Query.lean.
  - lit/protocol_dsl.md #7 (read-set interpretation, VCVio `IsQueryBound`, calf).
  - lit/transport_refinement.md #7 (refinement with failure for committed ⇒ ideal).
- **Risk / cost:** medium. The verifier definition is in the audit surface (W13), so the generated
  verifier must stay readable. Hint-free grind does not re-derive these congruences (termOK_congr is
  an 11-bullet premise list) [M, W28].

## F09 Domain tactics: `idx`, a z-lean grind attribute layer, a char-2 pack
- **Category:** tactic/automation. W03 + W04 + W17 + W28.
- **Where it applies:**
  - Index facts: 957 omega calls; 65 `unfold` of foldIdx/Shape.S/switchIdx/stageBase/levelAt [M];
    index lemmas 37 / 163 lines (156 live) [M].
  - Transport chains in every I06/S02 step.
  - 86 theorems using ring/linear_combination/CharTwo (1,362 lines) [M].
- **Status:** new.
- **Effect:**
  - [M] `idx` macro (`first | omega | grind [blindIdx_eq_last, stageBase_ge, foldIdx, Shape.S,
    List.length_pos_iff, blind_lt_rounds]`): I06.step_gamma 50 → 41 lines (648 → 525 tokens; 8
    omega → 0). proto/StepGammaIdx.lean.
  - [M] grind on the transport chain (W03): 41 → 41 lines, 525 → 504 tokens, no `change`, 6 → 3 rw.
    proto/StepGammaGrind.lean.
  - [M] grind on char-2 algebra (W17): R04.frontStep_eq_decode 6 → 4, R08.lamC2_ne_zero 3 → 1,
    M01.sm23_algebra 11 → 3. The Lean.Grind IsCharP bridge works from Mathlib CharP at v4.35.
    proto/GrindAlgebra.lean.
  - [M] Ceiling (W28, 1,470-theorem sweeps):
    - hint-free automation closes 162 statements (50 live, 147 lines);
    - with statement-definition hints, 310 (157 live, 592 lines; ≈6% of live lines).
    - Of the 86 algebra theorems, 7 close outright (49 lines).
  - [E] dup ≈80–150 lines from idx across I06/S02/P02/P03/M02. moved: macro ≈3 lines + attribute
    set ≈30. client: index and char-2 side goals by one tactic.
- **Reuse:** any client with schedule indices; any char-2 client (Binius-style).
- **Evidence:** the proto/ files above; proto/auto_sweep*.txt; lit/proof_engineering.md #3, #4, #6.
- **Risk / cost:**
  - Low. Elaboration time unchanged within noise on the measured proofs.
  - The sweep shows automation alone is a small lever: Zook's short lemmas are facts about its own
    definitions, not generic glue.

## F08 Bad-event RBR layer: bridge to ArkLib or port it; namespace z-lean's OracleSpec first
- **Category:** composition theorem (architecture decision). W14.
- **Where it applies:**
  - ArkLib pin 51a35e4: `Verifier.rbrSoundness_of_badEvents` (OracleReduction/Security/BadEvents.lean:149)
    and seqCompose_rbrKnowledgeSoundness_of_guarded; OracleReduction has 0 sorry.
  - Error-ledger summation: sum_seqComposeChallengeIdxToSigma (ProtocolSpec/SeqCompose.lean:700).
  - Zook's claim chain: I07, IOPKnowledge.ClaimChain.
  - Duplicate ledger definition: declaredLedger at TargetsRev2.lean:559 and V02a.lean:86.
- **Status:** decision for the user. Options:
  - (a) a bridge module IOPContract ↔ ArkLib OracleReduction;
  - (b) port the bad-event shape into IOPKnowledge (≈150 lines);
  - (c) keep ClaimChain.
- **Effect:**
  - [M] proto/CoImport.lean: ArkLib BadEvents + IOPKnowledge.ClaimChain + Query co-elaborate;
    both APIs resolve.
  - [M] proto/CoImport3.lean: ArkLib BadEvents + z-lean VectorCommitment.Properties.Probability.RandomOracle
    fails: "environment already contains 'OracleSpec' from VCVio.OracleComp.OracleSpec"
    (z-lean RandomOracle.lean:85 declares `structure OracleSpec` at root).
  - [E] Namespacing is a rename pass in z-lean VC/Kilian with no proof changes.
  - Option (b): moved ≈150; client: per-round bad-set + size bound only; the ledger sum comes from
    the schedule.
- **Reuse:** every RBR client; option (a) also gains ArkLib's protocols (Spartan, FRI).
- **Evidence:** lit/arklib_client_study.md; lit/lean_frameworks.md §1, §11 (FRI RBR in 4,068 Lean
  lines as bad events plus a hypothesis-parametrized coding fact).
- **Risk / cost:**
  - ArkLib main is on Lean v4.36 with an incompatible new layer, and hvzk_of_witness_independent
    exists only on main.
  - ArkLib formalizes no zero knowledge at the pin, so HVZK stays in z-lean regardless.

## F10 Supersede the Rev2 spec: derive intermediate targets and ledgers from the schedule
- **Category:** spec reduction (decision). W06 + W10 + W11.
- **Where it applies:**
  - TargetsRev2 (1,309) + InterfacesRev2 (538) = 1,847 frozen lines.
  - Card-target scaffolding ≈560 lines in Work/ + 237 in the spec (incl. 130 lines of preRepair_false).
  - Two spec generations side by side: 35 cross-file name collisions, 374 lines.
  - Five-size vs nine-size profile files: V04/V04All, H04/H04All.
- **Status:** decision for the user (unfreeze or supersede Rev2). RESUME: "derive intermediate
  statements and error ledgers from the schedule" (3,916 lines in that group).
  - Concurrent work, seen 22:20 (not by this session): the working-tree TargetsRev2 is 6+/418− against
    HEAD (modified 21:46). It now imports and re-exports z-lean's protocol-neutral named-extractor
    definitions (KnowledgeSoundWith, TerminalLaw, firstMessageExtractor, ReadsWithin, AgreeOn …).
    Pin 86d6eb21 (z-tech/z-lean, 20:46Z, 3 commits after c10fa0e4: CheckedSearch, Encoding,
    PerfectSimulation, CoordinateSplit, RowAgreement) is in lake-manifest.json; the local package
    checkout is still c5f0499. So the Rev2 slimming has started in the working tree. The decision
    left is whether the frozen file may change at all (the brief forbids it for this session).
- **Effect:**
  - [M] Only 260 of 1,309 TargetsRev2 lines are reached by the public theorems.
  - [M] V04/V04All and H04/H04All are not textual duplicates: 45 and 5 identical normalized lines.
    The profile savings are dead code (F03), not unification.
  - [E] dup: most of the ≈560 + 237 card-target lines and the 374 collision lines. adapter: a Rev2 →
    Rev3 statement bridge if any external party relies on Rev2.
  - client: no hand-written intermediate targets.
- **Reuse:** all clients (the spec template).
- **Evidence:** proto/audit.tsv; FINDINGS_WORKING W06, W10, W11; lit/proof_engineering.md #1
  (proof size ≈ quadratic in statement size).
- **Risk / cost:** needs an explicit user decision. The public capstone statement must be preserved
  (SpecFingerprint/comparator).

---

## F11 Third held-out client for the code/commitment layers
- **Category:** spec reduction (measurement method). W29.
- **Where:** planning/reusable-lean/heldout (H01 sumcheck, H02 masked sum).
- **Status:** new (proposal).
- **Effect:**
  - [M, by reading] The new pin modules give H02 no meaningful shortcut. Its 166-line proof is
    already library-shaped (ClaimChain, ProbBridge, JointLaw), and `batch_bound`'s candidate
    SpotCheck.prob_affine_eq_inv is stated over challenge vectors.
  - client: turns "next-client savings" into a measurement for Stages, EncodedFold, SpotCheck,
    CodeSampling, VCContract, Encoding and Model.
- **Reuse:** the library itself.
- **Risk / cost:** one frozen spec (≈100–150 lines), written by the lead or user before the solver
  runs.

## F12 Lean module system for the library API (`module` + `@[expose]`)
- **Category:** definitional design. W26.
- **Where:** z-lean (all modules); Zook's 305 `unfold` calls [M]. Most frequent targets: foldIdx 22,
  Shape.S 18, LevelShape.K 14, disagreeRows 10, switchIdx 9.
- **Status:** new.
- **Effect:**
  - [E] No direct line saving. It removes the fragile-unfold class and shrinks the surface agents
    see; proof and doc edits stop triggering downstream rebuilds.
  - client: uses API lemmas, never `unfold`.
- **Risk / cost:** medium. Check the interaction with `decide +kernel` on profile tables.
  Mathlib-style API lemmas must exist first.
- **Evidence:** lit/proof_engineering.md (modules entry); lit/transport_refinement.md #4.

## F13 Library governance: statement tests, shallow helpers, curation, CI gates
- **Category:** spec reduction / process. W25.
- **Status:** partly practised (frozen spec, negative controls, CheckAxioms).
- **Effect:** process, not lines. Rules with evidence [A]:
  - statement tests with every security definition;
  - helper depth ≤3 (Vero 83.9% → 50.6% at depth ≥4);
  - admit library lemmas after ≥3 uses (curated 85% vs merged 65%);
  - CI gates (statement match, axiom allowlist, lean4checker, no sorry, no raised heartbeats;
    Zook has 0 maxHeartbeats overrides [M]);
  - adopt ArkLib's AGENTS/CONTRIBUTING/discharge-lemmas workflow.
- **Evidence:** lit/agent_friendly_design.md.
- **Risk:** none.

## F14 Statement transport by one-step forward simulation (`Simulate` module)
- **Category:** composition theorem. Part of F01's adapter; LIBRARY_SKETCH Simulate.
- **Status:** partly done in pin aa6e6fd1 (seen 18:40): IOPKnowledge/PrefixScan.lean (31 lines),
  `PrefixScan.projects`, "project each step, and the projected run equals the evaluator at every
  prefix". It is the one-step simulation plus induction proposed here, for a ℕ-indexed scan. It is
  not yet connected to Stages/Block or the cursor compiler (W33's cast transport is the case it
  should cover). Pilot StageZookRefinement is the hand-written front-only instance (94 lines).
- **Effect:** [E] makes F01's 150–250-line adapter a per-stage-kind step lemma plus one induction.
- **Evidence:** lit/transport_refinement.md #1 (CompCert lock-step simulation), #5 (Transfer
  `_corres` lemmas).
- **Risk:** low.

## F15 Exact and additive hybrid lemma pair; identical-until-bad
- **Category:** composition theorem. LIBRARY_SKETCH Hybrid.
- **Status:** new (idea). Zook evidence of use is weak: its HVZK goes through the joint law directly,
  and the M02 projection layer was dead in the snapshot.
- **Effect:** [E] small for Zook; client: round-by-round simulator composition without a bespoke induction.
- **Evidence:** lit/crypto_assistants.md A10 (`GlobalHybrid.hybrid_gen`, `Mean`), A4, A22.

## F16 `@[simps]`/`abbrev` for projection lemmas
- **Category:** tactic/automation. W27.
- **Status:** new, downgraded.
- **Effect:** [M] 43 pure-rfl theorems (113 lines), of which only 47 lines are live; the 50 `decide`
  theorems (109 lines) are all dead (→ F03). [E] dup ≤40–47 live lines.
- **Risk:** low; renaming at call sites.

## F17 Hygiene: unused bindings, deprecated lemmas, linters on
- **Category:** tactic/automation. W16.
- **Effect:** [M] 13 unused bindings (needs `-Dlinter.unusedVariables.analyzeTactics=true`); 57
  deprecated-lemma uses in R00 and P03 (e.g. dif_pos/dif_neg → dite_eq_left/right).
- **Risk:** none; small.

## F18 Prefix causality as a composable function property (`fun_prop`-style)
- **Category:** tactic/automation. Idea, not prototyped.
- **Technique:** define `Causal m f := ∀ V V', Agree m V V' → f V = f V'` (or a general
  relation-respect property), register atoms (`V.fch r` for r ≤ m, `V.tau` for 0 < m) and
  composition rules, and discharge new congruence lemmas with `fun_prop (disch := omega)`.
- **Status:** new (idea). Superseded in value by F01: causal state makes the property a typing fact.
- **Effect:** [E] comparable to the grind result on the ≤5-line congruences (218 lines), only
  while TView stays.

## F19 Graded error triples for union bounds (Eris-style)
- **Category:** composition theorem. Idea.
- **Status:** new (idea); ArkLib's BadEvents is the Lean counterpart (F08).
- **Effect:** [E] none beyond F08 for Zook.
- **Evidence:** lit/crypto_assistants.md A17.

## F20 Simulators derived from information-flow labels; SNI-style per-round privacy composition
- **Category:** abstraction. Idea.
- **Status:** largely covered by TriangularObservation (pin e37bbcb) + MaskLayout (working tree),
  which give the per-coin-block composition.
- **Effect:** [E] none beyond F05/W07 for Zook; possibly a library UX for failed certificates
  (IronMask/maskVerif diagnostics).
- **Evidence:** lit/protocol_dsl.md #5, #8, D2–D6.

## F21 Calibrate against, and possibly reuse, leanerVM's Lean proof of Flock
- **Category:** literature-import / calibration. lit/gap_sweep.md #8; LITERATURE §11.
- **Where it applies:** Zook's knowledge-soundness side (R/S/I files, ClaimChain) and the code-free
  sumcheck/zero-check rounds. Also the ArkLib boundary decision (F08).
- **Facts** [read by me 18:40 from GitHub; sizes from the sub-agent's clone]:
  - Verified-zkEVM/leanerVM (public, pushed 2026-11-26), `LeanerVM/Protocol/ToArkLib/Flock/`, 15 files,
    5,684 lines [A].
  - Security.lean (715 lines [M]) defines `flockSecurity : Component.Security (flock …) relIn relOut
    (flockError P s')`: RBR knowledge soundness for block R1CS → zerocheck with univariate skip →
    lincheck → ring switching over char-2 fields. The per-challenge error table is 1 / (2·2^s − 1) /
    2 / 3 / 2 / 1 over |F|, built by `errAppend`.
  - It has six premises (hnodes, hfixed, hinj, hcell, hbool, hread) and no ZK.
  - It has refutation theorems: `skipDraw_unzeroed_not_rbr`, `alphaDraw_noConst_not_rbr`,
    `linEnd_unchecked_no_stateFunction`.
  - Toolchain: Lean v4.35.0, the same Mathlib 56a00585, VCVio fc54dd3d, PolyFun, cslib and
    QuantumFoundations pins as Zook. Only ArkLib (011391e5 vs Zook 51a35e41) and CompPoly differ [M].
- **Status:** new.
- **Effect:**
  - [M] calibration: an ArkLib-native RBR KS proof of a char-2 R1CS argument with univariate skip is
    5.7k lines without ZK or a premise-free capstone, against Zook's 17,015 maintained lines with
    both.
  - [E] Reuse is only possible where Zook's rounds match Flock's (univariate-skip zerocheck,
    lincheck). It would need the ArkLib pin aligned and a bridge from ArkLib's Component/OracleReduction
    to IOPContract (F08 option a). The Zook saving is unknown until the round shapes are compared.
  - client: the refutation-lemma pattern (one "dropping this check breaks RBR" theorem per verifier
    check) is a cheap guard against vacuous specs (F13).
- **Risk / cost:** a pin alignment (ArkLib 51a35e41 → 011391e5 or later) can break Zook's C03/C07
  ArkLib adapters. The comparison is otherwise reading work, hours.

## F22 Re-base z-lean's own SumcheckProtocol proofs on the stage layer
- **Category:** abstraction (z-lean internal). W37 + W38 + W39 + W40.
- **Where it applies:** z-lean SumcheckProtocol/Properties (Theorems 830, Lemmas 4,248, Events 183)
  and the soundness parts of IP/ (1,245). Not the computable prover/verifier in Src/, which is a
  feature (`#eval` end to end).
- **Status:** new; prototype complete in scratch. proto/SumcheckIOP2.lean (146 lines on the
  generic `HeadRepeat.complete`) + proto/SumcheckMv.lean (148 lines, the MvPolynomial instance with
  `total_eq` to the Boolean hypercube sum). Standard axioms only.
- **Effect:**
  - [M] the stage-layer sumcheck over Mathlib MvPolynomial gives completeness (relation = hypercube
    sum), RBR KS with extractor and the query bound in 294 client lines (376 physical), against
    ≈6,460 physical lines for z-lean's current symbolic proofs.
  - [M] (19:47, W47) the bridge to CompPoly's computable CMvPolynomial is 20 lines
    (proto/SumcheckCMv.lean, via `eval_equiv`/`degreeOf_equiv`; the estimate was 50–150). Total:
    314 client lines for sumcheck over z-lean's own representation.
  - [E] z-lean could then retire most of Properties/Lemmas (≈4,000 lines) and keep the computable
    Src; a computable prover proved equal to the IOP's honest prover is extra if `#eval` matters.
  - client: every sumcheck-based client (Zook's zero-check and fold rounds, GKR, Spartan) gets the
    IOP-level theorems from one instance.
- **Reuse:** all sumcheck variants (univariate skip, inner product, #SAT) as different `Oracle`
  instances, the way Isabelle's GKR reuses its sumcheck entry.
- **Risk / cost:** days. The per-round error here is d/|F|, as in z-lean; check that existing
  downstream users (Zook F03, Upstreaming/SumcheckAgreement) can consume the IOP-level form. The
  owner of z-lean decides (it changes z-lean's public API).

## Done, superseded or negative (kept so they are not re-proposed)

| ID | Technique | Status | Evidence |
|---|---|---|---|
| D1 | Block-triangular uniform image with named coin coordinates (W07) | done in working tree + pin e37bbcb (TriangularObservation 108, MaskLayout 116; M05 −463 lines; unif_at ≈45 lines, from 129) | FINDINGS_WORKING W07 |
| D2 | Lift/pullback package as a library (W09) | done in pin ff99c8c IOPKnowledge/Encoding.lean (115); extended concurrently in pin 86d6eb21 with `BindingEncoding` (+38 lines; Zook F02.lean uses it, and Review/Encoding.lean is emptied in the working tree; read 22:23, W54). F07's copy was entirely unreachable (16:31 liveness); decide whether the affine corollary is a deliverable, else delete F07. F07 was reworked concurrently at 20:55 (19+/263− against HEAD; affine model kept, built on the shared pullback); liveness not re-measured after that | liveness; W09 |
| D3 | Thin round-step combinator over TView (W02) | negative [M] (46 vs 49 lines; HO unification); superseded by Stages.Application.refine (pin e37bbcb) | proto/RoundStepCombinator.lean |
| D4 | Inline single-use and trivial lemmas (W05) | advise against: 488 live theorems are used exactly once (4,795 lines), and helper depth hurts agents (F13). Delete dead ones (F03) instead | liveness; lit/agent_friendly_design.md |
| D5 | "Just use grind" for glue (W28) | negative [M]: 11% hint-free, 21% hinted | proto/auto_sweep*.txt |
| D6 | Challenge presampling | done by design (Zook's verifier and simulator take a challenge vector `Chals`) | lit/crypto_assistants.md top-10 #8 |
| D7 | CompPoly GF(2^128) with certified irreducibility | not applicable: the proof is over arbitrary char-2 fields; GF(2^128) enters only via profile sizes | lit/lean_frameworks.md §7 |
| D9 | ObservableHistory upload (pin c5f0499) | done, but on code that was dead in the snapshot (W30): M02 history/fillOf/run_history/projectView all live=0, and no new consumer in today's source. Wire it into HVZK or delete it | liveness.tsv; W30 |
| D8 | Unifying five-size and nine-size profile files | low value [M]: not textual duplicates; the savings are dead code (F03) | W06 measurement |

## Measured vs estimated (summary)

- **Measured here:**
  - liveness and dead code (F03);
  - the audit surface (F07);
  - congruence-family sizes and liveness (F01, F02);
  - the R07 Equiv prototype (F04);
  - idx/grind on step_gamma and char-2 lemmas (F09);
  - the automation sweeps (F09/D5);
  - the ArkLib co-import and the OracleSpec clash (F08);
  - V04/H04 duplication (F10/D8);
  - the H02 check by reading (F11);
  - the C06.prob_mono duplicate (F06);
  - three toy clients on z-lean Stages and the reject-sink fix (F01; proto/FoldClient, SumcheckRound(2),
    HalvingFold, Reject);
  - liveness of the c5f0499 moves: AffineOpening used, ObservableHistory on dead code (D9, W30).
  - end-to-end stage-layer clients (F01, W32–W41): the fold IOP with the full `Fulfils` contract;
    variable-n fold at 162 → 106 → 88 lines; generic HVZK (24), HeadRepeat (128), RepCursor (37),
    SeqCursor (59);
  - sumcheck over MvPolynomial in 146 + 148 code lines (376 physical) vs ≈6,460 physical lines of
    z-lean's symbolic proofs (F22, W38–W40);
  - the ProofClosure cross-check of F03 (W35);
  - leanerVM's Flock proof, size and pins checked with gh (F21);
  - compositional `seq` completeness and its client test (F01, W43); the index mismatch it avoids;
    `Steps`/`steps_seq`/`steps_loop` with a varying-claim loop client (F01, W44).
  - read-all FinalLaw for any block (W45); the Zook-shaped rehearsal (W46); the CMvPolynomial bridge
    (F22, W47); the bundle dedupe SeqComplete 138 → SeqLayout 75 (W48); query-round verifiers with
    one and `t` gathered reads, FinalLaw by `rfl` (F02, W49–W50).
  - the switch error from z-lean SpotCheck.prob_zeta_le in a non-Zook client, +16 lines (W53); the
    full regression rebuild of pilots and prototypes from source (W52).
  - HVZK composition for `seq` blocks with per-phase coins: product law 20 lines as a JointLaw
    corollary, answer-table split 29, end-to-end client MaskedSeq 97, per-row laws and loop answer table through `foreach` 24 + 28, generic answer locality 21 (W56–W59); the F03 dead-list
    progress by the concurrent session, ≈960 of 4,300 lines (W55).
- **Measured by agents (sources cited, partly re-run):**
  - prob decidability and the AffineCertificate prototype (F05; prototype re-run);
  - code-layer adapter sizes and the z-lean LinearCodes client count (F06);
  - agent-benchmark numbers (F13).
- **Estimated:** every "dup/moved/adapter/client" figure not marked [M]; F01's ≈1,500 next-client
  figure (the earlier 600–900 Zook figure is withdrawn);   F22's ≈4,000-line z-lean retirement; F06's
  −750 to −900; F09's 80–150; the RESUME 3,000-line budget.
