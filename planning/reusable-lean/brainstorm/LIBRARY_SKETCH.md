# z-lean as a library for proofs about ZK IOPs: proposed layout and client interface

Draft, 2026-12-04. Sources: zlean_survey.md (branches, consumers, gaps), lit/*.md, pilot/,
RESUME.md, measurements in FINDINGS_WORKING.md (W-numbers below). Nothing here is implemented
except where a path is given.

## Design rules

1. **One round description, many interpreters.** A client describes each round once; prover,
   verifier claim chain, read sets, simulator blocks and the committed verifier are generated
   (W18: today each round kind is restated in 4–6 property components, ≈3,600 lines).
2. **Causality by type.** State after round j is a function of the length-j prefix; no prefix
   agreement lemmas in clients (W01: ≈940 lines of agreement/congruence/truncation lemmas today).
3. **Prover-free, per-round security obligations.** Soundness obligations are stated at a fixed
   prefix over one fresh challenge (bad-event form, ArkLib BadEvents; W14). Privacy obligations
   are stated as the image law of one coin block at a fixed private prefix (pilot ObservedBlocks).
4. **The math stays with the client or in reusable math modules**; orchestration lives in the
   library. A library record that asks the client to re-prove the old theorem saves nothing
   (RESUME rule).
5. **Audit surface is a first-class metric** (W13: 1,550 lines today, 413 of them Work-file
   definitions of the named prover/verifier/simulator). Generated objects must have short,
   readable definitions or characterizing lemmas.
6. **No new trusted base**: no axioms, no native_decide; `decide +kernel` for profile tables.

## Modules

Status legend: [main] in z-lean origin/main 7238c11 (= z-tech/iop-knowledge tree);
[vc] z-tech/merkle-forest-vc or 160549ab; [pin] z-lean e37bbcb..c5f0499, the current Zook pin (moved 17:23, 17:39, 17:48 and by 18:16 by a
concurrent session; only in .lake/packages/sumcheck, not yet in ../z-lean); [staged] in bizook Upstreaming/;
[pilot] bizook planning/reusable-lean/pilot/; [proto] brainstorm/proto/ scratch prototype (compiles, standard axioms); [new] proposed.

### IOPKnowledge (contract layer)
| Module | Status | Content |
|---|---|---|
| Contract, Security | [main] | IOP, Fulfils, RBR knowledge soundness with named extractor, HVZK, query complexity |
| ClaimChain | [main] | knowledgeSoundWith_of_claimChain (Zook consumes it, I07) |
| RoundReduction, RoundCodec, RoundDegree, RoundAgreement, PartialReduction | [main] | round-level algebra: degree, codec, agreement |
| Query | [main] | read programs, readSet, ReadsWithin, AgreeOn, readThenDecide, query complexity |
| JointLaw, Conditioning, ProbBridge | [main] | uniform-mask laws, conditioning |
| BadEvents | [new] | port of ArkLib `rbrSoundness_of_badEvents` shape to IOPContract (≈150 lines) or a bridge to ArkLib (W14) |
| Encoding (was Lift) | [pin ff99c8c] IOPKnowledge/Encoding.lean (115) | Encoding, comp, pullback of Complete/QueryComplexity/ZeroKnowledge/KnowledgeSound/Fulfils; F07's copy is unreachable from the capstone (W09) |
| Model | [pin ff99c8c] IOPKnowledge/Model.lean (128) | `ProofTargets.Model` record + Completeness/KnowledgeSoundness/HonestVerifierZK/QueryBound/BoundsValid/Contract/Capstone: the generic capstone statement a client instantiates |
| MaskCoordinates | [pin ff99c8c] IOPKnowledge/MaskCoordinates.lean (29) | `blocks` Equiv for column-major layouts, `shear` |
| TriangularObservation | [pin] IOPKnowledge/TriangularObservation.lean (108) | joint law of triangular additive observations; Zook M05 consumes it via MaskLayout (W07 done) |
| EncodedFold | [pin] IOPKnowledge/EncodedFold.lean (43) | degree-bounded claim folded through a code |
| SpotCheck, PolynomialTest | [pin 4865174] IOPKnowledge/SpotCheck.lean (214), PolynomialTest.lean (105) | product marginals, affine law, query-tuple spot-check laws; Schwartz–Zippel on `prob` |
| AffineOpening | [pin c5f0499] IOPKnowledge/AffineOpening.lean (61) | soundness side: blinded linear measurements under a common random scalar are good or have ≤ e bad challenges (`Certificate.add`, `.count`); live client C05 gammaRoot_holds (W30). Not the simulator law |
| ObservableHistory | [pin c5f0499] IOPKnowledge/ObservableHistory.lean (131) | ordered read history, answersOfHistory, fillOf, run_history; only client is the M02 layer, dead in the snapshot (W30): wire into HVZK or delete |
| ExactLaws | [new] (W22, remainder after SpotCheck; prototype proto/AffineCertificate.lean, 96 lines, elaborates) | shift, product, marginal, coset image, affine certificate B·S = A, finite union bound on `prob` |
| Hybrid | [new] | exact and additive hybrid lemma pair (EasyCrypt GlobalHybrid shape; lit/crypto_assistants) |

### Schedule (protocol as data) — the core new layer
| Module | Status | Content |
|---|---|---|
| Stage/Block | [pin] IOPKnowledge/Stages.lean (177; from pilot StageProgram.lean) | Claim, Reduction, Application.refine (round-step soundness from a bad set), Block, repeat/foreach, positions, `certified`; Zook I06 consumes Application.refine in the working tree |
| Schedule/Compile | [pilot] StageContract.lean, StageIOP.lean | flatten to a round schedule, cursor, physical layout; compiled_knowledge. First instantiated 18:32 (brainstorm/proto/E2EFold, E2EFoldVar); compiles unchanged on c5f0499 |
| Causal | [pilot] CausalRounds.lean | Program over length-indexed prefixes; eval_step; chain; knowledgeSound; complete |
| Honest | [pilot] HonestStageIOP.lean | honest prover from local steps; perfect completeness from invariant |
| Reads | [pilot] ObservedVerifier.lean | verifier read expressions → decision, answer table, distinct read set, query bound |
| Committed | [pilot] ObservedCommitments.lean | same read expression authenticated through VCContract; binding-break extraction |
| Privacy | [pilot] ObservedBlocks.lean, BoundaryLaw.lean | joint law of successive uniform blocks; boundary counterexample |
| HVZKOfAnswers | [proto] brainstorm/proto/HVZK.lean (24) | `Authoring.hvzk`: per-ρ law of the read answers ⇒ HVZK error 0 (W34); used by E2EContract (full `Fulfils`) and MaskedOpen (8-line HVZK) |
| Reject, CastEnd, RepCursor | [proto] brainstorm/proto/ (19, 10, 37) | verifier reject sink; end-claim cast; repeated-row schedule/cursor lemmas (W31–W33) |
| HeadRepeat | [proto] brainstorm/proto/HeadRepeat.lean (128) | head row + repeated row: layout builder, cast-free `run`, `eval_run`/`valid_run`, `complete` from cast-free invariants; variable-n client 162 → 106 → 88 lines, sumcheck 174 → 146 (W36, W39) |
| Examples (non-trivial) | [proto] brainstorm/proto/E2EFoldVar3.lean (88), SumcheckIOP2.lean (146) + SumcheckMv.lean (148) | library examples a reviewer can read: variable-n fold IOP (full contract via E2EContract) and sumcheck over `MvPolynomial (Fin (m+1)) F` (completeness w.r.t. the hypercube sum, RBR KS at d/\|F\| per round, queries); standard axioms only (W39, W40) |
| SeqCursor | [proto] brainstorm/proto/SeqCursor.lean (59 incl. 2 checks) | `cursor_ge_length` (past the end), `cursor_seq_left`/`cursor_seq_right` (phases of `seq p q`), `drop_append_le/ge`; HeadRepeat's `cursor_succ` and the repeat past-the-end lemma follow in 1–2 lines each (W41) |
| SeqComplete | [proto] brainstorm/proto/SeqComplete.lean (138) | `Block.Layout.seq` (per-phase layouts, right phase indexed `p.length + k`) and `complete_seq` (per-phase invariants over each phase's own cursors, HEq glue); client test E2ESeq (63) (W43) |
| Steps / ForEach | [proto] brainstorm/proto/SeqSteps.lean (96), ForEach.lean (47) | `Prep.shift`, `Steps` (step preservation as a predicate), `AtStart`/`AtEnd`, `steps_seq`, `complete_of_steps`; `loopLayout`, `steps_loop` for `foreach` with varying claims and composite rows; client LoopClient (53) (W44) |
| Examples, composite | [proto] brainstorm/proto/LoopClient(2).lean (53+9), ZookShape.lean (104) | varying-claim loop; Zook's back-half shape (`foreach level, seq (folds) switch`) with toy rows, unconditional completeness (W44–W46) |
| ReadAll | [proto] brainstorm/proto/ReadAll.lean (12) | read-all final read; FinalLaw by `rfl` for any block (W45) |
| Examples (SpotIOP, SpotMany) | [new, measured 115 + 110] | one-cell and `t`-cell gathered verifiers with accumulation, FinalLaw by `rfl` via query rounds (W49, W50); FinalLaw from read-expression locality (F02) still missing for advances that read the whole oracle |
| Simulate | [new] | one-step forward-simulation lemma + induction for "generated execution = reference execution" (lit/transport_refinement #1–2) |

### Probability (one carrier)
- Decision proposed (W21): `IOPContract.prob`/`condProb` for clients (kernel-evaluable by
  `decide +kernel`, measured); seedProb internal to LinearCodes; retire probEvent; one optional
  VCVio/ArkLib bridge module (≈40 lines from Zook I00) + product↔sequential bridge (≈20).
- [main]/[staged] today there are several carriers (prob, condProb, seedProb, ENNReal/PMF, ArkLib
  Pr; zlean_survey "five carriers"). [new] pick the counting `prob` on Fintype for clients, with
  one bridge to PMF/ArkLib; union bound, first-bad-round, Schwartz–Zippel fiber (R02 staged
  "VERBATIM … delete once pinned"), batch roots (R08), identical-until-bad, `Mean` conditioning.

### Codes
| Module | Status | Content |
|---|---|---|
| CodeView | [new] (C01 design note in RESUME; concrete sketch lit/code_layer.md §4.2, W23) | generator-matrix code view; capabilities Inj, PAD surjectivity, interleaved U, CA as Props; bridges to ArkLib RS/BCIKS20/Berlekamp–Welch (Zook already imports these) |
| EncodedFold | [pin] IOPKnowledge/EncodedFold.lean | family theorem: degree-bounded claim folded through a code; second code pilot/RepeatFold |
| Switch, PadRestriction | [new] | reusable switching and pad-restriction theorems (RESUME item 4) |
| Sampling | [pin] LinearCodes/CodeSampling.lean (116) | realizeReads, sampling-with-replacement laws (C04 local copy) |
| InterleavedDistance | [pin] LinearCodes/InterleavedDistance.lean (170) | distance, unique decoding |
| NovelBasisPad, NovelBasisRank | [pin] LinearCodes (121, 85) | pad surjectivity / rank of the novel-basis code |
| MCA, RS, LinearCode class, InterleavedDistance | [main] | ≈6,530 code lines with no client; MCA headline duplicated (and matched or beaten) by ArkLib isMCAGenerator_of_isMDSGenerator; proposed: retire after moving seedProb to ProbBridge (W23, decision) |

### Layout [new] (W08, prototype proto/PairEquiv.lean: R07 pairing 197 → 51 lines with finProdFinEquiv +
`divNat_pack`/`modNat_pack`; the coin-side layout is done Zook-locally as MaskLayout.lean, an inductive
`Coordinate` + `layout : Tuple T ≃ ∀ i, T i`, candidate to generalize)
`Fin K ≃ Fin body ⊕ Fin κ ⊕ Fin carried`, `Fin (m*B) ≃ Fin m × Fin B`; placement and readback as
Equiv lemmas; pad surjectivity as projection surjectivity.

### Tactics [new]
- `idx`: `first | omega | grind [schedule index lemmas]` (W04, measured 49→41 lines on step_gamma).
- `zlean_grind` attribute set: stage equations `@[grind =]`, stage ext `@[grind ext]`,
  "inputs agree → outputs agree" `grind_pattern` with guards (lit/proof_engineering #3; W01 grind
  prototype 6/7).
- char-2 pack: CharTwo simp set; grind ring solver works with `CharP F 2` (W17).
- `@[simps]` on stage records; `gcongr`/`positivity` extensions for probability chains.
- Linters on in the lakefile: unusedVariables.analyzeTactics, unusedTactic (W16).

### VectorCommitment, Kilian [main]/[vc]
Existing. Hazard: z-lean declares OracleSpec/OracleComp at root namespace, clashing with VCVio
(zlean_survey) — namespace before any ArkLib/VCVio co-import. Missing: multi-round BCS/Fiat–Shamir
compiler (no branch has it; z-tech/linear-codes has a `sorry` placeholder).

## Minimal client interface (what the next protocol writes)

Per protocol:
1. **Relation and encoding**: relation `R`, statement/witness encodings into the IOP's native
   relation (`Lift.Encoding`).
2. **Round records** (one per round kind, reused across rounds by `repeat`/`foreach`):
   - message type and physical layout (Layout), challenge type;
   - claim types before/after and the verifier update `next : Claim → Msg → Chal → Claim`;
   - honest step (prepare message before the challenge, update private state after) and its local
     invariant preservation;
   - soundness: the bad-challenge set at a fixed prefix and its size bound (the real math:
     Schwartz–Zippel, correlated agreement, spot-check bound) plus falsity propagation outside it;
   - privacy: the mask/coin block, its image (additive map) and surjectivity onto the disclosed
     positions within the pad budget;
   - reads: the read expression for the oracle cells it opens.
3. **Code instance**: code family + capability proofs (U, CA, PAD) — via ArkLib for RS.
4. **Parameters**: a profile table and its admissibility by `decide +kernel`; error ledger is
   derived (sum over the schedule) rather than written.
5. **Public theorems**: instantiations of the generic capstone (completeness, RBR KS with named
   extractor, HVZK with named simulator, query bound), plus the committed-verifier statements.

Library supplies: compilation to the IOP, composition of all four properties, prefix causality,
error-ledger summation, extractor composition, simulator composition, read-set/query bound,
authenticated reads and binding-break extraction, statement transport between generated and
reference executions.

## Size references for the next client
- ArkLib Spartan (no ZK): 3,418 lines (lit/arklib_client_study.md); ArkLib Plonk 3,606; FRI 9,194.
- Frozen held-out masked-sum client on today's z-lean: 140–166 lines (heldout/H02Proof.lean).
- ArkLib-based estimate for Zook: ≈12,000 lines central (9.8k–15.7k), gaps: HVZK in the
  query-answer view, code switching, char-2 fold stage, masked sumcheck (arklib_client_study).
- RESUME budget for Zook on the proposed layer: 3,000 lines (design budget, unmeasured).

## Proposed upstream bundle for the stage layer (measured 19:49; decision for the user)

The proposal is to upstream to z-lean IOPKnowledge, on top of Stages (pin; soundness side already
there). Code lines use the W33 counter. Every file compiles in scratch against the c5f0499 oleans
with standard axioms only (final regression 22:39). The c10fa0e4 Stages change is additive (`testPair`);
86d6eb21 does not touch Stages (its five changed files are listed in W54).

| Order | File | Lines | Content | Depends on |
|---:|---|---:|---|---|
| 1 | pilot StageProgram, CausalRounds, StageContract, StageIOP, HonestStageIOP, ObservedVerifier | 384 | compile a Block to a public-coin IOP; compiled knowledge; honest completeness; read expressions and query bound | Stages, Contract |
| 2 | RepCursor | 37 | repeated-row schedule and cursor lemmas | 1 |
| 3 | SeqCursor | 59 | `cursor_ge_length`, cursors of `seq` | 2 |
| 4 | SeqLayout | 75 | HEq transports, `Block.Layout.seq` | 3 |
| 5 | SeqSteps | 96 | `Prep.shift`, `Steps`, `steps_seq`, `complete_of_steps` | 4 |
| 6 | ForEach | 47 | `loopLayout`, `steps_loop` (varying claims, composite rows) | 5 |
| 7 | ReadAll | 12 | FinalLaw by `rfl` for the read-all verifier | 1 |
| 8 | HVZK | 24 | `Authoring.hvzk` from the per-ρ law of read answers | 1, JointLaw |
| 9 | Reject, CastEnd | 29 | verifier reject sink; end-claim cast | Stages |
| 10 | HeadRepeat (optional) | 128 | cast-free run and completeness for head + repeat; subsumed in generality by 5–6; its `valid_run` FinalLaw is no longer needed for sublinear reads, which get FinalLaw by `rfl` on the composable path (W49–W50) | 2 |
| 11 | ProductLaw2, AnswerSplit, AnswerLocal, LoopLaw, LoopSplit (added 22:33–22:44) | 122 | per-phase answer laws compose into the law of a `seq` block's answer table (W56–W57); per-row laws and the loop answer table through `foreach` (W58) | 8, JointLaw |
| | **Total (without HeadRepeat)** | **763** | | |

Import check (22:42): no bundle module imports Zook, Review or Upstreaming. The files that do are tools
(AuditSurface, Liveness, ZookClosure), Zook-side experiments (Grind*, StepGamma*, PairEquiv,
RoundStepCombinator) and the pilot's Zook refinements (StageZook*, Zook*, FoldReplay, RepeatFold), none in the bundle.

Row 11 is not in the 763/777 totals; with it the bundle is ≈885–899 lines.

Recount at 22:24 with the session's other counter (scratchpad codelines.py, nonblank noncomment) on
the same files: pilots 403, RepCursor 36, SeqCursor 59, SeqLayout 75, SeqSteps 96, ForEach 47,
ReadAll 12, HVZK 23, Reject 16 + CastEnd 10: **777** [M]. The two counters differ by ≈2%. Quote the
bundle as ≈760–780 lines.

Examples to ship with it (non-trivial, each with completeness and RBR KS or full `Fulfils`):
E2EFoldVar3 (88), E2EContract (+14), MaskedOpen (59), SumcheckIOP2 (146) + SumcheckMv (148) +
SumcheckCMv (20), LoopClient (53), ZookShape (104), SpotIOP (115), SpotMany (110) / SpotManyTight (126, switch error from SpotCheck.prob_zeta_le), MaskedSeq (97) / MaskedSeq2 (92, on AnswerLocal), composite-block HVZK.

Before upstreaming:
- make `len`/`Rnd` explicit in `loopLayout`/`steps_loop` (W46);
- make `m`/`n` explicit in AnswerSplit's `split`/`join`/`join_split` (W57: `?m + ?n =?= 2` does not unify);
- add the CI dead-code gate (F03) for the bundle;
- namespace under `IOPKnowledge.Stage`.

Not included: read-expression locality for FinalLaw (F02) for verifiers that do not fit the query-round
pattern (sublinear reads that fit it need nothing new: W49–W50, SpotIOP/SpotMany). HVZK composition for
per-phase coins is row 11 (ProductLaw2 20, as a corollary of JointLaw.prob_joint_of_fiber; AnswerSplit 29;
AnswerLocal 21; LoopLaw 24; LoopSplit 28); each client still shows that phase k's honest proof strings depend
only on its coins (MaskedSeq 24 lines; 19 on AnswerLocal in MaskedSeq2, 92 lines in total; W57/W59). Shared masks across phases, as in Zook, stay with D1.
