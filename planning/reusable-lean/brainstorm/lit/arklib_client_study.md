# ArkLib as a framework for a Zook-like client: what the client must write

Date: 2026-12-04. Read-only study.

**Sources.**
- The pinned checkout `bizook/.lake/packages/Arklib`: commit `51a35e41` (2026-11-17), Lean v4.35.0. All `file:line` references below are to this checkout unless they say *main*.
- ArkLib `main` on GitHub at `c2a741be` (2026-12-04), Lean v4.36.0. It is 158 commits ahead of the pin. I read it through `gh api`.
- For Zook-side facts: `Zook/Char2/Capstone/TargetsRev2.lean`, `planning/reusable-lean/component-map.json` and `../z-lean/IOPKnowledge/Contract.lean`.

**Status of the evidence.** Every claim about ArkLib below comes from reading source. Nothing was built.

- **Measured:** line counts and `sorry` scans. I counted lines with `wc -l` and found `sorry` with grep.
- **Estimated:** the line estimate in §5 is an estimate, and it is labelled that way.

---

## 1. Spartan (ArkLib/ProofSystem/Spartan, 3,418 lines, 20 files)

### 1.1 File-by-file

| Path (under `ArkLib/ProofSystem/Spartan/`) | Lines | Role |
|---|---:|---|
| `Basic.lean` | 26 | Glue: barrel file and module documentation (states the headline theorems and the error `(4s+2t+1)/|R|`). |
| `Error.lean` | 31 | Algebra: the error ledger. Defines `totalError s t q = (4s+2t+1)/q` (`:19`) and proves `error_ledger` (`:24`), a `ring` identity. |
| `Context.lean` | 66 | Spec: the public statement records at the stage boundaries. |
| `Algebra/Layout.lean` | 156 | Algebra: power-of-two padding, `embedWitness`/`pullbackWitness`, and `embedding_relation_iff`. |
| `Algebra/Identities.lean` | 262 | Algebra: R1CS ⇔ residual MLE identities and the degree bounds of the virtual polynomials (`firstVirtual_degree_le_three` `:149`). |
| `Algebra/Computable.lean` | 148 | Algebra/protocol: executable `CPoly` versions of the virtual polynomials, with `*_toPolynomial` refinement lemmas. |
| `Algebra/Realization.lean` | 135 | Algebra/protocol: oracle-evaluation formulas (`eqWeight`, `matrixEval`, …), with `*_realizes` lemmas. |
| `WitnessAttachment.lean` | 205 | Protocol + completeness + knowledge soundness for stage 0. The prover sends the padded witness table as an oracle, built through `SendSingleWitness`. The extractor is `rbrExtractor` (`:156`), which restricts the sent table. |
| `ZeroCheck/Relation.lean` | 74 | Spec + algebra: the zero-check relations. |
| `ZeroCheck/Reduction.lean` | 111 | Stage 1 is the `Component/RandomEvaluation` instance. It proves completeness and knowledge soundness at error `ℓ_m/|R|`. |
| `Sumcheck/VirtualOracle.lean` | 98 | Protocol: oracle programs that answer queries to the virtual polynomial by querying the retained tables. |
| `Sumcheck/First.lean` | 419 | Glue + completeness + knowledge soundness. Stage 2 lifts generic degree-3 sumcheck through an `ExecutableLens`. |
| `Evaluation/Relation.lean` | 76 | Spec. |
| `Evaluation/Reduction.lean` | 168 | Stage 3, `SendEvaluations`: protocol + completeness + knowledge soundness, with error 0 and no challenge. |
| `Batching/Relation.lean` | 115 | Spec + algebra: `independent_batch_collision_eq_inv_card` (`:104`), the per-challenge bound. |
| `Batching/Reduction.lean` | 184 | Stage 4: protocol + completeness + knowledge soundness at error `1/|F|`. |
| `Sumcheck/Second.lean` | 429 | Glue + completeness + knowledge soundness. Stage 5 lifts degree-2 sumcheck. |
| `Terminal.lean` | 232 | Stage 6: a 0-round final oracle check, with protocol + completeness + knowledge soundness at error 0. |
| `Protocol.lean` | 210 | Protocol assembly (`seqCompose` of the 7 stages, instance tables) and assembled completeness. |
| `Security.lean` | 273 | Knowledge-soundness assembly: extractor, knowledge state, error routing and headline theorems. |

**Rough split by role** (my classification of the table):
- about 1,000 lines of algebra and spec;
- about 1,750 lines of per-stage protocol, completeness and soundness;
- about 480 lines of assembly;
- about 100 lines of executable oracle programs.

The two lifted sumcheck stages cost about 420 lines each, even though the sumcheck soundness itself is reused. That cost is lens plumbing: the lens, its `IsComplete` and `IsKnowledgeSound` instances, and certificate selection.

### 1.2 Final theorems (quoted)

`Protocol.lean:182`:
```lean
theorem perfectCompleteness :
    (oracleReduction (R := R) sz oSpec).perfectCompleteness init impl
      (WitnessAttachment.relIn sz) (Terminal.relOut params) := by
```
`Security.lean:179`. This is the named round-by-round certificate: each combined challenge gets its stage's error.
```lean
theorem rbrKnowledgeSoundnessWith :
    (oracleReduction (R := R) sz oSpec).verifier.toVerifier.rbrKnowledgeSoundnessWith
      init impl (WitnessAttachment.relIn sz) (Terminal.relOut params) _
      (rbrExtractor (R := R) sz oSpec init impl)
      (knowledgeStateFunction (R := R) sz oSpec init impl)
      (challengeError (R := R) sz) := by
```
The per-stage errors are listed in `Security.lean:79-86`:
- zero-check: `ℓ_m/|R|`;
- sumcheck 1: `3/|R|` per round;
- batching: `1/|R|`;
- sumcheck 2: `2/|R|` per round;
- all other stages: 0.

`Security.lean:242` and `:252`:
```lean
theorem knowledgeSoundnessWith_straightlineExtractor :
    (oracleReduction (R := R) sz oSpec).verifier.knowledgeSoundnessWith init impl
      (WitnessAttachment.relIn sz) (Terminal.relOut params)
      (straightlineExtractor (R := R) sz oSpec)
      (totalError (params).ℓ_m (params).ℓ_n (Fintype.card R)) := by
theorem knowledgeSoundness :
    (oracleReduction (R := R) sz oSpec).verifier.knowledgeSoundness init impl
      (WitnessAttachment.relIn sz) (Terminal.relOut params)
      (totalError (params).ℓ_m (params).ℓ_n (Fintype.card R)) :=
```
Also proved:
- `knowledgeSoundness_clipped` (`:260`), with error `min 1 …`;
- `foldExtractor_eq_straightlineExtractor` (`:152`): the composed backward extractor equals an executable extractor that reads the first message.

### 1.3 What Spartan proves and what it does not

- **Proved:**
  - perfect completeness;
  - **round-by-round knowledge soundness** with a named extractor and a named knowledge state, with the per-challenge errors above;
  - ordinary knowledge soundness with error `(4s + 2t + 1)/|R|`.
- **Round-by-round soundness** is not stated separately. It follows from `rbrKnowledgeSoundness_implies_rbrSoundness` (`OracleReduction/Security/Implications.lean:39`).
- **Zero knowledge:** none. The witness table is sent in the clear as an oracle (`WitnessAttachment`), so this Spartan is the plain PIOP. It has no polynomial commitment, no masking, and no Fiat–Shamir or BCS step.
- **`sorry`:** none in `Spartan/`, `Sumcheck/` or `Component/`. Repo-wide, only two live `sorry`s remain:
  - `Data/CodingTheory/ProximityGap/CapacityBounds.lean:341` (KKH26), removed on main by #1512 and #1589;
  - `Data/CodingTheory/ListDecodability/Bounds/ReedSolomon.lean:729` (AGL24), proved on main by #1541.

  Neither sits on the import path of any protocol directory, judging by direct imports.
- **Spartan on main** is unchanged apart from a universe annotation: the diff of `Security.lean` against main is the single line `OracleSpec.{0,0}` → `OracleSpec`. Spartan is still in the legacy `OracleReduction` layer, and ROADMAP says its interaction-layer port "is not yet written".

---

## 2. The client interface

### 2.1 Objects a client defines

Per stage `i`, following the Spartan pattern (`Protocol.lean`, `Security.lean` and each stage file):

1. **Shape.** `pSpec : ProtocolSpec nᵢ` (the direction and type of each message), an `OracleInterface` instance for each message type, and a `SampleableType` instance for each challenge type.
2. **Context types** at the boundaries: `Stmt i`, `OStmt i j` (oracle statements, each with an `OracleInterface`) and `Wit i`.
3. **Honest `OracleProver`.** It is a round-indexed state machine: `PrvState`, `input`, `sendMessage`, `receiveChallenge`, `output`. It also needs an `OutputIsPure` instance, which seqCompose completeness requires.
4. **`OracleVerifier`.** This is `verify : Stmt → Challenges → OptionT (OracleComp (oSpec + [OStmt]ₒ + [Msg]ₒ)) StmtOut` plus an `outputOracle` embedding that says which oracles are retained.
5. **Relations** `relIn` and `relOut`, each a `Set ((Stmt × ∀ j, OStmt j) × Wit)`.
6. **`Verifier.GuardedForm`** for `verifier.toVerifier`. It is a `structure` holding `check : StmtIn → FullTranscript → Bool`, `out` and `verify_eq` (`Security/Guarded.lean:108`). It certifies that the materialized verifier is "if check then pure out else failure", that is, that it makes no ambient-oracle query (`isGuarded_iff_isTotalQueryBound_zero`, `:82`).
7. **`Extractor.RoundByRound`.** It consists of a `WitMid : Fin (n+1) → Type` family and the functions `extractIn`, `extractMid` and `extractOut` (`Security/RoundByRound.lean:77`). It is an unbounded, possibly noncomputable Lean function, with no cost requirement. `Security/Resources.lean` adds an optional measured-program cost.
8. **`Verifier.KnowledgeStateFunction`** (`Security/RoundByRound.lean:217`). Its fields are:
   - `toFun m stmt tr witMid : Prop`;
   - `toFun_empty`: a true initial state yields a related extracted witness;
   - `toFun_next`: prover moves preserve truth backward through `extractMid`;
   - `toFun_full`: positive acceptance probability with a related output implies the final state.

   For pure soundness, `Verifier.StateFunction` (`:188`) has the same shape without witnesses.
9. **Per-challenge error** `εᵢ : pSpec.ChallengeIdx → ℝ≥0`.

For a stage that **reuses** a generic protocol (sumcheck, `RandomEvaluation`), points 3–8 are replaced by lens data (`Sumcheck/First.lean`):
- an `OracleStatement.ExecutableLens` (`LiftContext/Lens.lean:139`, 8 fields): `projStmt`, `materializeInput`, `simulateInput`, `simulateInput_eq`, `liftStmt`, `materializeOutput`, `simulateOutput` and `simulateOutput_eq`. `simulateInput_eq` is the proof that the oracle program for the virtual polynomial is correct.
- an `OracleVerifier.LiftContextOutput`;
- a prover `Context.Lens`;
- an instance of `Context.Lens.IsComplete` (`LiftContext/Lens.lean:423`);
- an instance of `Extractor.Lens.IsKnowledgeSound` (`:499`).

Spartan additionally picks the inner certificate out of the existential sumcheck theorem with `Classical.choice` (`First.lean:345-369`), because `Sumcheck.Spec.oracleVerifier_rbrKnowledgeSoundness` exports only `∃`.

For the **assembly** (`Protocol.lean:37-149`, `Security.lean:37-104`), the client writes:
- `Fin (m+1)`-indexed families `Statement`, `Witness`, `OracleIndex` and `Oracles` (written with `![…]` or `match`);
- `length : Fin m → ℕ`;
- `stageSpec`;
- instance tables built by case split on `i` (`messageInterface`, `challengeSampling`);
- `stage`, `relation`, `stageGuardedForm`, `intermediateWitness`, `extractor`, `knowledgeState` and `error`;
- `stageCertificate`, by `fin_cases i`.

### 2.2 Proof obligations per stage

For each stage, the client proves the following:

- **(a) Completeness.** `(stage i).perfectCompleteness (pure s) impl relᵢ relᵢ₊₁` must hold **for every shared-oracle state `s`**. This "from every state" form is what `seqCompose_perfectCompleteness_of_guarded_verifiers` consumes. Proofs go through `Reduction.perfectCompleteness_of_run_support` and simp over `OptionT`/`simulateQ`; Batching's proof is about 25 lines (`Batching/Reduction.lean:116-140`).
- **(b) The `GuardedForm` equation `verify_eq`.** It is usually `rfl` or a short proof.
- **(c) The `KnowledgeStateFunction` fields.** `toFun_full` is usually discharged with `GuardedForm.check_and_of_prEvent_pos` (`Security/GuardedRoundByRound.lean:48`).
- **(d) The per-challenge bound.** For every input statement, challenge index `i` and **fixed transcript prefix** `tr`:
  ```lean
  Pr{let c ← $ᵗ Challenge i}[∃ w, ¬ K i.castSucc s tr (E.extractMid i s (tr.concat c) w) ∧ K i.succ s (tr.concat c) w] ≤ εᵢ i
  ```
  This is the "fixed-prefix" definition at `Security/RoundByRound.lean:509`. It has no prover quantifier, which makes it a single-challenge probability computation. This is the real cryptographic content: Schwartz–Zippel, collision or correlated-agreement bounds.

For a lifted stage, (a)–(d) become:
- `simulateInput_eq` (proved by oracle-program realization lemmas);
- the two lens-instance proofs, `proj_complete`/`lift_complete` and `proj_knowledgeSound`/`lift_knowledgeSound`, each a short iff between the inner and outer relations (`First.lean:250-322`).

### 2.3 Library theorems that do the composition (signatures quoted from the pinned commit)

**Sequential RBR knowledge composition**, `Composition/Sequential/GuardedRoundByRound.lean:97` (oracle form; the plain form is at `:38`):
```lean
theorem OracleVerifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded {m : ℕ}
    (Stmt : Fin (m + 1) → Type) {ιₛ : Fin (m + 1) → Type}
    (OStmt : (i : Fin (m + 1)) → ιₛ i → Type) [∀ i j, OracleInterface (OStmt i j)]
    (Wit : Fin (m + 1) → Type) {n : Fin m → ℕ} {pSpec : ∀ i, ProtocolSpec (n i)} …
    (rel : ∀ i, Set ((Stmt i × ∀ j, OStmt i j) × Wit i))
    (V : ∀ i, OracleVerifier oSpec (Stmt i.castSucc) (OStmt i.castSucc) (Stmt i.succ) (OStmt i.succ) (pSpec i))
    (G : ∀ i, (V i).toVerifier.GuardedForm)
    {WitMid : ∀ i, Fin (n i + 1) → Type}
    (E : ∀ i, Extractor.RoundByRound oSpec (Stmt i.castSucc × ∀ j, OStmt i.castSucc j) (Wit i.castSucc) (Wit i.succ) (pSpec i) (WitMid i))
    (K : ∀ i, (V i).toVerifier.KnowledgeStateFunction init impl (rel i.castSucc) (rel i.succ) (E i))
    (ε : ∀ i, (pSpec i).ChallengeIdx → ℝ≥0)
    (h : ∀ i, (V i).toVerifier.rbrKnowledgeSoundnessWith init impl (rel i.castSucc) (rel i.succ) (WitMid i) (E i) (K i) (ε i)) :
    (OracleVerifier.seqCompose Stmt OStmt V).toVerifier.rbrKnowledgeSoundnessWith init impl
      (rel 0) (rel (Fin.last m)) _
      (Extractor.RoundByRound.seqCompose (fun i => Stmt i × ∀ j, OStmt i j) Wit (fun i => (V i).toVerifier) G E)
      (seqComposeKnowledgeStateFunction Stmt OStmt Wit rel V G E K)
      (fun combinedIdx => letI ij := seqComposeChallengeIdxToSigma combinedIdx; ε ij.1 ij.2)
```
The existential form is at `:127`.

**Binary append**, `Composition/Sequential/Append/GuardedRoundByRound.lean:573`. It requires only the *first* verifier to be guarded:
```lean
theorem append_rbrKnowledgeSoundnessWith_of_guarded_first (V₁ …) (V₂ …) (G₁ : V₁.GuardedForm) … (h₁ …) (h₂ …) :
    (V₁.append V₂).rbrKnowledgeSoundnessWith init impl rel₁ rel₃ _ (E₁.append E₂ G₁.out) (K₁.appendGuarded G₁ K₂)
      (Sum.elim ε₁ ε₂ ∘ ChallengeIdx.sumEquiv.symm)
```

**Completeness of a chain**, `Composition/Sequential/OracleCompleteness.lean:103`. It takes:
- `(hP : ∀ i, (R i).prover.OutputIsPure)`;
- `(hV : ∀ i, (R i).toReduction.verifier.GuardedForm)`;
- `(h : ∀ i s, (R i).perfectCompleteness (pure s) impl (rel i.castSucc) (rel i.succ))`.

It returns `(seqCompose Stmt OStmt Wit R).perfectCompleteness init impl (rel 0) (rel (Fin.last m))`. An error-carrying version is at `:77`, and append versions are at `:39` and `:56`.

**Context lift**, `LiftContext/OracleReduction.lean:360` (`liftContext_rbrKnowledgeSoundnessWith`). It takes the stage's `V`, a `LiftContextOutput`, an `[Extractor.Lens.IsKnowledgeSound …]` instance, and inner `E`, `K` and `h`. It returns the same certificate for `V.liftContext stmtLens output` with witness family `fun k => OuterWitOut × WitMid k`. Related declarations:
- the knowledge-state lift `liftContextKnowledgeStateFunction` (`:330`);
- the completeness lift `liftContext_perfectCompleteness` (`:258`);
- the plain-verifier versions in `LiftContext/Reduction.lean:612-824`.

**RBR knowledge → knowledge**, `Security/GuardedBridges.lean:151`:
```lean
theorem OracleVerifier.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith_of_guarded
    (G : V.toVerifier.GuardedForm) (K : V.toVerifier.KnowledgeStateFunction init impl relIn relOut E)
    {ε : pSpec.ChallengeIdx → ℝ≥0}
    (h : V.toVerifier.rbrKnowledgeSoundnessWith init impl relIn relOut WitMid E K ε) :
    V.knowledgeSoundnessWith init impl relIn relOut E.foldExtractor (∑ i, ε i)
```
The extractor is the pure backward fold `foldExtractor` (`:31`).

**Error summation**, `ProtocolSpec/SeqCompose.lean:700` (`sum_seqComposeChallengeIdxToSigma`). Spartan's ledger proof that uses it is `Security.lean:196-228`; it needs a 15-line `change` that spells out all seven stage sums.

**Bad-event route to RBR soundness**, `Security/BadEvents.lean:149`:
```lean
theorem Verifier.rbrSoundness_of_badEvents
    (hterminal : ∀ stmt (tr : pSpec.FullTranscript), stmt ∉ langIn →
      (∀ i : pSpec.ChallengeIdx, ¬ bad i stmt (Transcript.restrict … tr)) →
      Pr{let result ← OptionT.mk do (simulateQ impl (verifier.run stmt tr)).run' (← init)}[result ∈ langOut] = 0)
    (ε : pSpec.ChallengeIdx → ℝ≥0)
    (hbound : ∀ stmt ∉ langIn, ∀ i : pSpec.ChallengeIdx, ∀ tr : Transcript i.val.castSucc pSpec,
      ¬ badEventState langIn bad i.val.castSucc stmt tr →
      Pr{let c ← $ᵗ (pSpec.Challenge i)}[bad i stmt (tr.concat c)] ≤ ε i) :
    verifier.rbrSoundness init impl langIn langOut ε
```
The client supplies `bad : (i : ChallengeIdx) → StmtIn → Transcript i.succ → Prop`, which depends only on the prefix. The library builds the state function as "in the language, or some earlier challenge was bad" (`badEventState`, `:85`). This route gives soundness only, not knowledge soundness.

`GuardedBridges.lean:52` (`KnowledgeStateFunction.foldPrefix_mem_of_no_badEvent`) is the knowledge analogue used inside the bridge. `Fri/Spec/BadEvents.lean` is a client of the bad-event route.

**Other helpers:**
- `Implications.lean:39` (`rbrKnowledgeSoundness_implies_rbrSoundness`);
- `GuardedRoundByRound.lean:77`/`:101`: RBR knowledge soundness for 2-message and challenge-free stages;
- `RoundByRound.lean:89` (`Extractor.RoundByRound.unit`);
- `Component/*`, which gives ready-made stages:
  - `RandomEvaluation`: Schwartz–Zippel identity test, error `d/|F|` or `m/|F|`;
  - `RandomQuery`: test by one random query, with `distanceLE`;
  - `GeneratorBatch`: zero-evading batch, `rbrKnowledgeSoundnessWith_of_prob_le`;
  - `QuotientZeroTest`: error `d/|F|`;
  - `SendWitness`, `SendClaim`, `SendChallenge`, `CheckClaim`, `ReduceClaim`, `DoNothing`, `NoInteraction`.

---

## 3. How ArkLib handles specific concerns

### (a) Per-round sumcheck soundness (Schwartz–Zippel)

The single-round theorem is `Sumcheck/Spec/SingleRound.lean:564` (`verifier_rbrKnowledgeSoundness`):
- witness `Unit`, extractor `RoundByRound.unit`;
- knowledge state = "the input claim is true, or (after the challenge) the sent `q` sums to the target and `q(r) = p(r)`" (`:496-525`).

The bound is `fixed_message_bound` (`:546`). It is `Probability.prob_agreement_of_sum_ne` (`Data/Probability/Instances.lean:103`): two distinct degree-`deg` univariates agree at a uniform `r` with probability at most `deg/|R|`.

The n-round protocol is a `seqCompose` of single rounds. Its proof is one application of `seqCompose_rbrKnowledgeSoundness_of_guarded` (`Spec/General.lean:513-526`), with error `deg/|R|` per challenge.

The general domain `D : Fin m ↪ R` and `boolEmbedding` (`Sumcheck/Domain.lean:156`) need only `[CommRing R] [IsDomain R] [Fintype R]`, so characteristic 2 is fine.

### (b) Oracle reads and query complexity

The verifier queries messages and oracle statements through `OracleInterface` (`OracleReduction/OracleInterface.lean`). For security, `OracleVerifier.toVerifier` materializes every oracle, so queries do not appear in the security statements.

At the pin, query complexity is tracked **only** as structural facts of the form `AllQueriesSatisfy` / `IsQueryBound`, which come from VCVio:
- `Sumcheck/Spec/SingleRound.lean:309` (`oracleVerifier_only_message_queries`);
- `Spartan/Sumcheck/First.lean:211` (`sumcheck_verifier_no_inputPolynomial_queries`).

No protocol proves a numeric verifier query count. `VectorIOR.lean` defines message lengths but no query bound. `Security/Resources.lean` charges *extractor* instructions, not verifier queries.

*Main* adds `Interactive/Oracle/Cost.lean`. It shows that a worst-case weighted query bound transfers through an oracle map (`OracleMap.withAmbient_worstCaseCost`), with supporting files `Oracle/QueriesByMove.lean` and `RoundSpec/Budget.lean`. All of these are in the new interaction layer only.

### (c) Zero knowledge and simulators

**At the pin.**
- The only ZK object is a stub, `structure Reduction.Simulator` (`Security/Basic.lean:424`). It has fields `SimState`, `oracleSim` and `proverSim`.
- `:429` says: "Honest-verifier zero-knowledge is not yet formalized."
- No HVZK, ZK or simulator theorem exists anywhere under `ProofSystem/`.
- `Salt.lean` mentions ZK only as motivation.

**On main** (PRs #1491, #1646, #1654):
- `OracleReduction/InteractiveProof/ZeroKnowledge.lean` (legacy layer, 143 lines):
  - `honestVerifierView` (`:65`);
  - `honestVerifierZeroKnowledgeWithSimulator` (`:91`), a total-variation bound;
  - `honestVerifierZeroKnowledge` (`:108`);
  - `honestVerifierZeroKnowledge_of_uniqueWitness` (`:116`).
- `Interactive/Security/ZeroKnowledge.lean` (146 lines):
  - `HonestVerifierSimulator := StmtIn → ProbComp view`;
  - `hvzkWith` and `hvzk`;
  - `hvzk_of_witness_independent`: if `honestVerifierView world stmt (witness u) =ᵈ … (witness v)` holds for all related `u, v`, then `hvzk … (fun _ => 0)`. The simulator is chosen classically by running the honest prover on some witness;
  - `hvzk_of_uniqueWitness`.
- `Interactive/Security/LegacyZeroKnowledge.lean` bridges legacy HVZK into the new layer (`hvzkWith_embedReduction`).
- NIZK and NARG ZK: `Interactive/NonInteractive/ZeroKnowledge.lean`, `NonInteractiveArgument/ZeroKnowledge.lean`.

**Crucially, every view on main is a public-coin IP view.** The legacy view is `IPVerifierView := StmtIn × pSpec.FullTranscript`; the interaction-layer view is `Path × PlainView` over `plainRoles`. The view therefore contains every prover message **in full**.

For an IOP, that is the wrong notion. Zook's oracle messages, the encoded and masked codewords, would be revealed in full. The correct IOP view is the statement, the challenges and **only the query answers**, as in z-lean's `View := Stmt × Seq Rand k × QueryAnswers` (`z-lean/IOPKnowledge/Contract.lean:119`), which Zook's `ZeroKnowledgeWith` uses (`TargetsRev2.lean:1137`).

There is no oracle-view (ZK-IOP) HVZK in either layer. There are no masking or uniformity lemmas, and no simulator for any protocol. ROADMAP lists "zero knowledge" under "Further protocols and properties … as concrete clients require them".

### (d) Fiat–Shamir and BCS

**At the pin.**
- `FiatShamir/Basic.lean` defines the basic (slow) transform: `Prover.fiatShamir` (`:136`), `Verifier.fiatShamir` (`:152`), `Reduction.fiatShamir` (`:162`).
- `FiatShamir/Completeness.lean` proves:
  - `fiatShamir_perfectCompleteness` (`:671`), for every fixed challenge table;
  - `fiatShamir_completeness_randomOracle` (`:720`), with a lazy random oracle.
- Soundness is an open `-- TODO` at `Completeness.lean:747`: "state-restoration (knowledge) soundness implies (knowledge) soundness after Fiat-Shamir". It is not a `sorry`; it is simply absent.
- `BCS/Basic.lean` (73 lines) is documentation plus `ProtocolSpec.renameMessage`. Its docstring says: "The generalized BCS transformation is not yet formalized."
- Nothing here is `sorry`; the missing results are simply unstated.

**On main.**
- `Interactive/FiatShamir/{Compiler,Completeness,Soundness,KnowledgeSoundness,Extractor}.lean`:
  - "Fiat–Shamir soundness is state-restoration soundness" (#1653);
  - RBR ⇒ state-restoration soundness (`Interactive/Security/StateRestoration/OfRoundByRound.lean`, #1648);
  - NARG composition, programmable oracles and NIZK (#1654).
- The legacy NARG Fiat–Shamir lives in `OracleReduction/NARG/FiatShamir/` and includes duplex-sponge perfect completeness.
- BCS: still a design document (`docs/design/04-oracle-elimination-compiler.md`, issue #627). ROADMAP: "duplex-sponge security and zero-knowledge proofs remain to be formalized".

### (e) Casts between transcripts of different index types

**The cast libraries.**
- `OracleReduction/Cast.lean` (472 lines) provides `DCast` instances for provers, verifiers and reductions along a `ProtocolSpec` equality. It also provides the transfer lemmas `Verifier.cast_rbrKnowledgeSoundness` and `OracleVerifier.cast_toVerifier`.
- `CastIdx.lean` (111 lines) casts along equalities of the *statement index* (for example `k*ϑ + ϑ` versus `(k+1)*ϑ`). It provides `OracleVerifier.castIdx_rbrKnowledgeSoundness`.
- `ProtocolSpec/Cast.lean` (228 lines) does the same for `ProtocolSpec` itself.

**Who uses them.** No file under `Spartan`, `Sumcheck` or `Component` imports a cast module. Only `Binius/BinaryBasefold/CoreInteractionPhase/Protocol.lean` does.

**How much cast pain clients actually show.** Counted by grep over `cast`, `HEq` and `▸`:
- Spartan: 11 cast or HEq tokens, 44 `change`, 4 `erw` in 3,418 lines;
- Sumcheck: 45 / 100 / 21 in 9,097 lines;
- Component: 4 / 27 / 6.

**Where the pain shows up.**
- Reading a message out of a composed transcript needs a type-equality lemma: `firstMessage_type` (`Security.lean:117`) via `Fin.vflatten_embedSum`, followed by `cast` in `straightlineExtractor` (`:125`).
- Error-ledger routing needs large `change` blocks (`Security.lean:211-222`).
- Composed lengths are `Fin.vsum (fun _ => 2)`, so prefix indices go through `seqComposeChallengeIdxToSigma`.
- `rbrExtractor.foldPrefix` reasoning requires `erw [foldPrefix_succ]` and manual `Fin` arithmetic (`Security.lean:131-150`).

**What a client avoids.** Spartan avoids most casts by:
- keeping every stage's statement types definitionally distinct (`![…]` tables);
- using `match` for oracle families;
- never re-indexing within a stage.

**What a Zook client would face.** A variable number of folds per level (`μ_s`) makes level boundaries `Fin.vsum` expressions, where Binius needed `CastIdx`. So expect casts there.

The README on main lists "provers are round-indexed state machines composed with casts" among the legacy layer's structural limits.

---

## 4. Mapping Zook's components to ArkLib

| Zook component | Closest ArkLib equivalent (pinned commit) | Coverage |
|---|---|---|
| R1CS relation, padding, MLE identities | `ProofSystem/ConstraintSystem/R1CS.lean`; `Spartan/Algebra/{Layout,Identities,Computable,Realization}` | **High.** Zook already imports `R1CS` and `Spartan.Algebra.Layout`. |
| Zero-check point (before the masked sumcheck) | `Component/RandomEvaluation` (`oracleVerifier_rbrKnowledgeSoundnessWith_of_degreeOf_le_one`, `:155`), as used by `Spartan/ZeroCheck/Reduction.lean` | **High.** |
| Masked sumcheck, ℓ rounds, degree 3 | `Sumcheck/Spec/General.lean:513` (`oracleVerifier_rbrKnowledgeSoundness`, error `deg/|R|`), lifted via `ExecutableLens` as in `Spartan/Sumcheck/First.lean` (also degree 3) | **Partial.** Sumcheck soundness on the *virtual* polynomial `f + mask` is reusable. The **mask** (committed masking polynomial, characteristic-2 mask algebra, the claim adjustment) has no ArkLib analogue: it must be a client-side virtual polynomial, plus a stage that sends or commits the mask. |
| λ and η batching rounds | `Spartan/Batching` (independent coefficients, `1/|F|`); `Component/GeneratorBatch` (zero-evading generator, `rbrKnowledgeSoundnessWith_of_prob_le`) | **High** for the pattern. Each new batching rule needs about 150–300 lines. |
| Per-level folds (μ folds per level, degree-1 claim in the fold challenge, correlated-agreement bound) | `Binius/BinaryBasefold/Steps/Fold.lean` (940 lines), `Soundness/Incremental.lean:124` (characteristic 2, additive NTT, unique-decoding DG25 `ReedSolomon_ProximityGapAffineLines_UniqueDecoding`, `Data/CodingTheory/ProximityGap/DG25/ReedSolomon.lean:44`, lifted to interleaved codes in `DG25/MainResults.lean:863`). Also `Fri/FoldingSoundness.lean:132` (characteristic ≠ 2 via `NonBinaryField`) and BCIKS20 CA (`ProximityGap/BCIKS20/AffineLines/{Main,UniqueDecoding}.lean`, proved). | **Partial.** The CA mathematics is reusable (field-generic, proved). Binius is the only characteristic-2 folding protocol, but its relations, state and oracle layout are Basefold-specific, so the stage itself would be client code modelled on Binius. FRI is unusable in characteristic 2. |
| Inter-level switch (code switching, spot-check queries `Q_s`, challenge ζ) | No code-switching protocol. Partial building blocks: `Stir/OutOfDomSmpl.lean` and `Stir/Quotienting.lean` (standalone lemmas, no protocol; OOD sampling takes list decodability as a hypothesis); `RingSwitching/Packing/*` (*ring* switching, a different technique); `Binius/FRIBinius/RingSwitch.lean`. | **None** at protocol level. The bound (1−δ)^Q spot check is pattern-available, see the next row. |
| Blinded terminal check (γ round + final row spot checks) | `ToyProblem/Spec/General.lean:1368` (combine with γ, spot-check t positions, errors `certifiedGammaError` and `(1−δ)^t`); `Binius/BinaryBasefold/QueryPhase/Soundness.lean:593`; `Fri/QuerySoundness.lean:188` (`(1−min θ δ)^t`); `Component/RandomQuery` | **Partial.** Spot-check soundness patterns exist. **Blinding** has no analogue. |
| Named extractor (decode the first committed word) | Spartan `straightlineExtractor` (reads first message, `Security.lean:125`) and `foldExtractor_eq_straightlineExtractor`. Decoding-based extraction: `Binius/BinaryBasefold/Steps/FinalSumcheck/Extraction.lean` (1,085 lines), `Fri/Spec/ExtractionCorrectness.lean`, `ToyProblem/Spec/ErasureDecoder.lean`. `Data/CodingTheory/BerlekampWelch` (already imported by Zook). | **Partial.** The framework gives the named composed extractor for free (`Extractor.RoundByRound.seqCompose` + `foldExtractor`). The client writes each stage's `extractMid` (identity for most stages) and the decode at the commitment stage, plus a lemma that the fold equals "decode word 0". |
| HVZK simulator (masks make views uniform) | Pinned: **none** (`Security/Basic.lean:429`). Main: IP-view `hvzk` / `hvzk_of_witness_independent`. | **None** for an IOP. Main's lemma is the right *shape* (zero error from witness-independence of the view) but the wrong *view*. Zook's mask-uniformity argument and simulator have no ArkLib support. |
| Query bounds and concrete profiles | Pinned: structural `AllQueriesSatisfy` only. Main: `Interactive/Oracle/Cost.lean` (weighted bound through oracle maps, new layer). | **Minimal.** |
| Execution conformance and claim-state machinery (Zook component 06) | Replaced by the framework: `OracleReduction.seqCompose` execution, `GuardedForm`, `KnowledgeStateFunction`, and the guarded bridges. | **High.** This is where the framework pays off. |
| Error ledger summation | `sum_seqComposeChallengeIdxToSigma` (`ProtocolSpec/SeqCompose.lean:700`) | **High** for the summation. The concrete profile numbers remain client code. |

---

## 5. Line estimate for a Zook client on ArkLib, and what ArkLib lacks

### 5.1 Calibration from Spartan (measured)

| Stage kind | Lines | Example |
|---|---:|---|
| Reused-and-lifted stage | ≈ 420 | `First`/`Second` |
| Simple custom stage, with its relation file | ≈ 180–300 | `Batching` 299, `Evaluation` 244, `Terminal` 232 |
| Assembly | ≈ 480 for 7 stages (≈ 70 per stage) | `Protocol.lean` + `Security.lean` |

Algebra was about 700 lines. Binius, the nearest characteristic-2 folding client, spends about 19k lines; most of that is code and folding mathematics plus per-step state machinery.

### 5.2 Zook baseline (measured from `component-map.json`, code lines)

22,411 code lines across the 14 components. The largest are:

| Component | Code lines |
|---|---:|
| 08 knowledge-soundness stage composition | 2,708 |
| 02 codes | 2,365 |
| 06 claim state/conformance | 2,251 |
| 12 specs | 2,208 |
| 11 budgets/profiles | 1,962 |
| 09 HVZK | 1,875 |
| 07 completeness | 1,673 |
| 03 sumcheck/mask | 1,660 |

The user's figure is ~17k proof lines.

### 5.3 Estimate of a Zook client written against the pinned ArkLib (this is an estimate)

| Part | Estimate | Reasoning |
|---|---:|---|
| Stage files (protocol + completeness + knowledge soundness), see below | 3,300–4,600 | Itemized below. |
| Assembly, nested `seqCompose` over levels with variable μ_s, error routing and ledger | 700–1,100 | Spartan's 480, scaled up for the nested, shape-dependent schedule and `Fin.vsum` index casts. |
| Executable honest prover and verifier as `OracleProver`/`OracleVerifier` state machines, plus oracle programs for virtual polynomials | 800–1,200 | Replaces part of component 05. |
| Code mathematics not in ArkLib | 1,000–1,800 | Zook's interleaved RS layout, characteristic-2 basis glue, distance, and CA instantiation for Zook parameters. Draws on the ArkLib RS, BerlekampWelch, DG25 and BCIKS20 already imported. |
| R1CS and characteristic-2 mask algebra beyond Spartan's | 800–1,200 | |
| HVZK: oracle-view ZK definition over `OracleComp` semantics + simulator + mask uniformity | 1,500–2,500 | Component 09 is 1,875 lines today. Expressing view distributions as `OracleComp` programs, rather than finite `prob` over coins, is likely no cheaper. |
| Query bounds + concrete profiles | 800–1,500 | |
| Spec restatement, plus a **bridge** from ArkLib's `knowledgeSoundness` to the frozen z-lean `IOP.KnowledgeSound`/`ZeroKnowledgeWith` targets | 900–1,800 | Needed if `TargetsRev2` stays frozen, because ArkLib's fixed-prefix, `OptionT`-monadic notions differ from Chiesa–Yogev's prover-quantified definition. |
| **Total** | **≈ 9,800–15,700 code lines (central ≈ 12,000)** | |

The stage-file line items:

| Stage | Estimate |
|---|---:|
| Witness/commitment stage with decode extractor | 400–600 |
| Zero-check | ~120 |
| Masked sumcheck lifted through a lens | 450–600 |
| λ batching + η batching | 400–600 |
| Fold stage, parametric in level | 700–1,000 |
| Switch stage | 700–1,000 |
| Blinded terminal stage | 400–600 |

**Net effect.** The central estimate is about 45% below today's 22.4k. The savings come almost entirely from three places:
- component 06 (claim-state/conformance) disappears into ArkLib execution and guarded forms;
- component 08 (stage composition) shrinks to `seqCompose_*` applications;
- component 07 completeness becomes per-stage `perfectCompleteness` plus one chain theorem.

The estimated savings in components 02, 03, 09 and 11 are small.

**Two items absorb a large share of the saving:**
- the bridge to the frozen z-lean targets;
- re-expressing the HVZK argument in monadic semantics.

If the targets were restated natively in ArkLib, the bridge line goes away.

### 5.4 What ArkLib lacks for Zook (ranked)

1. **An oracle-view HVZK / ZK-IOP framework.** The pin has none. Main's HVZK reveals full transcripts, which is wrong for IOPs. There are no simulator-composition theorems (sequential HVZK composition, lifting through lenses), and no masking or uniformity lemmas. This is Zook's component 09, essentially untouched.
2. **Code switching between levels**, with spot-check queries and an out-of-domain challenge. No protocol exists; STIR has only standalone lemmas (`Stir/MainThm.lean:15-20` says the protocol is unformalized).
3. **A characteristic-2 folding component for interleaved RS with a reusable interface.** Binius BinaryBasefold is characteristic 2 but monolithic and Basefold-specific. FRI requires `NonBinaryField` (characteristic ≠ 2). The proximity-gap mathematics (DG25 unique decoding, BCIKS20) is reusable and proved.
4. **Masked or ZK sumcheck.** Only plain sumcheck exists. Masks must be modelled as client virtual polynomials, and the characteristic-2 mask algebra is absent.
5. **Verifier query-complexity theorems.** At the pin there are only structural query restrictions. Main has a cost-transfer lemma, but only in the new interaction layer.
6. **Layer instability.** The pinned (legacy) layer is the one with complete Spartan, Sumcheck and Binius proofs. Main's interaction layer has HVZK, Fiat–Shamir soundness and query cost, and is "meant to replace" the legacy layer. ROADMAP promises no backward compatibility, Spartan is not yet ported, and main requires Lean v4.36. A client built on the pin today would need porting later.
7. **The BCS compiler** (oracle → commitment): unformalized in both layers. **Fiat–Shamir soundness**: an open TODO at the pin, done on main in the new layer only.
8. **Shape-dependent schedules.** The legacy `ProtocolSpec n` is fixed-shape. Zook's level structure is fixed per parameter set, so it is expressible, but `Fin.vsum` indexing brings casts (`CastIdx`). The README itself names this as a legacy limitation.
