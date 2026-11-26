# G04 pre-research dossier: contract-transfer route and extractor access

Pre-research for gate G04 ("Freeze contract-transfer route and extractor access"). Date 2026-11-19.
G04 is **not released**: it depends on G03, which waits on G02's independent review. This dossier does
**not** close the gate. Construction B0 (G02 `PLAN.md`) is treated as **provisional** throughout.

**Status: research-complete / needs-resolution.** The comparison, both candidate routes and the extractor-access
analysis are complete, and every structural claim about the two routes is checked in Lean (scratch files, no
sorry, standard axioms only). Three items need coordinator decisions before G04 can be frozen (§14): whether the
capstone must certify a **named** extractor (the contract alone does not force extraction; §4 F5), the decoding
regime (G03), and B0's survival of G02 review.

Contents: §0 bottom line · §1 sources · §2 exact statements · §3 mismatch ledger · §4 Lean-checked facts ·
§5 what E may use · §6 Spartan lead · §7 list decoding (U6) · §8 route R1 · §9 route R2 · §10 task map ·
§11 where the Review state is built · §12 recommendation and proposed freeze text · §13 unverified claims ·
§14 open questions · §15 completion template.

---

## 0. Bottom line

1. **No blanket transfer for a legitimate extractor.** ArkLib's `rbrKnowledgeSoundnessWith` and Review's
   `KnowledgeSound` differ in five places that matter: the Review empty state is false for every statement,
   the Review extractor sees no challenges, it is one map for all rounds, the event involves an adversarial
   continuation, and errors must be rational. The rest (prefix laws, conditioning, Pr versus `prob`) is already
   bridged by integrated tasks I00/I01.
2. **The contract alone does not force extraction.** Its `E` is an arbitrary function. With a witness-*searching*
   `E`, plain round-by-round **soundness** for statements outside the language already implies
   `KnowledgeSound` (proved: `knowledgeSound_of_soundness_searchExtractor`, §4 F5). The knowledge content of the
   capstone therefore depends on a policy ("no satisfiability search", I04 hints) that only a **frozen, named
   extractor** can enforce. Recommendation in §12: G05/G06 freeze `E` as an explicit definition and S06 proves the
   bound for that `E`. This changes no contract or target.
3. **Every Review state is false after the first prover message**, for every statement and every first message
   (proved: `afterProver_zero_eq_false`). So round 1 must pay for extraction from `Π₁`, for every `Π₁` and every
   continuation.
4. **Route R1 (ArkLib to Review transfer) is sound under one factorization hypothesis at round 1 only**
   (proved abstractly: `knowledgeSound_of_witCert`, §4 F4): a witness-indexed RBR certificate plus
   "a true state after the first prover message implies `R x (D x Π₁)`" gives Review `KnowledgeSound` with the
   challenge-free extractor `fun x Π _ => D x (Π 0)` and the same errors. But **no ArkLib certificate exists for
   B0**: R1 would need B0 rebuilt as ArkLib `OracleReduction` stages, and also a transcript, decision and
   probability bridge.
5. **Route R2 (native Review state) has a proved skeleton** (`knowledgeSound_of_firstMessage_badEvents`, §4 F3).
   Its inputs are a decoder `D` of `Π₁`, prefix-fixed bad events, a terminal law, and fixed-prefix bounds. Those
   are exactly I04/I06/S05/I07 for B0. Mathlib, ArkLib and z-lean enter only as fixed-prefix probability lemmas.
6. **Spartan's first-message factorization applies to B0 as a pattern, not as a certificate.** The witness is in
   the first message, before any challenge. B0 replaces the raw table by a padded RS codeword, so
   `D = projW ∘ decL1`. The Spartan stage certificates do not transfer.
7. **U6 (list decoding).** It breaks the B0 extractor unless the selection rule is challenge-free **and** checks
   the relation inside the δ-ball (a policy decision), and every pre-γ error is multiplied by a *proved* list
   size. ArkLib's concrete IRS extractor reads γ and is not admissible. Unique decoding has none of these
   problems (§7).

**Recommended route: R2**, with unique decoding of `W1`, `E := projW ∘ decL1 ∘ (· 0)` and `C := Unit` (§12).

---

## 1. Sources and versions (exact)

| Object | Path | sha256 |
|---|---|---|
| Contract (frozen) | `Review/IOPContract.lean` | `1d8c608a…9b6402` |
| Targets | `Review/ProofTargets.lean` | `207dedc4…89324c` |
| I01 (integrated) | `Bizook/Capstone/Work/I01.lean` | `afff69c5…211d05ea` |
| I00 (integrated) | `Bizook/Capstone/Work/I00.lean` | `621abc8a…34d9997e` |
| G02 plan (B0, provisional) | `evidence/G02/PLAN.md` | `487ba059…09918` |
| G01 ledger | `evidence/G01/REUSE_LEDGER.txt` | `d63dc6b0…fb30` |
| tasks.json (read only) | `Bizook/Scaffold/tasks.json` | `468a7f7e…05333` |

ArkLib: `.lake/packages/Arklib` at **51a35e417c2ebbace76e4fff746d3f521bf1f812** (`git status` clean; Lean 4.35.0;
G01 established that the audited files are identical to the SOURCES pins `a17d4dee`/`608f550b`). Files read in full:
`OracleReduction/Security/{RoundByRound, Basic (§Soundness), GuardedBridges, BadEvents, GuardedRoundByRound, RbrGame}.lean`,
`OracleReduction/Composition/Sequential/{GuardedRoundByRound, Append/GuardedRoundByRound (extractor/state parts)}.lean`,
`ProofSystem/Spartan/{Security, WitnessAttachment, ZeroCheck/Reduction}.lean`,
`ProofSystem/Component/{SendWitness (adapter part), RandomEvaluation, RandomQuery (soundness part)}.lean`,
`ProofSystem/ToyProblem/Spec/General.lean` (relations, GammaState, extractor, round bounds),
`ProofSystem/ToyProblem/Impl/IRS.lean` (extractors). Full sha256 of each: `SOURCES_SHA256.txt`.

Evidence produced here (all under `evidence/G04_prep/`, hashes in `SHA256SUMS`, commands in `COMMANDS.txt`):

| File | Content | Result |
|---|---|---|
| `ExactTypes.lean/.out` | `#check`/`#print` of every declaration quoted below | exit 0 |
| `NativeRoute.lean/.out` | F1, F2, F3, F5 (+ helpers) | exit 0; axioms ⊆ {propext, Classical.choice, Quot.sound} |
| `FactorizationTransfer.lean/.out` | F4 (abstract R1 core) | exit 0; standard axioms |
| `JohnsonExponentCheck.lean/.out` | exponent type in `rs_mcaError_le_in_johnson_range` | `(1/2 : ℝ)`, not ℕ |

---

## 2. The two statements, verbatim

### 2.1 Review (`IOPContract.IOP`, frozen)

```lean
structure StateFunction where
  afterVerifier : Stmt → (i : ℕ) → Seq (ProofString Sym len) i → Seq Rand i → Bool
  afterProver   : Stmt → (i : ℕ) → Seq (ProofString Sym len) (i + 1) → Seq Rand i → Bool
  empty       : ∀ x pf ρ, afterVerifier x 0 pf ρ = false
  proverMoves : ∀ x i pf ρ, i < π.rounds → afterVerifier x i pf ρ = false →
                  ∀ s, afterProver x i (pf.snoc s) ρ = false
  full        : ∀ x pf ρ, afterVerifier x π.rounds pf ρ = false → π.decision x pf ρ = false

def KnowledgeSound [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (R) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
    (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit) (RBRState : StateFunction π),
    ∀ (x : Stmt) (n : ℕ), n < π.rounds →
    ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
      (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
      (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val → ProofString Sym len (j.val + 1)),
      condProb (Ω := T × Rand (n + 1) × C)
        (fun ω => !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
                  RBRState.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
        (fun ω => !RBRState.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
      ≤ κ (n + 1) x
```

`ProofTargets.Model` fixes `Sym := fun _ => F`, so every proof string is an array of field cells.
`Model.KnowledgeSoundness = protocol.KnowledgeSound R bounds.knowledgeError`, and `BoundsValid` requires `0 ≤ κ`
and `Σ_j κ (j+1) x ≤ budgets.knowledge x < 1`.

### 2.2 ArkLib 51a35e41 (`Verifier`, `Extractor`)

```lean
structure Extractor.RoundByRound (oSpec) (StmtIn WitIn WitOut) (pSpec : ProtocolSpec n) (WitMid : Fin (n+1) → Type) where
  extractIn  : StmtIn → WitMid 0 → WitIn
  extractMid : (m : Fin n) → StmtIn → Transcript m.succ pSpec → WitMid m.succ → WitMid m.castSucc
  extractOut : StmtIn → FullTranscript pSpec → WitOut → WitMid (.last n)

structure Verifier.KnowledgeStateFunction init impl relIn relOut verifier extractor where
  toFun       : (m : Fin (n + 1)) → StmtIn → Transcript m pSpec → WitMid m → Prop
  toFun_empty : ∀ stmtIn witMid, toFun 0 stmtIn default witMid → (stmtIn, extractor.extractIn stmtIn witMid) ∈ relIn
  toFun_next  : ∀ m, pSpec.dir m = .P_to_V → ∀ stmtIn tr msg witMid,
                  toFun m.succ stmtIn (tr.concat msg) witMid →
                  toFun m.castSucc stmtIn tr (extractor.extractMid m stmtIn (tr.concat msg) witMid)
  toFun_full  : ∀ stmtIn tr witOut,
                  Pr{let stmtOut ← OptionT.mk do (simulateQ impl (verifier.run stmtIn tr)).run' (← init)}
                    [(stmtOut, witOut) ∈ relOut] > 0 →
                  toFun (.last n) stmtIn tr (extractor.extractOut stmtIn tr witOut)

def Verifier.rbrKnowledgeSoundnessWith init impl relIn relOut verifier WitMid extractor kSF
    (rbrKnowledgeError : pSpec.ChallengeIdx → ℝ≥0) : Prop :=
  ∀ stmtIn, ∀ i : pSpec.ChallengeIdx, ∀ transcript : Transcript i.1.castSucc pSpec,
    Pr{let challenge ← $ᵗ (pSpec.Challenge i)}[
      ∃ witMid, ¬ kSF i.1.castSucc stmtIn transcript
                    (extractor.extractMid i.1 stmtIn (transcript.concat challenge) witMid) ∧
                kSF i.1.succ stmtIn (transcript.concat challenge) witMid] ≤ rbrKnowledgeError i

def Extractor.Straightline := StmtIn → WitOut → FullTranscript pSpec → QueryLog oSpec → QueryLog oSpec →
                              OptionT (OracleComp oSpec) WitIn
def Verifier.knowledgeSoundnessWith init impl relIn relOut verifier extractor knowledgeError :=
  ∀ Aux stmtIn aux (prover : Prover oSpec StmtIn Aux StmtOut WitOut pSpec), … run with logs …
    Pr{…}[(∀ w ∈ extractedWitIn?, (stmtIn, w) ∉ relIn) ∧ (stmtOut, witOut) ∈ relOut] ≤ knowledgeError
def foldExtractor E := fun stmt w tr _ _ ↦ pure (E.foldPrefix stmt (Fin.last n) tr (E.extractOut stmt tr w))
```

The Spartan instances (all `#check`ed in `ExactTypes.out`):
- `Spartan.rbrKnowledgeSoundnessWith` (error `challengeError`).
- `Spartan.knowledgeSoundnessWith` (extractor `(rbrExtractor …).foldExtractor`).
- `Spartan.knowledgeSoundnessWith_straightlineExtractor` (error `totalError ℓ_m ℓ_n |R|`).
- `Spartan.straightlineExtractor := fun _ _ tr _ _ => pure (pullbackWitness sz (cast _ (tr ⟨0,_⟩)))`.
- `Spartan.foldExtractor_eq_straightlineExtractor`.

---

## 3. Mismatch ledger

Legend: **BT** = is a blanket transfer justified for this axis? **R1** = handling in the ArkLib-to-Review route.
**R2** = handling in the native Review route. Task IDs are the cards in `tasks.json`.

### X1. Quantifier order; one extractor for all rounds
- **Review:** `∃ C E RBRState, ∀ x n …`. A single `E` and a single state serve every statement and **every round
  `n`**. `E` is not told `n`.
- **ArkLib:** `(WitMid, extractor, kSF)` are parameters, then `∀ stmtIn i transcript`. The extractor is a
  *round-indexed family* (`extractIn`, `extractMid m`, `extractOut`). Collapsing it to one map is `foldExtractor`,
  which needs the full transcript, challenges included.
- **BT:** no.
- **R1:** collapse via factorization: `E := D ∘ (·0)` replaces the fold (F4).
- **R2:** `E` is defined directly as one map of `Π₁`.
- **Tasks:** I04.

### X2. Probability space and conditioning
- **Review:** `condProb` over the uniform product `T × Rand (n+1) × C`, conditioned on `¬afterProver n`. The value
  is exact ℚ, and is 0 when the condition has zero mass.
- **ArkLib:** `Pr{$ᵗ Challenge i}` with a **fixed** prefix and no conditioning. The value is in `ℝ≥0∞`, with
  uniformity from `SampleableType`.
- **BT:** yes, already proved.
  - Per-prefix bounds imply the conditional bound: `I01.knowledgeSound_of_fiber` and
    `rbr_round_condProb_le_of_fiber`. These need `0 ≤ κ`, and `condProb_bound_needs_nonneg` shows that is
    necessary.
  - The converse holds with `T = Unit`.
  - `Pr ↔ prob` is `I00.prEvent_le_coe_iff_prob_le`.
- **R1:** I00 then I01.
- **R2:** I01 only (bounds are stated natively in `prob`).
- **Tasks:** I07 (no new theory).

### X3. Prefix law (who picks earlier challenges)
- **Review:** `P₁` chooses `Π₁..Πₙ₊₁` **and** `ρ₁..ρₙ`, with an arbitrary finite law through `T`.
- **ArkLib:** `∀ transcript : Transcript i.castSucc` (earlier challenges arbitrary).
- **BT:** yes. Both are worst-case over prefixes, and I01 handles arbitrary laws.
- **Tasks:** I07.

### X4. Round structure and indexing
- **Review:** `k` rounds, strictly alternating `(Πⱼ : Fin (len j) → F, ρⱼ : Rand j)`, starting with the prover.
  Bounds are indexed by `κ (n+1)`.
- **ArkLib:** `pSpec.dir m` is arbitrary per message, `ChallengeIdx = {m // dir m = V_to_P}`, and composite indices
  go through `seqComposeChallengeIdxToSigma`.
- **BT:** no. Positions must be mapped:
  - ArkLib position `2i` maps to `afterVerifier i`, and position `2i+1` to `afterProver i`.
  - Consecutive prover messages must be bundled into one proof string.
  - Consecutive challenges need an empty proof string (`len j = 0`) between them.
  - A V-first protocol (for example ToyProblem, whose first message is γ) needs an empty first proof string.
  - Spartan's `pSpec` is already strictly P,V,P,V,…; that is a reading of its stage specs, not checked in Lean.
- **R1:** I02 bridges ArkLib's dependent `Transcript` (built with `Fin.vflatten`/`seqCompose`) to Review `Seq`
  (`take`/`snoc`/`glue`). This is heavy.
- **R2:** Review-side schedule only. The `Seq` lemmas `glue_apply_lt`, `snoc_apply_lt`, `take_snoc_of_le` and
  `take_self` are already in `NativeRoute.lean`.
- **Tasks:** I02.

### X5. State type: polarity and witness indexing
- **Review:** `Bool`. `false` means doomed. There is no witness index.
- **ArkLib:** a `Prop` on `(m, stmt, Transcript m, WitMid m)`; `true` means "this intermediate witness is good".
- **BT:** no. Use the ∃-closure (`decide (∃ w, K …)`, classical), as checked in `WitCert.toState` (F4).
- **Tasks:** I05.

### X6. Empty law (the crucial one)
- **Review:** `afterVerifier x 0 pf ρ = false` **for every x**. Hence (F1) `afterProver x 0 Π₁ ρ = false` for every
  `x` and `Π₁`.
- **ArkLib:** `toFun 0 stmt default w → (stmt, extractIn stmt w) ∈ relIn`. The state may be true at 0 for related
  pairs. (`StateFunction` for soundness: `toFun 0 → stmt ∈ langIn`.)
- **BT:** no. Copying ArkLib's ∃-closure violates `empty` whenever the input is related.
- **R1:** shift the state to be false until the first challenge (`0 < i ∧ ∃ w, …`). Round 1 then needs the
  factorization `hfact` (F4).
- **R2:** the state is `[0 < i] ∧ (Valid(Π₁) ∨ earlier bad)`; `Valid` first appears at `afterVerifier 1`.
- **Tasks:** I05, I04.

### X7. Prover-move law
- **Review:** Boolean preservation of `false` for `i < rounds`, for every malicious `s`.
- **ArkLib:** extractor-aware `toFun_next` at `P_to_V` positions: the witness is mapped back by `extractMid`.
- **BT:** yes, for the ∃-closure (proved inside `WitCert.toState`).
- **R2:** proved for `nativeState`, since bad events are functions of prefixes that end at challenges.
- **Tasks:** I05.

### X8. Terminal law and witness discharge
- **Review:** `afterVerifier x k pf ρ = false → decision x pf ρ = false`. Here `decision` is the `Query` program's
  bit, and there is no output witness.
- **ArkLib:** `toFun_full`: a positive-probability output in `relOut` (with `witOut`) implies
  `toFun last (extractOut tr witOut)`. It is phrased as a fresh-`init` shared-oracle experiment.
- **BT:** no. It needs four things:
  - a guarded form, via `Verifier.GuardedForm.check_and_of_prEvent_pos`;
  - `relOut` equal to acceptance/`univ` with `witOut : Unit`;
  - `oSpec = []ₒ`;
  - the decision bridge: Review `decision` equals ArkLib `G.check` on the corresponding transcript, for
    **arbitrary** strings.
- **R2:** the `TerminalLaw`: accept ∧ ¬R(x, D x Π₁) ⇒ ∃ j, bad j (F3). It is deterministic and per transcript.
- **Tasks:** S05 (+ I03 in R1).

### X9. Continuations
- **Review:** `P₂ : Aux → Rand (n+1) → strings j ≥ n+1`. Strings after round `n+1` are written **once** from
  `(aux, ρₙ₊₁)`; later challenges are never sampled. They influence the event **only through `E`**.
- **ArkLib:** there is no continuation. The bad event quantifies `∃ witMid` (a worst-case intermediate witness)
  at the post-challenge position.
- **BT:** no in general: if `E` reads later strings, the Review event depends on adversarial data that no
  prefix state sees.
- **R1, R2:** with `E` reading only `Π₁`, the continuation is irrelevant. `glue_apply_lt` (F2) gives
  `E x (glue …) c = D x (Π₁)`.
- **Tasks:** I04, I07.

### X10. Extractor inputs
- **Review:** `E : Stmt → Seq (ProofString) k → C → Wit`. It gets all proof strings in full and independent
  uniform `c`. It is total and sees no challenges.
- **ArkLib:**
  - `extractMid m` sees `Transcript m.succ`; at a `V_to_P` index that includes **the challenge just drawn**.
  - `extractOut` sees the full transcript and `witOut`.
  - The straightline extractor sees `(stmt, witOut, full transcript, prover log, verifier log)`, may fail
    (`OptionT`), and may query `oSpec`.
- **BT:** no. Concrete cases:
  - Spartan's straightline extractor reads only `tr 0`: it factorizes.
  - ToyProblem/IRS `straightlineExtractor` reads `tr 0 = γ` (a **challenge**) and `tr 1 = g`
    (`transitionExtractor`, IRS.lean:377). It does **not** factorize.
  - ToyProblem's generic `extractMid 0 := chooseRelaxedWitness` is challenge-free but searches the relaxed
    relation.
- **Tasks:** I04 (+ C07).

### X11. Oracle observations
- **Review:** the verifier is a `Query` tree reading one `F`-cell at a time. The view is
  `(x, ρ, answers at read cells)`. The state and `E` see full strings.
- **ArkLib:** `OracleVerifier` queries through `OracleInterface`, with arbitrary query and response types.
  - Spartan's terminal asks for an MLE evaluation of the whole witness table in **one** query.
  - Matrices are *oracle statements*.
  - `kSF` and the extractor see full messages.
- **BT:** for KS *analysis* the power is equal on both sides: both see full strings. The mismatch is in decision
  semantics and query counts. One ArkLib MLE query becomes `n_w` Review cell reads.
- **R1:** an I03 decision bridge per stage.
- **R2:** I03/P01 only for the Review verifier itself.
- **Tasks:** I03, P01, V01.

### X12. Errors
- **Review:** `κ : ℕ → Stmt → ℚ`, indexed by round, may depend on `x`. It must be `≥ 0` (I01), and the round sum
  must be `< 1` (`BoundsValid`).
- **ArkLib:** `pSpec.ChallengeIdx → ℝ≥0`, independent of the statement. Values can be irrational or
  `ENNReal`-derived:
  - `mcaError`;
  - `rs_mcaError_le_in_johnson_range` (real powers `(1/2 : ℝ)`);
  - `(1-δ)^t` with `δ : ℝ≥0`;
  - `certifiedGammaError`, with `Λ(…).toNat`, where `⊤ ↦ 0`.
- **BT:** no. Each term needs an explicit **rational upper bound** and a finiteness proof for `Λ`.
- **Tasks:** I07, V-series.

### X13. Relation
- **Review:** square `Zook.R1CS` over public+private variables (F02/F03).
- **ArkLib:** rectangular `R1CS.relation` with matrices as oracle statements (G01 M3).
- **BT:** no. Bridge with `R1CS.relation_embed_iff` (A1–A3), or with Review-side
  `IOPContract.IOP.KnowledgeSound.pullback` (Upstreaming/Lift.lean; deterministic encodings only).
- **Tasks:** R09, F02.

### X14. Shared oracle
- **Review:** none.
- **ArkLib:** `init`/`impl`, which appear in `toFun_full` and in the games, not in the RBR probability.
- **R1:** instantiate `oSpec := []ₒ`, as ToyProblem does.
- **R2:** not applicable.
- **Tasks:** I02 (R1 only).

### X15. Efficiency and legitimacy of the extractor
- **Review:** none ("Running time is not expressible").
- **ArkLib:** none. Its docstrings say so; `Extractor.RoundByRound.ofRelation` and
  `StateFunction.toKnowledgeStateFunctionOfRel` are witness search.
- **BT:** not a transfer issue but a **policy hole**: by F5, Review `KnowledgeSound` follows from RBR soundness with
  a searching `E`.
- **Fix:** freeze a named `E` (§12).
- **Tasks:** G05/G06, S06.

---

## 4. Lean-checked facts (scratch, `evidence/G04_prep/`, no sorry)

All axioms are within `[propext, Classical.choice, Quot.sound]` (`NativeRoute.out`, `FactorizationTransfer.out`).

**F1 `G04Prep.afterProver_zero_eq_false`**
```lean
∀ (π : IOP Stmt Wit Sym len Rand Coins) (S : π.StateFunction), 0 < π.rounds →
  ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0), S.afterProver x 0 pf ρ = false
```
No contract state can be true before the first challenge.

**F2 `G04Prep.glue_apply_lt`**
```lean
(s : Seq α i) (rest) (j : Fin n) (h : j.val < i) : s.glue rest j = s ⟨j.val, h⟩
```
The strings handed to `E` agree with the malicious prefix below `n+1`. A `Π₁`-reader is prefix-fixed for every
`n ≥ 0`.

**F3 `G04Prep.knowledgeSound_of_firstMessage_badEvents`** (the R2 skeleton; definitions `nativeState`,
`TerminalLaw`, `badBefore`, `firstValid`)
```lean
(π) (R) [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
(bad : (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool)
[∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (hk : 0 < π.rounds),
TerminalLaw π R D bad hk →     -- decision = true → R x (D x (pf 0)) ∨ ∃ j : Fin k, bad j x (pf.take (j+1)) (ρ.take (j+1))
∀ κ, (∀ x, ∀ n < π.rounds, 0 ≤ κ (n + 1) x) →
(∀ x, ∀ n < π.rounds, ∀ (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n),
   ¬R x (D x (pf ⟨0, _⟩)) → (∀ j : Fin n, bad j x (pf.take (j+1) _) (ρ.take (j+1) _) = false) →
   prob (fun r => bad n x pf (ρ.snoc r)) ≤ κ (n + 1) x) →
π.KnowledgeSound R κ
```
The proof uses `E := fun x pfs _ => D x (pfs ⟨0,hk⟩)`, `C := Unit`, and the state
`afterVerifier x i pf ρ := [0 < i] && (decide (R x (D x (pf 0))) || ∃ j < i, bad j …)`.
`afterProver` is analogous on the `i`-prefix. `empty` and `proverMoves` hold for every statement and every
malicious string; `full` comes from `TerminalLaw`. It goes through I01's `knowledgeSound_of_fiber`.

**F4 `G04Prep.Transfer.knowledgeSound_of_witCert`** (the R1 core, without ArkLib's monadic layer). `WitCert` has
these fields:
- `KV i`, `KP i`: witness-indexed states;
- `extP`: extraction across a prover move;
- `extV`: extraction across a challenge; it **sees the challenge**;
- `next` = `toFun_next`;
- `accept` = `toFun_full` plus the guard;
- `bound` = `rbrKnowledgeSoundnessWith` already in `prob`.
```lean
(K : WitCert π ε) (hk : 0 < π.rounds) (D : Stmt → ProofString Sym len 1 → Wit)
(hfact : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) w, K.KP 0 x pf ρ w → R x (D x (pf ⟨0, _⟩)))
→ (∀ x, ∀ n < k, 0 ≤ ε (n+1) x) → π.KnowledgeSound R ε
```
The factorization is needed **only at round 1**. Rounds `n ≥ 1` follow from the conditioning event alone. The
challenge-dependent `extV` is never needed by `E`.

**F5 `G04Prep.knowledgeSound_of_soundness_searchExtractor`** (the search loophole)
```lean
[Inhabited Wit] … (S : π.StateFunction) (κ) (hκ : 0 ≤ κ) →
(∀ x, (¬∃ w, R x w) → ∀ n < k, ∀ pf ρ, S.afterProver x n pf ρ = false →
   prob (fun r => S.afterVerifier x (n + 1) pf (ρ.snoc r)) ≤ κ (n + 1) x) →
π.KnowledgeSound R κ
```
It uses `searchExtractor x _ _ := if h : ∃ w, R x w then h.choose else default`, and
`searchExtractor_fail_iff : ¬R x (searchExtractor …) ↔ ¬∃ w, R x w`. The existential capstone
`Targets.knowledgeFor` can therefore be met without extracting anything from proof strings.

Also checked (`JohnsonExponentCheck.out`): ArkLib's `rs_mcaError_le_in_johnson_range` has a **real** exponent
`(1 / 2 : ℝ)`, so its radius hypothesis is not vacuous. Its hypotheses are named `_hk`/`_hδ`; whether the proof
actually uses them was not investigated.

---

## 5. What the Review extractor may use (precise)

**Available by type:**
- the full statement `x`, public input included;
- **all `k` proof strings, every cell**. That includes cells the verifier never reads, and the strings
  `Π_{n+2..k}` that `P₂` writes from `(aux, ρₙ₊₁)`;
- coins `c ∈ C`. `C` is a single finite nonempty type, fixed before `x` (`∃ C` is outermost) and shared by all
  statements and rounds. `c` is sampled uniformly and independently of `T` and `ρₙ₊₁` (product law).

**Not available:**
- every challenge: the earlier ones `P₁` chose, the fresh `ρₙ₊₁`, and later ones, which are not even sampled;
- the round index `n`, `aux`, and the malicious coins `T`;
- query positions and answers as such;
- an output witness, query logs, failure (`E` is total), and rewinding or oracle access to the prover.

**Forced by the contract** (F1 + X9): if the honest-like state first becomes true at round `i*`, then `E` must
succeed from `Π₁..Π_{i*}` against **every** continuation, up to `κ_{i*}`. In B0 the witness lives in `W1 = Π₁`.
The natural `i* = 1` therefore forces `E` to extract from `Π₁` alone.

**Policy, not contract** (I04 hints; F5 shows why it must be frozen): no search over `R`; no smuggling of verifier
randomness into `C`; no rewinding. Product independence already means `C` can only *guess* challenges, with
success `1/|Rand|`.

**Recommended frozen extractor** (B0, unique decoding):
- `E_B x pfs _ := projW (decL1 (pfs ⟨0,_⟩))`, with `C := Unit`.
- `decL1 : (Fin |L1| → F) → message` is total: it returns the unique codeword message within the frozen radius
  δ, or a default.
- `E_B` must not mention `R`, and must depend only on `pfs 0`. Both are checkable by `rfl`-lemmas.

---

## 6. Spartan's first-message factorization: what it is, and what applies to B0

**What ArkLib proves (51a35e41):**
- `Spartan.straightlineExtractor` reads only `tr ⟨0,_⟩` (the attached padded witness table) and applies
  `pullbackWitness`.
- `Spartan.foldExtractor_eq_straightlineExtractor` (public): `(rbrExtractor …).foldExtractor = straightlineExtractor`.
  This is equality at the **last** position only.
- `foldPrefix_eq_pullbackWitness` (Security.lean:131) is **`private`**, so it is unusable outside the module. For
  every `k > 0`, every transcript and every intermediate witness, the fold equals `pullbackWitness (tr 0)`.
- Stage 0 is `SendSingleWitness.Adapter`, whose `knowledgeStateFunction` has
  `toFun ⟨1,_⟩ s tr _ := (s, decode (tr 0)) ∈ relIn`. This is exactly F4's `hfact` shape:
  `KP 0 x Π₁ w → R x (D x Π₁)` with `D = pullbackWitness`.

**Why it works:** the table is a prover message sent **before any challenge**, and stage 0's `extractMid` ignores
its intermediate witness. Every later stage's backward extraction (which does see challenges and `G.out`, for
example `append_extractMid_seam`) is discarded once the fold reaches index 1.

**For unmodified Spartan:** R1 would give Review `KnowledgeSound` with `E = pullback ∘ (·0)` and errors
`challengeError`. This needs the I02/I03/I00 bridges: the MLE terminal query becomes a full read of `Π₁`, and it is
non-ZK. Not verified. It would be an optional pilot (§14 Q5).

**For B0 the lead applies as a pattern only:**
1. `W1 = Enc_{L1}(w ‖ masks ‖ tail ‖ p1)` is `Π₁`, before τ. ✓
2. `D = projW ∘ decL1` replaces `pullbackWitness`. Unlike `pullbackWitness`, decoding is **not** total-and-correct
   on arbitrary words. It needs a frozen radius, a total default, and a uniqueness lemma (C07).
3. Spartan's stage 1–6 certificates **do not apply**. B0 changes the messages: masked sumcheck, hidden claims,
   product gadget, codeword terminal; and there is no ideal witness oracle (SOURCES: "Do not transfer its
   security unchanged").
4. The private lemma is not reusable. In R2 the factorization holds **by definition** of `E_B` (F2). In R1 it would
   be re-proved from a B0 commit-stage adapter (`hdecode` holds if `relOut` is defined through `decL1`).

---

## 7. List decoding and extraction (G02 U6): exact conditions

Setting. B0 tests proximity **last**: γ at round k+5, then queries at round k+6. Every algebraic round
(τ, ε, α, λ, η) comes before. The state at round 1 is a function of `(x, Π₁, ρ₁)` (F1), and `E` sees no
challenges.

**Unique decoding** (`δ < δ_min(C_{L1})/2`, and likewise for `C_{L2}` wherever the state decodes `W2`). At most
one codeword is δ-close, so `decL1` is well defined and challenge-free. Extraction never fails for list reasons,
and errors are not multiplied. **No break.**

**Radius `δ ∈ [δ_min/2, δ_min)` or the Johnson range.** `W1` may have several δ-close codewords. Extraction
**breaks** in each of these cases:
1. **The selection needs challenges.** Examples: OOD or zero-evader pinning, or the agreement set of
   `G + γW` (ArkLib `IRS.transitionExtractor` uses `γ = tr 0` and `g = tr 1`). Inadmissible: `E` has no
   challenges (X10).
2. **The selection is independent of `R`** (a fixed rule such as "nearest" or "first", or uniform via `C`).
   Attack: a word δ-close to an invalid `c_a`, which is the rule's choice, and to a valid `c_b`; the prover follows
   `c_b`.
   - Acceptance probability is about `(1-δ_b)^t ≥ (1-δ)^t`, and `full` forces the state true at the end.
   - Since `¬R(E)` throughout, `Σκ` must exceed that probability (times `1-1/|Λ|` for uniform choice). That
     contradicts an analysis charging `(1-δ)^t`.
   - The rule works only if its errors are those of the unique-decoding analysis. Not verified quantitatively;
     paper argument.
3. **The relation-checking, ball-restricted selection is not approved.** The rule is: `E` outputs some
   `c ∈ Λ(W1,δ)` with `R x (w(c))` if one exists. It is challenge-free and well typed. It mirrors ArkLib's
   `chooseRelaxedWitness`, which searches the δ-relaxed relation of the input oracles. But it **consults `R`**, so
   whether it counts as the forbidden "satisfiability search" is a **coordinator policy decision** (§14 Q1).
4. **The list size is not proved bounded.** With rule 3, `Valid := ∃ c ∈ Λ(W1,δ), R x (w c)`, and every pre-γ
   bad event must quantify over the whole list. So `κ_τ, κ_ε, κ_α` are multiplied by `|Λ(W1,δ)|`, and `κ_λ, κ_η`
   by `|Λ(W1,δ)|·|Λ(W2,δ)|`.
   - That needs a **proved** list-size theorem at the chosen radius. None was located for these parameters
     (§13 V6).
   - ArkLib `certifiedGammaError` uses `Λ(C^⋈2,δ).toNat`, with `⊤ ↦ 0`, so finiteness must be proved
     separately.
   - Unbounded lists make the budget vacuous, which violates `BoundsValid`'s nonvacuity intent.
5. **`δ ≥ δ_min`.** There is no small-list guarantee at all.

**Recommendation:** G03 freezes **unique decoding** for `W1` and `W2`. Illustrative cost from G02 (rate 1/2,
δ=0.24): `t = 324` for `(1-δ)^t ≤ 2^-128`, against about 260 near the Johnson radius. If G03 nevertheless picks a
list regime, G04 must be reopened for decisions 3 and 4.

---

## 8. Route R1: explicit ArkLib-to-Review transfer by factorization

**Theorem shape.** F4 is checked abstractly; the ArkLib-to-`WitCert` conversion is not (§13 V1). Hypotheses:
- **H1 (shape).** ArkLib `pSpec` strictly alternates `P_to_V, V_to_P` from position 0. Review
  `rounds = #ChallengeIdx`. Proof string `i` is message `2i`, and `Rand i` is `pSpec.Challenge (2i+1)`, with
  `Fintype`, `Nonempty` and `SampleableType` instances whose `$ᵗ` is uniform (I00).
- **H2 (certificate).** `rbrKnowledgeSoundnessWith init impl relIn relOut V WitMid E_A K ε` with `oSpec = []ₒ`.
- **H3 (factorization at round 1).** `∀ x Π₁ w, K 1 x Π₁ w → R x (D x Π₁)`. For a `SendSingleWitness`-style commit
  stage this holds with `D = decode`.
- **H4 (terminal).** A `GuardedForm` `G`, and `relOut` the accept relation or `univ`, with `witOut : Unit`.
- **H5 (decision bridge).** For every `x`, `pf`, `ρ`: Review `decision x pf ρ = G.check x (toTranscript pf ρ)`.
- **H6 (errors).** `κ (n+1) x := q_n` with `(ε (2n+1) : ℝ) ≤ q_n ∈ ℚ`, `q_n ≥ 0`.
- **H7 (relation).** `relIn` corresponds to Review `R` (A1–A3 or `KnowledgeSound.pullback`).

**Conclusion:** `π.KnowledgeSound R κ`, with `E := fun x pfs _ => D x (pfs 0)`, `C := Unit`, and
`state := [0<i] ∧ ∃ w, K …`.

**What R1 would require for B0** (no part of this exists today):
- B0 as ArkLib `OracleReduction` stages: a commit stage for `W1`, a masked zero-check and sumcheck, a `W2` commit,
  the gadget, batching, and a two-code terminal;
- `OracleInterface`s for codewords with cell queries;
- a guarded form per stage, plus `rbrKnowledgeSoundnessWith` and perfect completeness per stage;
- composition by `Verifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded` (and its oracle wrapper);
- H1/H5 bridges across `seqCompose`'s dependent transcript types;
- a Review-side completeness bridge, since completeness would be proved for the ArkLib object;
- native Review ZK anyway (ArkLib has no HVZK).

**Risks:**
- Expressing the virtual masked polynomial `Q` as a stage oracle statement probably needs a noncomputable
  `materializeOutput`, against ArkLib's computability policy. Unverified, §13 V7.
- Every ArkLib-side module imports `OracleReduction`, so z-lean `SumcheckProtocol` cannot appear anywhere
  downstream (G01 §4 `Prover` clash).

**Reusable as is in R1 (beyond R2's list):**
- composition: A17/A19 `seqCompose_rbrKnowledgeSoundnessWith_of_guarded`, A21 `append_…_of_guarded_first`;
- verifier tools: `GuardedForm.check_and_of_prEvent_pos`, `rbrKnowledgeSoundnessWith_of_two_message`,
  `rbrKnowledgeSoundnessWith_of_isEmpty_challengeIdx`;
- commit stage: `SendSingleWitness.Adapter` (`rbrKnowledgeSoundnessWith`, `knowledgeStateFunction`);
- Spartan stage certificates, for **unmodified** Spartan only.

---

## 9. Route R2: native Review state and extraction, reusing component mathematics

**Construction** (F3, checked generically):
- `D := projW ∘ decL1`.
- `Valid x Π₁ := R x (D x Π₁)`.
- `bad j` is a prefix-fixed event at round `j+1`: its coefficients are functions of `Π₁..Π_{j+1}, ρ₁..ρ_j`, and it
  may then mention `ρ_{j+1}`.
- `nativeState` as in F3.
- `TerminalLaw` from S05.
- per-round `prob` bounds through I01 adapters.

The state may decode **any** prefix string: `W2`, `G1`, `G2`. It is an analysis object. Only `E` is restricted.
This is I06's "use continuation-derived intermediate witnesses only in the analysis".

**Provisional B0 bad-event ledger.** This depends on G03 and on B0 surviving review. It is a paper sketch,
**not verified**, and producers are named. Rounds follow PLAN §5.2 with `rounds = k+6`. Throughout, "close" means
δ-close under unique decoding, and decoded objects carry a tilde.

| Review round (challenge) | `bad` (prefix-fixed coefficients ⇒ fresh challenge) | κ (rational) | component lemma (reuse) | producer |
|---|---|---|---|---|
| 1 (τ ∈ F^k) | W1 close, residual `r̃ = Az̃∘Bz̃ + Cz̃ ≠ 0` (z̃ = (x, w̃)), `Σ_b eq(τ,b) r̃_b = 0` | k/\|F\| | Mathlib `MvPolynomial.schwartz_zippel_totalDegree`; ArkLib `RandomEvaluation.prob_answer_eq_zero_le` (via I00) | R01/R02, I06 |
| 2 (ε ∈ F^×) | `S_P := Σ_b P̃_τ(b) ≠ 0` and `ε·S_P + Σ M̃ = µ̃` | 1/(\|F\|−1) | I01 `condProb_triple_fresh_nonzero_polynomial_le` | R06, I06 |
| 2+j (α_j ∈ F), j=1..k | reconstructed `ĥ_j ≠ h̃_j` (true round poly of `Q̃ = εP̃+M̃`), `ĥ_j(α_j) = h̃_j(α_j)` | 3/\|F\| | I01 `rbr_round_condProb_le_of_fresh_polynomial` (+ R05 compression) | R03–R06, I06 |
| k+3 (λ ∈ F^×) | W2 close, `Q̃(α) ≠ run_k`, `Φ(λ)=0`; `Φ` has λ²-coeff `Q̃(α)+run_k` (char 2) and lower coeffs from decoded aux | 2/(\|F\|−1) | I01 nonzero-polynomial | R07, I06 |
| k+4 (η ∈ F^×) | residual `(e₁,e₂,e₃) ≠ 0` of L1–L3 on decoded messages and `(T,U)`, `e₁+ηe₂+η²e₃ = 0` | 2/(\|F\|−1) | I01 nonzero-polynomial | R08, I06 |
| k+5 (γ ∈ F) | some `(G_i,W_i)` not jointly close but `G_i+γW_i` close; or both jointly close and the decoded aggregate holds at γ although `⟨m̂,σ⟩ ≠ µ` | ≥ ε_mca(C1,δ)+ε_mca(C2,δ)+1/\|F\| (rational upper bound needed) | ArkLib `ToyProblem.gamma_transition_prob_le` / `_constrained`; `mcaError_interleaved_eq`; z-lean `MCA_unique_decoding_bound` | C05/C06 |
| k+6 (S ∈ L1^t × L2^t) | all 2t checks pass, but some `Enc(u_i)` agrees with `G_i+γW_i` on < (1−δ)\|L_i\| | (1−δ)^t (δ rational) | ArkLib `spotcheck_round_game_bound` pattern; I01 `condProb_triple_queries_le` | C05/C06 |

**Terminal law (S05), paper sketch.** Accept ∧ ¬Valid ⇒ ∃ bad:
- (a) `W1` far ⇒ `(G1,W1)` not jointly close.
  - Without `bad_{k+5}`, `G1+γW1` is far from every codeword, `Enc(u1)` included.
  - Passing all checks is then `bad_{k+6}`.
- (b) `W1` close and `¬R(x,w̃)`. With no bad events in rounds 1..k+2, `Q̃(α) ≠ run_k`.
  - (b1) `W2` far ⇒ as (a).
  - (b2) Otherwise, no `bad_{k+3}` ⇒ some L_i fails; no `bad_{k+4}` ⇒ the batched claim is false.
  - (b2-i) Some pair not jointly close ⇒ as (a).
  - (b2-ii) Otherwise, no `bad_{k+5}` ⇒ some `u_i ≠ ĝ_i + γm̂_i` ⇒ `Enc(u_i)` and `G_i+γW_i` agree on fewer than
    `(1−δ)|L_i|` cells when `δ < δ_min/2` ⇒ passing is `bad_{k+6}`.

The sketch uses unique decoding at three points:
- `m̂₁` (from the joint decoding) equals `decL1(W1)`;
- the `W2` decoding at λ and η equals `m̂₂`;
- the δ-margin in (b2-ii).

**Reusable lemmas, directly** (exact types checked in `ExactTypes.out`, or in I00/I01 audits):

| Source | Lemmas |
|---|---|
| I01 (integrated) | `knowledgeSound_of_fiber`, `rbr_round_condProb_le_of_fiber`, `rbr_round_condProb_le_of_fresh_polynomial`, `condProb_triple_fresh_nonzero_polynomial_le`, `condProb_triple_fresh_field_polynomial_le`, `condProb_triple_queries_le` |
| I00 (integrated) | `prEvent_le_coe_iff_prob_le`, `prEvent_uniformSample_eq_ofReal_prob` (only where an ArkLib `Pr{$ᵗ}` lemma is consumed) |
| Mathlib | `MvPolynomial.schwartz_zippel_totalDegree`, `MvPolynomial.schwartz_zippel_sum_degreeOf`, `Polynomial.card_roots'` |
| ArkLib (fixed-prefix, extractor-free) | `ToyProblem.gamma_transition_prob_le`, `ToyProblem.gamma_transition_prob_le_constrained`, `ProximityGap.mcaError_interleaved_eq`, `CodingTheory.rs_mcaError_le_in_johnson_range`, `RandomEvaluation.prob_answer_eq_zero_le`, `R1CS.relation_embed_iff` / `embed_preserves_relation` |
| ArkLib (extractor inside the event) | `ToyProblem.Spec.gamma_round_game_bound` contains `chooseRelaxedWitness`, so use the transition lemma instead; `spotcheck_round_game_bound` has a usable shape but covers one code |
| z-lean d6202f1f | `LinearCodes.MCA_unique_decoding_bound`; `rs_MCA_list_decoding_bound` (radius restrictions) |
| Local | `IOPContract.IOP.KnowledgeSound.pullback` (Upstreaming/Lift.lean; padded relation → original) |

**Templates** (mirror the pattern; the types are ArkLib transcripts, so not directly reusable):
`Verifier.badEventState` / `stateFunctionOfBadEvents` / `rbrSoundness_of_badEvents`,
`KnowledgeStateFunction.foldPrefix_mem_of_no_badEvent`, and the RbrGame master bound with a worst-case tail.

**Co-import.** R2 needs no sumcheck library: rounds 2..k+4 are univariate root counts through I01 and Mathlib. So
ArkLib ToyProblem/CodingTheory and z-lean LinearCodes can be imported together (G01 Clash_A). z-lean
`SumcheckProtocol` is not needed, which sidesteps the `Prover` clash.

---

## 10. Task map (I02–I07, S04–S06)

| Task | R1 needs | R2 needs |
|---|---|---|
| **I02** | ArkLib `pSpec`/`Transcript`/`seqCompose` positions ↔ Review `Seq` rounds (H1). Includes empty strings, challenge-type equality and `SampleableType`. Heavy. | Review-only B0 schedule (`len`, `Rand`: `F^k`, `F^×`, `F`, `L1^t×L2^t`), and `Seq` take/snoc/glue lemmas (partly done in scratch). Light. |
| **I03** | Decision bridge H5 for every stage, including oracle queries flattened to cells. Heavy. | Review `Query` verifier flattening (P01), and the decision predicate used by S05. Medium. |
| **I04** | `D` and `hfact` from a B0 commit-stage adapter (C07 decoder). | `E_B := projW ∘ decL1 ∘ (·0)`, `C := Unit`, and `rfl`-lemmas for "reads only `Π₁`" and "does not mention `R`". Factorization is definitional (F2). Light given C07. |
| **I05** | `WitCert.toState` from ArkLib's composed `kSF`. The generic part is checked (F4); the conversion is not. | `nativeState` (checked generically, F3) instantiated with B0's `Valid` and `bad`. Light. |
| **I06** | Generic (inside F4). | B0 bad-event family (§9 table). Each event is prefix-fixed, with the invariant "¬Valid ∧ no earlier bad ⇒ current claim false". Medium-heavy. |
| **I07** | I00 per ArkLib bound, rational κ, I01 lift. | Per-round fixed-prefix bounds (I01 adapters + component lemmas) feeding F3's `hbound`. Medium. |
| **S04** | New ArkLib stage certificates for B0 plus A17/A19 composition. Heavy. | "Concrete component-event family" = the §9 ledger plus bounds; no composition library. Medium. |
| **S05** | `toFun_full` + `check_and_of_prEvent_pos` + H5. | `TerminalLaw` for B0 (§9 sketch); with R09 for public-input relation recovery. Medium. |
| **S06** | F4 instantiated. | F3 instantiated with the named `E_B`. Light. |

Both routes also need I00 and I01 (integrated) and C07 (decoder recovery).

---

## 11. Where the Review state function (empty = false) must be built

- **R2:** in **I05**, as an instance of the generic constructor `nativeState π R D bad hk hterm`.
  - Inputs: `D` from I04/C07, `bad` from I06 (types frozen in G06), `hterm` from S05.
  - `empty` holds because `afterVerifier x 0 = false` by the `0 < i` guard, for **every** statement.
  - `afterProver x 0 = false` for every `Π₁` (consistent with F1).
  - From round 1 the state is `Valid(Π₁) ∨ ∃ earlier bad`.
  - The generic constructor and F3 mention `IOPContract`, so they belong in Bizook (contract adapters), not in
    z-lean. Their Mathlib-only probability core already sits in I01's staged z-lean file.
- **R1:** in **I05**, as `WitCert.toState` (`[0<i] ∧ ∃ w, K …`), after an I02 conversion of ArkLib's
  `seqComposeKnowledgeStateFunction` into `WitCert`.

---

## 12. Recommendation and proposed G04 freeze text (for the coordinator, after G03)

**Recommend R2.** Reasons:
- No ArkLib certificate exists for B0's modified stages.
- R1's only extra reuse is the composition theorem. Its price is an ArkLib re-encoding of B0, two heavy bridges
  (H1, H5) and the `Prover` co-import constraint.
- R2's generic part is already checked (F3), and its per-round work is the same mathematics R1 would need.
- R2 still follows the reuse order: Mathlib, then z-lean MCA, then ArkLib component bounds.
- Keep F4 as an optional adapter if a later sub-protocol is certified in ArkLib (for example the S1 succinct
  variant), or for a Spartan pilot.

Proposed text, to be frozen only after G03 (no contract or target change):

- **G04-D1 (route):** native Review state and extraction (R2), with ArkLib, z-lean and Mathlib reused at the level
  of fixed-prefix probability lemmas only.
- **G04-D2 (extractor access):** `E_B x pfs c := projW (decL1 (pfs ⟨0,_⟩))`, with `C := Unit`.
  - `decL1` is total and unique-decoding.
  - `E_B` reads only `Π₁`, sees no challenges, does not mention `R`, and uses no coins.
  - Checked by definitional lemmas.
- **G04-D3 (named target):** G06 publishes a Bizook-side `KnowledgeSoundWith π R κ C E state`, definitionally the
  body of `IOP.KnowledgeSound` for given witnesses.
  - S06 proves it for `E_B` and `nativeState`, then derives `Targets.knowledgeFor`.
  - The coordinator audits `E_B`.
  - Reason: F5. The existential target alone is met by RBR soundness with witness search.
- **G04-D4 (decoding regime):** unique decoding for `W1` and `W2` (`δ < δ_min/2`). A list regime reopens G04
  (U6, §7).
- **G04-D5 (state):** `nativeState` with `Valid := R x (E_B …)` and B0's prefix-fixed `bad` family, indexed by
  Review round `j+1`.
- **G04-D6 (terminal discharge):** `TerminalLaw`: accept ∧ ¬Valid ⇒ ∃ bad. It covers every verifier check and
  arbitrary malformed strings. Public input is fixed (R09).
- **G04-D7 (errors):** `κ (j+1) x ∈ ℚ`, `≥ 0`, each an explicit rational upper bound of the component error.
  ArkLib `ℝ≥0`/`ENNReal` errors need V-task rational bounds and `Λ` finiteness where used.

---

## 13. Claims I could not verify

- **V1** The conversion from ArkLib's composed `seqComposeKnowledgeStateFunction`/`pSpec` to F4's `WitCert`
  (positions 2i/2i+1, `concat` ↔ `snoc`, `$ᵗ` ↔ `prob`). Not formalized. F4 is checked only abstractly.
- **V2** That Spartan's `pSpec` strictly alternates P,V from position 0. This is read from the stage specs, not
  checked in Lean.
- **V3** That a consumer can derive `hfact` for Spartan from the **public** API, given that
  `foldPrefix_eq_pullbackWitness` is private. Not attempted.
- **V4** The B0 bad-event ledger and terminal law (§9). Paper sketch only; it depends on G03, on B0 surviving
  G02 review, and on R05 compression soundness.
- **V5** Rational upper bounds for `mcaError` (unique and Johnson range) and for `certifiedGammaError` at B0
  parameters. Not derived.
- **V6** A proved list-size bound for RS at any radius in `[δ_min/2, Johnson)` in z-lean or ArkLib at 51a35e41.
  Not located; `ListDecodability` was not searched exhaustively.
- **V7** Whether B0's virtual polynomial can be an ArkLib stage oracle statement without a noncomputable
  `materializeOutput` (R1 only).
- **V8** `SampleableType` instances for `F^×` and for `GaloisField 2 128` (R1 only; R2 needs only `Fintype` and
  `Nonempty`).
- **V9** Whether the underscore-named hypotheses of `rs_mcaError_le_in_johnson_range` are used. Irrelevant to its
  truth; G01 audited its axioms.
- **V10** The fit of ToyProblem's single-code `gamma_transition_prob_le` to B0's two-code, single-aggregate γ round.
  The options are a product code on `L1 ⊔ L2` (but the spot checks are per code) or two per-code events plus the
  aggregate. This is a C05 design question.
- **V11** Chiesa–Yogev Def. 31.1.6 text, which the contract's docstring cites. Not consulted; the Lean contract is
  normative.

---

## 14. Open questions for the coordinator

- **Q1 (policy, U6).** If G03 chooses a list regime, is the ball-restricted, relation-checking selection
  (`some c ∈ Λ(W1,δ)` with `R x (w c)`) an admissible extractor, or is it "satisfiability search"? Is challenge-space
  enumeration admissible? Recommendation: neither is needed if unique decoding is frozen.
- **Q2 (named target).** Will G06 add a `KnowledgeSoundWith` (named-`E`) target? Without it, F5 lets the existential
  `Targets.knowledgeFor` be met with no extraction from proof strings. The contract itself stays unchanged either
  way.
- **Q3.** May `decL1` be noncomputable (`Classical.choose` of the unique close codeword), or must it be an explicit
  decoder? The contract does not model runtime; the README says efficient extraction is out of scope.
- **Q4.** The B0 ledger is provisional pending G02 review. A0 or S1 variants change rounds 2..k+5. The first-message
  extractor still applies whenever the witness is committed in `Π₁`.
- **Q5 (optional pilot).** Should R1 be piloted on unmodified ArkLib Spartan (non-ZK) to validate the I02/I03/I00
  bridge? It is not needed for the capstone.
- **Q6.** The two-code terminal design (product code versus per-code events) decides which ToyProblem lemma shape C05
  reuses.
- **Q7.** Where should the generic R2 adapters (`nativeState`, F3, F1, F2, the `Seq` lemmas) live? Proposal: an
  I05 module in Bizook, promoted into the G06 frozen-interface layer. They depend on `IOPContract`, so not z-lean.

---

## 15. Completion template (research dossier)

**Task ID and status:** G04 pre-research. **research-complete / needs-resolution.** The gate is not closed; it is
blocked on G03 and needs coordinator decisions Q1–Q3. The recommended route is R2 (§12).

**Files changed and intended eventual repository.** Evidence only, in this repo, under `evidence/G04_prep/`:
- `DOSSIER.md` (this file);
- `ExactTypes.lean/.out`;
- `NativeRoute.lean/.out`;
- `FactorizationTransfer.lean/.out`;
- `JohnsonExponentCheck.lean/.out`;
- `COMMANDS.txt`;
- `SOURCES_SHA256.txt`;
- `SHA256SUMS`.

No repo `.lean`, `tasks.json`, lakefile, manifest or `.lake/packages` file was edited. The scratch definitions are
candidates for I05/I07/S06 modules after G06; they are not modules now.

**Exact theorem names and complete types.** §4, F1–F5 (scratch, namespaces `G04Prep` and `G04Prep.Transfer`):
- `afterProver_zero_eq_false`;
- `glue_apply_lt`;
- `knowledgeSound_of_firstMessage_badEvents`, with defs `nativeState`, `TerminalLaw`, `badBefore`, `firstValid`;
- `Transfer.knowledgeSound_of_witCert`, with `WitCert` and `WitCert.toState`;
- `searchExtractor_fail_iff`;
- `knowledgeSound_of_soundness_searchExtractor`.

**Existing theorems reused, source commit, license.**
- I01 `knowledgeSound_of_fiber` (integrated; Bizook).
- Mathlib v4.35.0 lemmas: `Finset.card_equiv`, `Equiv.prodPUnit`, `Fintype.card_prod`, `div_le_div_of_nonneg_right`.
- ArkLib 51a35e41 (Apache-2.0): read and `#check`ed only. Nothing ported.

**Proof outline.**
- F1: `proverMoves` applied to `empty`.
- F3: build the guarded `Valid ∨ earlier-bad` state. The prefix condition excludes earlier bad events, the glued
  strings agree with `Π₁` (F2), and the event reduces to the fresh `bad n`. Then lift with I01.
- F4: the same, with an ∃-closed witness state. Round 1 uses `hfact`; rounds `n ≥ 1` use the conditioning event.
- F5: a searching `E` fails only outside the language, so the event reduces to the soundness transition.

**Validation commands and results.** `COMMANDS.txt`: all four files `lake env lean …` exit 0, and
`grep -c sorryAx *.out` = 0.

**Transitive `#print axioms`.** F1, F3, F4, F5 and `nativeState`/`WitCert.toState` ⊆ {propext, Classical.choice,
Quot.sound}; `glue_apply_lt` uses {propext}.

**Remaining assumptions, with producer task IDs.**

| Assumption | Producer |
|---|---|
| Decision on the decoding regime | G03 |
| Named-`E` target (Q2) | G05/G06 |
| `decL1` total + unique-decoding lemma | C07, C00, F04 |
| B0 bad-event family and inclusions (V4) | I06, R01–R08, C05 |
| Per-round bounds | I07, C06 |
| Terminal law | S05, R09 |
| Rational error bounds (V5) | V-series |
| Review `Query` verifier and decision correspondence | P01, I03 |
| R1 only: V1, V2, V3, V7, V8 | I02, I03 |

**Source/model discrepancy or counterexample.**
- (i) **Policy hole** (F5): the contract's existential `KnowledgeSound` is implied by RBR soundness with a
  witness-searching `E`. Knowledge content needs a named `E` (G04-D3).
- (ii) ArkLib's concrete IRS extractor reads the challenge γ (`IRS.straightlineExtractor`, `tr 0`), so it is not
  Review-admissible.
- (iii) Spartan's factorization lemma `foldPrefix_eq_pullbackWitness` is `private`.
- No contract or target was changed, and none is proposed.

**Suggested imports for coordinator and newly enabled cards.**
- After G03 freezes B0 with unique decoding, G04 can be closed with §12's text.
- I04 and I05 then reduce to instantiating F2/F3 with `E_B`. Import `Review.IOPContract` and
  `Bizook.Capstone.Work.I01`.
- I06/I07/S05 follow §9's ledger.
- Nothing is released by this dossier.

### Source hashes
Full sha256 of every source read (contract, targets, I00/I01, scaffold files, G01/G02 evidence and all 19 ArkLib
51a35e41 files): `evidence/G04_prep/SOURCES_SHA256.txt`. Evidence-file hashes: `evidence/G04_prep/SHA256SUMS`.
