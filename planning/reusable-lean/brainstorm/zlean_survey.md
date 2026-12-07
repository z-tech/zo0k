# z-lean survey: branches, modules, Zook consumption, gaps, sibling repos

Survey date 2026-12-04. Everything here was read without changing anything: `git log/show/diff/ls-tree/cherry/merge-base`
on `/Users/zitek/Documents/GitHub/z-lean`, plus plain reads of the pinned checkout
`bizook/.lake/packages/sumcheck` (detached at `160549ab`, clean tree). No worktrees were created,
and no lake builds were run. Line counts come from `wc -l` and include comments and blank lines.
"Zook" means the Lean development in `bizook/Zook`, `bizook/Review` and `bizook/Upstreaming`.

---

## 1. Branches

The local `z-lean` checkout is on `z-tech/iop-knowledge` (7e64c7d). Some worktrees already exist,
and this survey left them alone: `/private/tmp/zlean-merkle-forest-vc` (z-tech/merkle-forest-vc) and
`/Users/zitek/Documents/GitHub/wt/slot{1,2,3}/z-lean` (rl/O04, rl/T01, rl/S06).

**Local `main` is stale.** It points at 818c662 (2026-06-30, #32). `origin/main` is 7238c11
(2026-12-04, #35) and is 2 commits ahead of it (#33 bump, #35 IOP library). In the table, "ahead"
means ahead of local `main`.

| Branch | Last commit | Ahead / behind main | Status | What it adds |
|---|---|---|---|---|
| **origin/main** | 2026-12-04 7238c11 "Add reusable Lean components for ideal IOP security and partial sumcheck (#35)" | +2/0 | published | #33 (Lean/Mathlib v4.35.0, CompPoly upstream tag) and #35 (squash of the whole `iop-knowledge` line). 66 files, +4466/−153 versus main |
| **z-tech/iop-knowledge** (= origin) | 2026-12-04 7e64c7d "Guide proof authors to vector commitments and Merkle opening theorems" | +26/0 | **same tree as origin/main** (`git diff 7238c11 7e64c7d` is empty). The history differs only because #35 was a squash | `IOPKnowledge/*` (cdd6a0a…5ff7618), `SumcheckProtocol/IP/InnerProductReduction.lean` (3ab305c), `LinearCodes/NovelBasis*.lean` (3a0a712, cc110a2), `LinearCodes/{Uniform,SuffixMask}.lean`, docs (56dfc9e) |
| **z-tech/merkle-forest-vc** (= origin) | 2026-12-04 a6c964e "Define vector commitment contracts and map the draft Merkle schemes to them" | +23/0; +4 over origin/main | built on origin/main and contains all of PR #31 (2d7109c is an ancestor) | `VectorCommitment/Src/Merkle/{SeparatedForest,Separator}.lean` (4b66268), typed commitment randomness plus `Properties/Probability/AdaptiveCollision.lean` (5dfa018), `VectorCommitment/Contract.lean`, `Instances/*Contract.lean`, `Profiles/*`, `Examples/DraftDirect*.lean` (a6c964e). 28 files, +2016 versus iop-knowledge |
| **160549ab** (no local ref) | 2026-12-04 "Separate VC batch and completeness contracts from random-oracle games" | merkle-forest-vc + 1 | **the commit Zook pins** (see §2) | splits `VectorCommitment/Contract.lean` into `Contract/Basic.lean` (Instance, Batch, Complete, HidingComplete, Claim, Break). 3 files, +71/−61 |
| origin/review-pr-31 | 2026-06-08 2d7109c "VectorCommitment: HasROMHiding obligation and honest floor" | +17/−2 | absorbed into merkle-forest-vc | ROM Merkle work (47de1cd…2d7109c): birthday bound, free-monad RO, lazy-oracle trace collision, ROM position binding (1efce22), ROM extractability (319aa2a), hiding capstones (8d1064e), `HasROMHiding` |
| bump/lean-v4.35.0 (= origin) | 2026-11-18 3920a94 | +1/0 | tree identical to d6202f1 (#33). Merged | toolchain bump only (40 files ±131) |
| origin/z-tech/kilian | 2026-06-02 d138b86 | +64/−2 | tree identical to 2ae8dd8 (#29, in main). Merged | Kilian + VC + partial-run sumcheck history |
| origin/z-tech/vc-and-sumcheck-refactor | 2026-05-31 f58699c | +62/−3 | merged through #28/#29. Main has more content (diff versus main is −2293) | k-parameterized sumcheck soundness (`soundness_k`, `perfect_completeness_k`) |
| origin/ai-prover-20260504_* … 20260505_* (14 branches) | 2026-05-04/05 | +4…+33 | stale; their target files have changed since in main | single proof attempts in `LinearCodes/ReedSolomonProperties.lean` (`encode_min_distance`, `johnson_list_decoding_radius`, `mca_correlated_agreement`) and `LinearCodes/MCA/{Properties,CAImplications,InducedCode,UniqueDecoding,MaximalDomain}.lean`. Main already has all those MCA files |
| origin/ai-prover-20260531_* (4 branches) | 2026-05-31 | +54…+59 | merged as PRs #24–#27 | `soundness`, `soundness_k`, `soundness_dishonest_k`, `perfect_completeness_k` in `SumcheckProtocol/Properties/Theorems/{Soundness,Completeness}.lean` |
| origin/z-tech/linear-codes | 2026-05-17 1daaa7e "rename repo" | +56 (44 unmerged patches) | stale. It predates the `Sumcheck/`→`SumcheckProtocol/` rename | **only place with Fiat–Shamir code**: `InteractiveProtocol/Src/FiatShamir.lean` (`RandomOracle`, `FiatShamirProof`, `Encoding`, `fiatShamirChallenges`, `fiatShamirVerify`) and `Properties/FiatShamir.lean:14 fiatShamir_preserves_soundness … : True := by sorry` (a placeholder) |
| origin/z-tech/refactor-sumcheck | 2026-05-18 a309cb0 | +35 | stale | its only files missing from main are `SumcheckProtocol/Properties/Probability/{Agreement,CountingAgreement,CountingPolynomials,Universe}.lean`. These are the counting chain that a447014 deleted as orphaned |
| origin/z-tech/{rm-add-workaround, user-prover-everywhere, interactive-protocol, domain_generalization} | 2026-02…04 | 0 | fully merged | — |
| rl/S01, rl/O01, rl/O03, rl/O04, rl/T01, rl/init-slot2, rl/init-slot3, rl/wt-test | 2026-11-27/29 | 0 commits over iop-knowledge | ancestors of iop-knowledge | worker slots of the Nov-29 swarm |
| rl/C02 | 2026-11-29 b23ed5e | +2 over iop-knowledge (cherry: equivalent) | absorbed: `LinearCodes/NovelBasis{,Degree,FFT}.lean` are byte-identical in iop-knowledge | LCH14 novel basis, exact degree, forward transform |
| rl/P00 | 8c20fa0 | +1 (equivalent) | absorbed | `LinearCodes/Uniform.lean`, `IOPKnowledge/ProbBridge.lean` |
| rl/P06 | 294e012 | +1 (equivalent) | absorbed | `IOPKnowledge/JointLaw.lean` |
| rl/S02 | 9480f85 | +1 (cherry `+`: the patch differs only in the umbrella) | absorbed (`RoundCodec.lean` identical) | `IOPKnowledge/RoundCodec.lean` |
| rl/S06 | 111f8bb | +1 (equivalent) | absorbed | `SumcheckProtocol/IP/InnerProductReduction.lean` |
| rl/S07 | 47eceac | +1 (equivalent) | absorbed | `IOPKnowledge/Folding.lean`, `LinearCodes/SuffixMask.lean` |
| rl/S08 | 76a8991 | +1 (equivalent) | absorbed | `IOPKnowledge/RoundDegree.lean` |
| rl/T03 | fa5924b | +1 (equivalent) | absorbed | `IOPKnowledge/Query.lean` |

**Bottom line.** No branch holds unmerged work that matters for the library. The one exception is
the stale Fiat–Shamir definitions on `z-tech/linear-codes`, and those are definitions plus a `True`
placeholder. The furthest-along tree is **160549ab** = merkle-forest-vc + 1 = origin/main + VC
contracts. Every rl/* branch is already in iop-knowledge, and so in origin/main.

### Key declarations added per line (furthest-along tree)

- **IOPKnowledge (squashed into #35).**
  - `IOPContract.IOP` (Contract.lean:109), `Query`/`Query.run` (:80, :91), `View` (:119), `Complete` (:145),
    `StateFunction` (:154), `KnowledgeSound` (RBR, :179), `ZeroKnowledge` (HVZK, :203),
    `QueryComplexity` (:215), `Fulfils` (:224).
  - `IOPKnowledge.TerminalLaw` (Security.lean:59), `nativeState` (:65), `chainBad` (:102),
    `KnowledgeSoundWith` (:111), `firstMessageExtractor` (:128).
  - `ClaimChain.knowledgeSoundWith_of_claimChain` (ClaimChain.lean:303), `knowledgeSound_of_claimChain` (:320),
    `terminalLaw_of_chain` (:187).
  - `Conditioning.knowledgeSound_of_fiber` (Conditioning.lean:390), `rbr_round_condProb_le_of_fresh_polynomial` (:365).
  - `RoundReduction.round_reduction_prob` (RoundReduction.lean:53), `card_agree_le_poly` (RoundAgreement.lean:31).
  - `PartialReduction.adaptive_soundness` (PartialReduction.lean:228).
  - `RoundCodec.Msg/decode` (RoundCodec.lean:25/30), `RoundDegree.Deg` (:41), `roundFn` (:131), `sumcheck_reduction` (:321).
  - `Query.run_eq_of_agree_readSet` (Query.lean:231), `queryComplexity_of_readsWithin` (:287).
  - `JointLaw.prob_joint_of_fiber` (JointLaw.lean:46), `ProbBridge.prob_eq_seedProb` (:87).
- **merkle-forest-vc / 160549ab.**
  - `VCContract.Instance/Batch/Complete/HidingComplete/Claim/Break` (Contract/Basic.lean:8–64).
  - `VerifierModel` (Contract.lean:33), `bindingGame` (:42), `PositionBinding` (:62), `Fulfils` (:98),
    `ProverModel` (:111), `SelectiveOpeningPrivacy` (:136), `HidingFulfils` (:147).
  - `AdaptiveComp`, `run_coll_le` (AdaptiveCollision.lean:15, :152), `coupling_trace_le_collisionBound` (:262).
  - `SeparatedForest` scheme (Src/Merkle/SeparatedForest.lean) and its `instanceFor`/`hidingComplete_iff`
    (Instances/SeparatedForestContract.lean:18, :80).
- **review-pr-31.** `mt_binding` (Theorems/Binding.lean:159), `mt_extractability` (Extractability.lean:81),
  `mt_root_hiding`/`mt_privacy` (Hiding.lean:111, :242), `HasHiding` (Src/Security/Hiding.lean:32).

---

## 2. The pinned commit 160549ab

- `bizook/lakefile.toml:24-27`: `name = "sumcheck"`, `git = "https://github.com/z-tech/z-lean"`,
  `rev = "160549ab47b7a6fded8f811ae6af318bc21d327c"`. `lake-manifest.json:17-23` agrees. The
  uncommitted diff in `bizook` replaces an earlier `path = "../z-lean"` override, whose comment
  named 3fe5c10 on iop-knowledge.
- Commit: `160549ab Fri Dec 4 14:48:37 2026 +0100, Andrew Z, "Separate VC batch and completeness
  contracts from random-oracle games"`. Its parent is a6c964e, the head of `z-tech/merkle-forest-vc`.
- **The local z-lean repo does not have this object.** `git rev-parse 160549ab` fails there, and no
  local or remote-tracking ref contains it. The commit exists only in `bizook/.lake/packages/sumcheck`,
  which lake fetched from GitHub, where it is `HEAD detached at 160549a` with no branch. It is
  probably a newer push of `z-tech/merkle-forest-vc` that the local clone never fetched.
- What it contains: everything in origin/main (IOPKnowledge, NovelBasis, InnerProductReduction),
  plus the merkle-forest-vc VC contracts, plus the Contract/Basic split.

---

## 3. Module classification (tree at 160549ab: 207 `.lean` files, 34,658 lines)

| Library | Lines | Files |
|---|---|---|
| LinearCodes | 12,016 | 40 |
| SumcheckProtocol | 10,257 | 65 |
| VectorCommitment | 6,958 | 56 |
| IOPKnowledge | 2,900 | 14 |
| Kilian | 1,548 | 8 |
| PCP | 289 | 4 |
| InteractiveProtocol | 247 | 4 |
| Upstream | 225 | 1 |
| Hasher | 168 | 4 |

### 3a. IOP contracts / knowledge soundness (1,981 lines)
| File | Lines | Abstraction |
|---|---|---|
| IOPKnowledge/Contract.lean | 233 | ideal public-coin IOP, `prob`/`condProb` (ℚ counts), Complete, RBR `KnowledgeSound`, HVZK `ZeroKnowledge`, `QueryComplexity`, `Fulfils` (Chiesa–Yogev Defs. 23.1.x, 31.1.x) |
| IOPKnowledge/Security.lean | 134 | `TerminalLaw`, `nativeState`, `chainBad`, `KnowledgeSoundWith`, `firstMessageExtractor` |
| IOPKnowledge/Conditioning.lean | 412 | fibre counting turned into exact conditional probabilities; polynomial-root and query fibre bounds; `knowledgeSound_of_fiber` |
| IOPKnowledge/ClaimChain.lean | 337 | **the generic lift**: decoder + claim chain + nonnegative ledger + per-round bounds give named RBR knowledge soundness |
| IOPKnowledge/Query.lean | 524 | read set, answer table, locality, `readAll`/`readThenDecide`, `queryComplexity_of_readsWithin` |
| IOPKnowledge/Example.lean | 165 | trivial example (R = True) and `TwoRound` (R = `w = 0`, error 1/\|F\|). Built as the separate lib `IOPKnowledgeExample` |
| IOPKnowledge.lean | 30 | umbrella. Line 18 claims "Mathlib-only", which is **false**: see §5, surprise 1 |
| (also counted in §3i) ProbBridge 109, JointLaw 67 | | |

### 3b. Sumcheck (847 lines in IOPKnowledge; 10,257 in SumcheckProtocol)
- **Protocol-neutral pieces in IOPKnowledge:**
  - RoundAgreement.lean 87: two distinct degree-≤d polynomials agree on ≤d points.
  - RoundReduction.lean 62: one-round reduction, error d/\|F\|.
  - PartialReduction.lean 289: first k rounds; adaptive error k·d/\|F\|.
  - RoundCodec.lean 70: compressed round message (linear coefficient dropped).
  - RoundDegree.lean 339: `Deg` combinators, hypercube `roundFn`, `sumcheck_reduction`.
- **SumcheckProtocol (CompPoly `CMvPolynomial`-based concrete protocol):**
  - Src 1,202, Properties 6,726, IP 1,245, Tests 1,051.
  - Main files: Theorems/Soundness.lean 565, Completeness.lean 265, Lemmas/SoundnessLemmas.lean 976,
    MultilinearProverBridge.lean 1,088, IP/SharpSAT/* 641, IP/InnerProductReduction.lean 294.
  - Lemmas/AgreementBridge.lean 93 adapts it to RoundAgreement.
  - All 30 files that import CompPoly are in SumcheckProtocol.

### 3c. Vector commitment / Merkle (6,958 lines) and hashing (168)
- **Src 1,674:**
  - Trait.lean 35: `VectorCommitment`, `HidingVectorCommitment`.
  - Merkle/{Scheme 209, Shape 369, Capped 187, SeparatedForest 224, Refinement 97, …}.
  - Security/{PositionBinding 194, Hiding 49, Extractability 56, Equivocation 58}.
- **Properties 3,649:**
  - Theorems/Binding.lean 308 (`mt_binding`, which assumes injective hashes), Completeness.lean 961,
    Extractability.lean 260, Hiding.lean 251.
  - Probability/RandomOracle.lean 189 (its own `OracleSpec`/`OracleComp`), AdaptiveCollision.lean 296, ROHasher.lean 105.
  - **sorry** at Probability/Collision.lean:55 and at Instances/{BindingROM.lean:82,84,85,
    HidingROM.lean:70,72, ExtractabilityROM.lean:71,73, EquivocationROM.lean:86,88}.
  - The umbrella `VectorCommitment/Properties.lean:3-7` imports those files. Zook avoids them because
    it imports only `VectorCommitment.Instances.SeparatedForestContract`.
- **Contract layer (160549ab):** Contract.lean 155, Contract/Basic.lean 69, Instances 373, Profiles 267,
  Examples 242, Tests 481.
- **Hasher (168):** `Compress`, `HashValue`, `VarArityHash`, `DomainEncoded` typeclasses that mirror the Rust `ark_interop`.

### 3d. Kilian / BCS compiler (1,548 lines)
- Src/Construction.lean 87, Src/Honest.lean 77, Properties/Adversary.lean 128, Reductor.lean 153,
  Lemma53.lean 598, Theorem51.lean 497.
- `kilian_soundness` (Theorem51.lean:461) is ePrint 2024/1434 Thm 5.1, PCP + VC → 3-message argument.
  It is proved, with one `sorry` mention in a comment only, and takes three explicit cryptographic
  hypotheses.
- **It is built on `PCPSystem`, not on `IOPContract.IOP`.** There is no BCS for multi-round IOPs.

### 3e. PCP (289 lines)
PCP/Src/Trait.lean 103 (`class PCPSystem`, line 44), Security/Soundness.lean 72, Probability.lean 110.

### 3f. Linear codes (≈11,000 lines excluding §3g/§3i)
- **Core:** LinearCode.lean 119 (`class LinearCode`), Algebraic/{Code 412 (`hammingWeight`, `MinDistAtLeast`, `IsMDS`),
  Restriction 125, Agreement 79}, ReedSolomon.lean 162, ReedSolomonProperties.lean 799 (one `sorry` mention in a doc
  comment), ReedSolomonSoundness.lean 129.
- **MCA/** 8,982 lines (mutual correlated agreement):
  - Definitions 227 (also defines `seedProb`).
  - JohnsonBound 342, ListDecoding/* 1,642, Case2/* 1,549, RS/MCABound 911, Tensor 482, UniqueDecoding 540.
  - Applications/STIR 291 and Profile 161.
- **NovelBasis:** NovelBasis.lean 85, NovelBasisDegree.lean 144, NovelBasisFFT.lean 328 (LCH14).
- **Corradi:** Upstream/Combinatorics/Corradi.lean 224.
- Research/Capstones 66, Examples/RSSmokeTest 114.

### 3g. Folding / suffix mask (323 lines)
IOPKnowledge/Folding.lean 42 (`foldN`, `foldsN`, `cellD`); LinearCodes/SuffixMask.lean 281 (char-2 suffix-selector cube sums).

### 3h. Simulation / ZK (no dedicated module)
- `IOPContract.IOP.ZeroKnowledge` (Contract.lean:203) is a definition only.
- Generic finite-law tools: JointLaw.lean 67 and LinearCodes/Uniform.lean 153 (masked or surjective
  additive laws, `seedProb_adaptive_joint_mask` :126).
- VC-side privacy: `mt_privacy` (Theorems/Hiding.lean:242), `SelectiveOpeningPrivacy` (Contract.lean:136),
  Profiles/TwoStagePrivacy.lean 72.
- There is **no simulator type, no simulator composition, and no ZK transfer through commitments**.

### 3i. Probability utilities — five separate carriers
1. `IOPContract.prob/condProb` (ℚ, Bool events, Contract.lean:42-47). Tools: Conditioning, ProbBridge 109, JointLaw 67.
2. `LinearCodes.seedProb` (ℚ, Prop events, MCA/Definitions.lean:49). Tools: SeedProbLemmas.lean 109, Uniform.lean 153.
3. `probEvent` (InteractiveProtocol/Properties/Probability.lean:12), used by SumcheckProtocol.
4. PCP/Probability.lean 110 (`acceptanceProb`, PCP/Src/Trait.lean:96).
5. A PMF/free-monad RO stack in VectorCommitment (RandomOracle.lean:85 `OracleSpec`, :150 `OracleComp`;
   AdaptiveCollision.lean:15 `AdaptiveComp`), used by Kilian.

`ProbBridge.prob_eq_seedProb` bridges 1↔2. Zook's I00 bridges 1/2 to VCVio (§4).

### 3j. Polynomial utilities
- RoundDegree `Deg` (Mathlib `natDegree`).
- RoundAgreement.
- SumcheckProtocol/Properties/Lemmas/{CMvPolynomial 163, Degree 483, Eval 529, Monomials 62, Hypercube 381}.
- NovelBasis*.
- CompPoly bridges in SumcheckProtocol/Src/CMvPolynomial.lean 96.

### 3k. Legacy interactive-protocol framework (247 lines)
InteractiveProtocol/Src/Protocol.lean 42 (`PublicCoinProtocol S C n`), Properties/IPClass.lean 157 (`IPCertificate`, `InIP`).
Only SumcheckProtocol uses it. **It does not connect to `IOPContract`.**

---

## 4. Zook consumption: consumed, duplicated, half-extracted

Zook (`Zook/` 24,932 lines, 91 Lean files across Zook/Review/Upstreaming) imports 20 distinct z-lean
modules (`grep '^import'`):
- **IOPKnowledge:** RoundReduction ×3, Query ×3, ProbBridge ×3, RoundDegree ×2, Conditioning ×2,
  ClaimChain ×2, and Security, RoundCodec, JointLaw, Folding, Contract ×1 each.
- **LinearCodes:** Uniform, SuffixMask, NovelBasis{,Degree,FFT}, MCA.Definitions.
- **SumcheckProtocol:** …AgreementBridge, …SoundnessLemmas (the latter only in `scripts/CheckSumcheckReuse.lean`).
- **VectorCommitment:** Instances.SeparatedForestContract.
- **Never imported:** Kilian, PCP, Hasher, InteractiveProtocol, LinearCodes.MCA (apart from `seedProb`),
  LinearCodes code classes, and IOPKnowledge.PartialReduction.

### 4a. Consumed directly (real use, not only re-export)
| z-lean declaration | Zook evidence |
|---|---|
| `IOPContract.*` (whole contract) | Review/IOPContract.lean:1 imports it. Review/ProofTargets.lean:81 `m.protocol.Fulfils R …` |
| `IOPKnowledge.{TerminalLaw,nativeState,chainBad,KnowledgeSoundWith,firstMessageExtractor,…}` | TargetsRev2.lean:68 `export IOPKnowledge (… TerminalLaw nativeState …)`. Used in I05 target :1550 and :1602 |
| `ClaimChain.knowledgeSoundWith_of_claimChain(_of_terminal)` | I07.lean:74-75 export. I07.lean:78-80 `target` applies it. I05.lean:61-66 exports the `native_*` laws |
| `Conditioning.*` | I01.lean:14-33 (pure shim, see 4c). Used by R02, R06, R08, S02 through I01 |
| `RoundReduction.round_reduction_prob` | R06.lean:146 |
| `RoundReduction.card_agree_le_of_endpoints` | Upstreaming/EncodedFold.lean:33 |
| `RoundCodec.decode/decode_of_rep/decode_endpoints/decode_poly` | R04.lean:63-92, R05.lean:63-117 |
| `RoundDegree.Deg/roundFn_deg/roundFn_add_endpoints` | R03.lean:54 `export IOPKnowledge.RoundDegree (Deg)`, R03.lean:237. EncodedFold.lean:20 |
| `Query.*` (readSet, run_eq_of_agreeOn, queryComplexity_of_readsWithin, ReadsWithin, AgreeOn) | V00.lean:51-60 export. TargetsRev2.lean:253. P01.lean:472 |
| `JointLaw.prob_joint_of_fiber` | M07.lean:36-43 (perfect-HVZK fibre-to-joint step) |
| `ProbBridge.*`, `LinearCodes.seedProb` | I00.lean:41-42 export and :73-76. M00.lean:24. Upstreaming/CodeSampling.lean:1 |
| `LinearCodes.Uniform.*` | M00.lean:15-17 export. M04 `ltri` uses `M00.prob_masked_surjective` |
| `LinearCodes.NovelBasis*` | C00/C01 via Upstreaming shims. Upstreaming/{NovelBasisRank,NovelBasisPad,InterleavedDistance}.lean import them |
| `VCContract.*`, `VectorCommitment.check/open`, `HidingVectorCommitment.commit_hiding` | Zook/Char2/CommittedVerifier.lean:48-173 (`verify`, `binding_break_of_verify` :95, `verify_honest` :145, `accepts_honest` :173). This file is untracked/new and is in `Zook/Char2.lean:3` and `scripts/CheckAxioms.lean:12-13` |
| `SumcheckProtocol…AgreementBridge` (`message`, `nextClaim_message`, `card_agree_le`) | Upstreaming/SumcheckAgreement.lean:13 export |

### 4b. Duplicated locally (generic body still in Zook, no z-lean home yet)
| Local body | Evidence | z-lean counterpart |
|---|---|---|
| Schwartz–Zippel fibre core (`totalDegree_le_of_degreeOf_le_one`, `card_roots_ratio_le`, `prob_le_of_root`, …) | R02.lean:19-26 says "VERBATIM copy … staged for z-lean … delete once pinned"; bodies at :41-110 | none. Staged at `/private/tmp/zook-swarm/z-lean-work/Upstream/Probability/SchwartzZippelFiber.lean`, never landed |
| `BatchRoots` (random-aggregation root bound) | R08.lean:30-33, :52 "Generic core … staged for z-lean … VERBATIM copy" | none |
| Statement encoding and IOP pullback (`Encoding`, `IOP.pullback`, `Complete/KnowledgeSound/ZeroKnowledge/Fulfils.pullback`) | Review/Encoding.lean:10-14 and Upstreaming/Lift.lean:21-104, **both in `namespace IOPContract`** | none (`grep pullback` in z-lean: 0) |
| Model and capstone packaging (`Bounds`, `Budgets`, `Model`, `Contract`, `Capstone`, `capstone_of_parts`) | Review/ProofTargets.lean:15-89 | none. It wraps `Fulfils` |
| Code abstraction `CodeFam`/`LevelCode`/`enc`/`encInter`/`Close`/`decSpec` | InterfacesRev2.lean:170-246 (frozen) and C02/C05/C06 ("any code family") | z-lean `class LinearCode` (LinearCode.lean:54), `Submodule` codes (Algebraic/Code.lean:44-69). **Unused**: Zook goes to ArkLib instead (C01-C03, C07 import `ArkLib.Data.CodingTheory.{ReedSolomon,ProximityGap.BCIKS20.EpsCa,BerlekampWelch}`) |
| Interleaved distance, unique decoding | Upstreaming/InterleavedDistance.lean:8-154 (namespace `LinearCodes.InterleavedDistance`) | none (no "interleav" in z-lean LinearCodes) |
| Query sampling with replacement (`prob_forall_mem = (\|D\|/n)^t`) | C04.lean (doc :1-25) | none |
| Push-forward average `avg_comp_of_uniform`, L-TRI step | M04.lean:63 | partial: JointLaw/Uniform |
| R1CS | Review/R1CS.lean:16-22 (square) plus F02 bridge to ArkLib's rectangular R1CS | ArkLib `ProofSystem.ConstraintSystem.R1CS` |
| Fixed-transcript BCS binding/opening | CommittedVerifier.lean:95-173 | none (Kilian is PCP-only) |

### 4c. Half-extracted (shims and namespace squatting)
- **Pure re-export shims in Zook** (body removed, alias kept):
  - I01.lean:14-33 → Conditioning.
  - I00.lean:41-42 → ProbBridge. Its VCVio bridge, :49-80, is still local and generic.
  - M00.lean:13-24 → Uniform/ProbBridge.
  - V00.lean:51-60 → Query. It also keeps thin `readsWithin_iff` (:62) and `lread/card/mono` wrappers.
  - R06.lean:51-57, :72 → RoundReduction.
  - R03.lean:54 → RoundDegree.
  - R00.lean:65, :90 → `Upstreaming.Folding`, which is itself a shim to IOPKnowledge.Folding: **a double hop**.
  - I05.lean:61-66, I07.lean:74-75 → ClaimChain.
- **Upstreaming shims:** Folding.lean (7 lines, `export IOPKnowledge.Folding`), NovelBasis.lean, NovelBasisDegree.lean,
  NovelBasisFFT.lean, SuffixMask.lean, UniformMask.lean (3–7 lines each, import only), and SumcheckAgreement.lean:13.
  The Upstreaming.lean table (lines 25-36) still lists Folding, NovelBasis* and SuffixMask as "z-lean (moved)".
- **Local bodies already in z-lean's namespace** (they squat names that will collide on upstreaming):
  - Upstreaming/EncodedFold.lean:5 `namespace IOPKnowledge.EncodedFold` (`Code` :11, `count` :25).
  - Upstreaming/CodeSampling.lean:7 `namespace LinearCodes.Sampling`.
  - Upstreaming/NovelBasisRank.lean:14 `namespace LinearCodes.NovelBasis`.
  - Upstreaming/NovelBasisPad.lean:11 `LinearCodes.NovelBasis.Pad`.
  - Upstreaming/InterleavedDistance.lean:8 `LinearCodes.InterleavedDistance`.
  - Review/Encoding.lean:10 and Upstreaming/Lift.lean:21 `namespace IOPContract`.
- **Stale doc:** I00.lean:13-15 says z-lean is "pinned `d6202f1f`", but the pin is 160549ab.
- **Unconsumed by Zook:** `PartialReduction.adaptive_soundness`, `RoundDegree.sumcheck_reduction`/`honest_structure`.
  Only the held-out clients use them (`planning/reusable-lean/heldout/H0{1,2}*.lean`; RoundDegree.lean doc names "the held-out client's `Vm`").
  Zook's front sumcheck proves its rounds one by one in R06/S02 instead.

---

## 5. Missing for a reusable "proofs about ZK IOPs" library

Ordered by the number of next-client obligations each would remove.

1. **Protocol-as-data schedule and composition.**
   - `IOPContract.IOP` (Contract.lean:109) is monolithic: one prover function indexed by round
     number, uniform `Sym`/`len`, and a single query phase.
   - It has no typed stages, no sequential composition, and no lens/lift.
   - Zook's `Schedule.lean`, R00 (1,002 lines) and P00-P04 (~2,800 lines) hand-build what a stage
     program would generate.
   - The bizook pilot (`planning/reusable-lean/pilot/StageProgram.lean` 136, StageContract 197,
     StageIOP 55, CausalRounds 130, ObservedVerifier 70, ObservedCommitments 147) already prototypes
     this on top of `IOPKnowledge.Conditioning`, but it is not in z-lean.
   - Model to copy: ArkLib `ProtocolSpec` (dir + types per step), `seqCompose_*`, and `LiftContext/Lens`.
2. **HVZK simulator algebra.**
   - z-lean has `ZeroKnowledge` (def only) plus JointLaw/Uniform.
   - Missing:
     - a `Simulator` type;
     - "perfect HVZK from a per-round masked-law decomposition";
     - simulator composition across stages;
     - ZK preservation under statement pullback (Zook has this locally, Lift.lean:75);
     - ZK of the committed/BCS protocol from VC hiding plus IOP HVZK.
   - Zook's M02-M08 run to ~2,900 lines.
3. **Standard soundness / knowledge soundness and RBR ⇒ KS (Σκ).** `Contract.lean` defines only the
   RBR variant. There is no plain `Sound`/`KnowledgeSoundStd` and no union-bound theorem
   `KnowledgeSound κ → standard KS (Σ_i κ_i)`. Pinned ArkLib (51a35e4) has
   `GuardedForm.knowledgeSoundness_of_rbrKnowledgeSoundness` (Security/GuardedBridges.lean:130).
4. **BCS / Fiat–Shamir compiler soundness for `IOPContract.IOP`.**
   - Kilian (Theorem51.lean:461) covers only PCP → 3-message.
   - Fiat–Shamir exists only as stale definitions plus a `True := sorry` on `origin/z-tech/linear-codes`.
   - Zook's CommittedVerifier covers fixed-transcript binding only.
   - Needed: IOP + VC (position binding, hiding) → interactive argument, then the FS/ROM step with
     state-restoration error.
5. **Merkle binding in the ROM, fully proved and wired to the contract.**
   - Proved: deterministic `mt_binding` (injective hashes) and `run_coll_le`.
   - Still `sorry`: the ROM instance obligations at BindingROM.lean:82-85, HidingROM.lean:70-72,
     Extractability/Equivocation, and Collision.lean:55.
   - `VCContract.PositionBinding` (Contract.lean:62) has only `positionBinding_zero_of_no_break` (:77).
6. **Proximity-gap / code lemmas usable by IOP clients.**
   - z-lean MCA (8,982 lines) and ArkLib BCIKS20 overlap.
   - Zook's CA bound comes from ArkLib (C03.lean:3).
   - Missing in z-lean: a generator-matrix code record with interleaving, unique-decoding fold
     (`EncodedFold`), sampling-with-replacement law (C04), and a pad-rank/privacy law (C08, CodeSampling).
7. **One probability carrier.** There are five (§3i). The library should choose one, perhaps
   `IOPContract.prob` with a proven bridge to VCVio `Pr[…]`, which is Zook's I00.lean:57-80, and retire `probEvent`/`seedProb` duplicates.
8. **Generic union bound over rounds and challenge freshness.**
   - It exists inside `PartialReduction.adaptive_soundness` (sumcheck-specific) and inside ClaimChain (per round).
   - There is no standalone "first bad round" or "fresh-challenge root bound" toolkit (Schwartz–Zippel
     multivariate R02, batch roots R08).
9. **Statement-encoding transfer.** `Encoding` and `IOP.pullback` for all four contract fields
   (Upstreaming/Lift.lean) is generic and ready to move.
10. **Efficiency side conditions.** `Contract.lean:30-33` admits that running time cannot be expressed.
    Nothing reasons about proof size or verifier cost. Zook's V01-V04 do this ad hoc.

---

## 6. Sibling repos

| Repo | What | Size | Last commit | Overlap with z-lean | Worth adopting |
|---|---|---|---|---|---|
| **ArkLib** (local `main`) | Verified-zkEVM library for oracle reductions and SNARK components. Top level: `AGM` 177, `CommitmentScheme` 1,066, `Data` 48,313, `OracleReduction` 10,380, `ProofSystem` 15,728, `ToMathlib` 2,507, `ToVCVio` 458 | 226 files / 78,989 lines | 263def1fb 2026-02-11 (v4.26). **Stale**: Zook pins `Arklib` 51a35e4 (2026-11-17), with 1,220 files / 351,560 lines, 0 `sorry` in OracleReduction, and 11 files with `sorry` overall | protocol model (`ProtocolSpec`), RBR knowledge soundness, codes (RS, BCIKS20 proximity gaps, Berlekamp–Welch, Johnson, list decoding), sumcheck, FRI/STIR/Binius/Spartan specs, BCS/FS stubs | `ProtocolSpec n := {dir : Fin n → Direction, Type : Fin n → Type}` (ProtocolSpec/Basic.lean:29) with `take/drop/extract` and `seqCompose` (Composition/Sequential/General.lean:37-446; pinned copy adds `seqCompose_rbrKnowledgeSoundness_of_guarded`, GuardedRoundByRound.lean:70). `LiftContext/Lens.lean` for context lifting. A `Security/Implications.lean` family. **Weak spot**: ZK is only `structure Simulator` (Security/Basic.lean:424). BCS (BCS/Basic.lean, 80 lines) is a design doc. The local copy has `rbrKnowledgeSoundness_implies_knowledgeSoundness … := by sorry` (Implications.lean:95-100) |
| **CompPoly** (local fork `z-tech/CompPoly`, branch `z-tech/cmvpoly-univariate-evalext-and-lawfulbeq`) | computable polynomials: `CMvPolynomial`, `CMlPolynomial`, `CPolynomial`, `CBivariate`, with RingEquivs to Mathlib. Fields: BN254, BLS12, BabyBear, KoalaBear, Goldilocks, Mersenne, Binary, Pratt certs | 180 files / 52,114 lines (Fields 19,563, Univariate 14,019) | 5cae809 2026-05-31 "cleanup" | z-lean SumcheckProtocol (30 files) imports it. IOPKnowledge does not. z-lean pins upstream tag v4.35.0; bizook overrides to a1ac8925 (lakefile.toml:15-21) | computable↔Mathlib `RingEquiv` pattern for executable specs. Binary fields could carry GF(2^128) test vectors |
| **kilian-lean** (`ZiyiGuan/kilian-lean`) | fork of z-lean at 2ae8dd8 (#29, which is in z-lean main), same layout | 168 files / 28,408 lines | 2ae8dd8 2026-06-15, **plus 19 uncommitted modified files (+214/−21) and untracked `doc/MODEL_SEPARATION.md`, `MODEL_SEPARATION_SEAMS.md`, per-library READMEs** | full overlap (it is an old z-lean) | its model-separation labels: `-- MODEL: ROM` headers, the rename `kilian_soundness` → `kilian_soundness_rom`, and docs splitting standard-model from ROM results. Worth adopting as a z-lean convention so ROM-only theorems are marked |
| **makeproof** (`z-tech/makeproof`) | Rust: Groth16 (arkworks) proof of a Sigstore/Rekor RFC 6962 Merkle inclusion | 5 `.rs` / 666 lines, no Lean | 286242d 2026-03-23 | none in Lean. Conceptually RFC 6962 Merkle paths versus z-lean Merkle shapes | possible conformance test vector for a Merkle `Shape`. Nothing else |
| **ldt** (`arkworks-rs/ldt`, branch `z-tech/FRI`) | Rust low-degree tests: FRI, STIR, domains, poly utilities | 41 `.rs` / 5,032 lines, no Lean | eb05135 2024-08-01 "chkpt" | none in Lean. Matches z-lean MCA/STIR applications and ArkLib Fri/Stir | none beyond reference semantics |
| **greenfield_zook** | **a symlink to `bizook`** (`greenfield_zook -> bizook`, created Nov 17). Its git remote is `z-tech/zurkon` | same as bizook | f7d7d82 2026-11-29 | — | not a separate repo. Ignore it in inventories to avoid double counting |

---

## Surprises

1. **The `IOPKnowledge` umbrella is not Mathlib-only.** IOPKnowledge.lean:18 says so, but
   `IOPKnowledge/ProbBridge.lean:2-3` imports `LinearCodes.MCA.Definitions` and `LinearCodes.Uniform`.
   That pulls in `LinearCodes.Algebraic.*` (still no CompPoly). Security/ClaimChain/Conditioning/Query
   are Mathlib-only individually.
2. **The pinned commit is missing from the local z-lean clone.** It exists only in lake's checkout
   (§2), so anyone reproducing from `../z-lean` will not find 160549ab.
3. **z-lean declares root-level `OracleSpec` and `OracleComp`** (VectorCommitment/Properties/Probability/RandomOracle.lean:85, :150).
   VCVio has root-level `OracleSpec` and `OracleComp` too (VCVio/OracleComp/OracleSpec.lean:29).
   So any module that imports both `VectorCommitment.Contract` and VCVio's OracleComp (ArkLib
   OracleReduction) will hit a duplicate-declaration import error. Zook builds today, so the current
   import closure avoids this, but it is a trap for a ZK library that wants ArkLib composition.
4. **Zook takes its codes from ArkLib, not z-lean.** RS, CA (BCIKS20) and Berlekamp–Welch are all
   ArkLib (C01, C03, C07). z-lean's 9k-line MCA development has no Zook consumer.
5. **Generic IOP-contract code lives in bizook under z-lean namespaces.** `IOPContract.Encoding`,
   `IOP.pullback`, `IOPKnowledge.EncodedFold`, `LinearCodes.Sampling` and others will collide on upstreaming.
6. **Double-hop shim:** R00 → Upstreaming.Folding → IOPKnowledge.Folding.
7. **Stale verbatim copies:** R02 and R08 both say "delete once pinned in z-lean", but their staged
   files never landed in any z-lean branch.
