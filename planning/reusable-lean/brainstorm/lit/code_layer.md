# The code layer: Zook's coding theory versus ArkLib, z-lean and Mathlib

Date: 2026-12-04. Read-only study: nothing was built, checked out or edited outside this file.

**Pins and path prefixes** (all `file:line` references are to these checkouts)

| Prefix | Path | Pin |
|---|---|---|
| `IR` | `Zook/Char2/Capstone/InterfacesRev2.lean` | working tree |
| `TR` | `Zook/Char2/Capstone/TargetsRev2.lean` | working tree |
| `W/` | `Zook/Char2/Capstone/Work/` | working tree |
| `AL/` | `.lake/packages/Arklib/ArkLib/Data/CodingTheory/` | ArkLib `51a35e41` (2026-11-17) |
| `ZL/` | `.lake/packages/sumcheck/` (z-lean) | `e37bbcb` (2026-12-04) |
| `ML/` | `.lake/packages/mathlib/Mathlib/` | Mathlib v4.35.0 |
| `CP/` | `.lake/packages/CompPoly/CompPoly/` | CompPoly `a1ac8925` |

**How the numbers were obtained**

- **Measured.** "Code lines" means nonblank, noncomment lines, counted by a small script that skips `/- … -/` blocks and `--` lines. It is close to, but not identical with, `planning/reusable-lean/tools/loc.py`. "Physical lines" means `wc -l`.
- **Measured.** Consumers were found with grep over `Zook/ Review/ scripts/ Upstreaming/`.
- **Estimated.** Everything in §4.6 is an estimate and is labelled as one.

**Frozen status.** The accepted public-statement fingerprint (`planning/reusable-lean/accepted-spec-fingerprint.txt`, 663 constants) contains these code constants:

- from IR: `Bsm2.{CodeFam, enc, encInter, disagreeRows, Close, decSpec, rsFam}`;
- from TR: `G06R2.{agreeSet, decAll, ColDecoder}`.

It does **not** contain `LevelCode`, `LevelCode.{Inj,U,CA,PAD,JointlyClose}`, `CodeHyps`, `codeAt`, `colDist`, `Normalizers`, or any `C0x` target. Those are frozen *intermediate* targets. They feed the generic H00 but are discharged before the five public theorems. The C01 design note ("Zook `LevelCode` predicates become instances") can therefore be implemented without touching a public fingerprint. Only the seven IR and three TR constants above need `Iff.rfl`/`rfl`-level bridges.

---

## 1. Every code-theoretic notion Zook uses, with the closest ArkLib and z-lean definitions

"Frozen" means the constant is in the public fingerprint. "Intermediate" means it is a frozen-file definition outside the public fingerprint.

| # | Zook notion (file:line) | Status | Closest ArkLib (pinned) | Closest z-lean (pinned) / Mathlib | Mismatches |
|---|---|---|---|---|---|
| 1 | `CodeFam F := (n:ℕ+) → (K:ℕ) → Fin n → Fin K → F`, generator rows (IR:170). `Bas` (IR:176) | frozen | `LinearCode.fromColGenMat (G : Matrix ι κ F) := range G.mulVecLin` (AL/Basic/LinearCode.lean:452). `ModuleCode ι F A`/`LinearCode ι F` = `Submodule F (ι → A)` (:182, :185) | `class LinearCode` with `encode : Code → Array F → Array F` (ZL/LinearCodes/LinearCode.lean:54). Submodule codes (ZL/LinearCodes/Algebraic/Code.lean:44) | Zook keeps the **generator data** with explicit `K` and an `ℕ+` length. ArkLib keeps the **set/submodule** over an arbitrary `Fintype ι`. Zook's `gen x i` is exactly `Matrix (Fin n) (Fin K) F` for `fromColGenMat`, so the code is the same up to `mul_comm`: Zook writes `c i * gen x i`, while `mulVec` writes `gen x i * c i`. z-lean's class is `Array`-based and has no proof link (its error field is "documented, not a typeclass field", LinearCode.lean:90). |
| 2 | `enc` (IR:179), `encInter` (IR:182) | frozen | `ReedSolomon.evalOnPoints` (AL/ReedSolomon.lean:42), `Matrix.mulVecLin` | `reedSolomonEncode` (Array, ZL/LinearCodes/ReedSolomon.lean:50), `NovelBasis.encode`, `reedSolomonLinearMap` (ZL/LinearCodes/MCA/RS/Submodule.lean:104) | Zook's `enc` is linear by definition but is not a `LinearMap`. `W/C00.lean:109 encL` and `:120 encInterL` package it, but they have **no consumer** outside C00 (§5). |
| 3 | `LevelCode` = (n, K, gen, padStart, padLen, rad) (IR:226). `levelCode` (IR:235), `auxCode` (IR:239), `codeAt` (TR:267). `LevelCode.enc/encI/genAt` (IR:245-248) | intermediate | none with a pad region or a radius. Same code as `fromColGenMat gen` | none | A pad region inside a code record has no counterpart anywhere. `genAt` zero-extends ℕ indices (IR:248), which ArkLib avoids by using index types. |
| 4 | `disagreeRows y y'` = number of rows where some column differs (IR:190) | frozen | `Δ₀(u,v)` = Mathlib `hammingDist` at row alphabet `Fin m → F` (AL/Basic/Distance.lean:132) | `hammingDist` (ML/InformationTheory/Hamming.lean:41). z-lean `hammingDistance` (ZL/LinearCodes/Algebraic/Agreement.lean:33) and `InterleavedDistance.distance` (ZL/LinearCodes/InterleavedDistance.lean:15) are two more copies | Same function, propositionally: `W/C02.lean:40 disagreeRows_eq_hammingDist` (6 lines). |
| 5 | `colDist enc v z` (TR:90) | intermediate | `hammingDist` | `hammingDist` | Equal to `hammingDist z (enc v)` (`W/C07.lean:201`). |
| 6 | `Close C n K m rad v y := disagreeRows (encInter …) y ≤ rad` (IR:193). `LevelCode.Close` (IR:250) | frozen / intermediate | `Δ₀(u, C) ≤ e` with `distFromCode : ℕ∞` (AL/Basic/Distance.lean:232). Relative `δᵣ(u,C) : ENNReal` (AL/Basic/RelativeDistance.lean:55) | `CorrelatedAgreement`'s `hammingDistance … ≤ e - t` (ZL/LinearCodes/MCA/Definitions.lean:216) | Zook's "close" is **witnessed by a message** `v` (∃ v), not a distance to a set. The radius is **absolute ℕ**. ArkLib's proximity-gap layer is **relative**: `δ : ℝ` in `IsMCA`, `ℝ≥0` in `caError`/`relUDR`, and `ℕ∞`/`ENNReal` for set distances. |
| 7 | `agreeRows` (IR:197), `close_iff_agree` (IR:202). `G06R2.agreeSet` (TR:87). `C03.agreeSet` (W/C03.lean:82) | frozen (`agreeSet`) / intermediate | `projectedWord`, `projectedCodeSubmod` (AL/Basic/LinearCode.lean:311, :323). The `|T| ≥ n(1−δ)` clause of `IsMCA` (AL/ProximityGenerator/Basic.lean:119) | `agreementSet` (ZL/…/Algebraic/Agreement.lean:37), `InRestrictedCode` (ZL/…/Algebraic/Restriction.lean:23) | Zook has **three** agreement-set definitions (IR:197, TR:87, C03:82). C03 re-proves `close_iff_agree` for the `LevelCode` view (C03:88-108). |
| 8 | `JointlyClose w u0 u1` (IR:253) | intermediate | `jointProximityNat₂` (AL/InterleavedCode.lean:879), relative `jointProximity` (:860) | none | ArkLib's joint proximity is on a `WordStack A κ ι = Matrix κ ι A`, which is **transposed** relative to Zook (:116). Zook's pair of `n × w` words is ArkLib's 2-stack over the alphabet `InterleavedSymbol F (Fin w)`. |
| 9 | `decSpec` (IR:217): `some (choose)` iff the close message is unique | frozen | none. `uniqueDecodingRadius` (AL/Basic/DecodingRadius.lean:29) is only a number | none | No library has an abstract "the unique close message, or none". |
| 10 | `Inj := Injective L.enc` (IR:258) | intermediate | follows from `ReedSolomon.dim_eq_deg_of_le` (AL/ReedSolomon.lean:272) plus the range | `encode_injective` (ZL/LinearCodes/ReedSolomonProperties.lean:478), `reedSolomonLinearMap_injective` (ZL/…/MCA/RS/Submodule.lean:267) | Zook proves it directly by polynomial agreement (W/C01.lean:112). |
| 11 | `U := ∀ w v v', v ≠ v' → 2·rad < disagreeRows (encI w v) (encI w v')` (IR:261) | intermediate | `Code.dist`/`‖C‖₀` (AL/Basic/Distance.lean:213). `uniqueDecodingRadius = (d−1)/2 : ℕ` (AL/Basic/DecodingRadius.lean:29). `relUDR = ((d−1)/2)/n : ℝ≥0` (:38). **`minDist_interleavedCodeSet`**: interleaving keeps the distance (AL/InterleavedCode.lean:414). `ReedSolomon.dist_eq_of_le` gives `n−K+1` (AL/ReedSolomon.lean:524) | `MinDistAtLeast` (ZL/…/Algebraic/Code.lean:44), `MDS_unique_decoding` (:356), `InterleavedDistance.unique_decoding` (ZL/…/InterleavedDistance.lean:96) | Zook's U is indexed by message pairs and quantified over every width. ArkLib's is indexed by the set distance. The two are equivalent given Inj and `minDist_interleavedCodeSet`. Zook re-proves the width reduction by hand (`W/C02.lean:73 u_iff_row`). |
| 12 | `CA w e` (IR:267): for a pair that is not `JointlyClose`, `#{θ ∈ F : u0+θ·u1 is rad-close at width w} ≤ e`. A count, not a probability. The ledger supplies `ε = e/|F|` | intermediate | (a) `IsMCA`/`mcaError` (AL/ProximityGenerator/Basic.lean:119, :191): relative `δ:ℝ`, `ENNReal`, supremum over families. (b) `caError`/`epsCa` (AL/ProximityGap/Errors.lean:92, :230): "joint-proximate ⇒ 0, else `Pr[δᵣ ≤ δ_fld]`". This is the closest semantics. (c) DG25 `e_ε_correlatedAgreementAffineLinesNat` (AL/ProximityGap/DG25/Basic.lean:92): **absolute `e`, count `ε`**, but on the line `(1−r)u0 + r·u1` (:81) and stated contrapositively with `Pr > ε/|F|` | `CorrelatedAgreement` (ZL/…/MCA/Definitions.lean:216). Premise is per-row far (`∀ i, e ≤ dist(us i, c)`), not joint far. `MutualCorrelatedAgreement` (:201), ℚ | Count (ℕ) vs ENNReal probability; absolute vs relative radius; line parameterisation `u0+θu1` vs `(1−r)u0+r·u1`; joint-far premise vs per-row-far premise (z-lean); rows-as-symbols vs WordStack. C03 crosses all of these (§2). |
| 13 | `PAD` (IR:273): pad columns `[padStart, padStart+padLen)` are surjective at any ≤ padLen distinct rows | intermediate | **none**. ArkLib has no restriction-surjectivity notion. `projectedCodeSubmod` is the nearest object | `Sampling.DistinctSurjective row budget` (ZL/LinearCodes/CodeSampling.lean:18). `NovelBasisRank.prefix_evaluation_surjective` (ZL/LinearCodes/NovelBasisRank.lean:66), `NovelBasis.Pad.pad_eval_factor` (ZL/LinearCodes/NovelBasisPad.lean:40) | z-lean already states PAD generically. Zook bridges it in `W/C08.lean:50 levelRow_surjective` (4 lines). This capability belongs to z-lean, not ArkLib. |
| 14 | `ColDecoder F n K` (TR:135), `C07.DC` (TR:782), `decAll`/`col` (TR:94, :92) | frozen (`ColDecoder`, `decAll`) / intermediate | `BerlekampWelch.decoder e k ωs f : Option F[X]` (AL/BerlekampWelch/BerlekampWelch.lean:56). `decoder_eq_some` (:99) needs `2e < n−k+1`, `k ≤ n`, injective `ωs`. `hammingDist_le_of_decoder_eq_some` (:83), `not_exists_of_decoder_eq_none` (:133). `linsolve_some/none` (AL/BerlekampWelch/Sorries.lean, proved despite the file name) | none | BW returns a **polynomial** in the monomial basis on `Fin n` with `[NeZero n]`. Zook wants **message coefficients** in the novel basis, hence `W/C07.lean:171 novelCoeffs` plus the degree check. |
| 15 | `rsFam β` = novel basis evaluated on the affine domain (IR:634), `domN` (IR:631), `RSLevel`/`RSAux` (IR:638, :644), `BetaIndependent` (IR:651), `Normalizers` (TR:289) | frozen (`rsFam`) / intermediate | `ReedSolomon.code α deg = degreeLT.map (evalOnPoints α)` with `α : ι ↪ F` (AL/ReedSolomon.lean:65). `mem_code_iff_eval` (:214) | `NovelBasis.basis/encode` (ZL/LinearCodes/NovelBasis*.lean). `reedSolomonSubmodule` (ZL/…/MCA/RS/Submodule.lean:123) duplicates ArkLib. CompPoly `AdditiveNTT.NovelPolynomialBasis` (CP/Fields/Binary/AdditiveNTT/NovelPolynomialBasis.lean:292 `W`, 1,640 lines) is a third novel-basis development | The domain is an `ℕ → F` function plus a proof (`levelDomEmb`, W/C00.lean:316) versus ArkLib's embedding. The code is equated to ArkLib RS through `W/C01.lean:67 range_enc_rsFam`. |
| 16 | Radius conventions: `rad : ℕ`, `LevelShape.δ : ℚ` (IR:93), `δ2` (IR:117) | intermediate | `ℝ≥0` (`relUDR`), `ℝ` (`IsMCA` δ), `ℚ≥0` (`relHammingDist`, AL/Basic/RelativeDistance.lean:42) | ℚ throughout z-lean MCA (`γ : ℚ`) | Bridged in W/C03.lean:60 `relRad`, :68 `card_ge_iff`, :232 `relRad_le_relUDR`. |
| 17 | Interleaved words `Fin n → Fin w → F` (rows as symbols, IR:182). Membership column by column | — | `InterleavedWord := Matrix ι κ A` (AL/InterleavedCode.lean:129) **is definitionally `ι → κ → A`**, so the match is exact. `InterleavedSymbol` (:112), `moduleInterleavedCode`, `C ^⋈ κ` (:161, :342) | `InterleavedDistance.Word` (ZL/…/InterleavedDistance.lean:13), same shape | No representation gap for words. The gap is only `WordStack` (transposed `Matrix κ ι A`), which ArkLib uses for stacks of words in `jointProximity`/`caError`. |
| 18 | Lengths `n : ℕ+`, words on `Fin n` | frozen | `ι` with `[Fintype ι]`, often `[Nonempty ι]`. BW uses `Fin n` with `[NeZero n]` | z-lean `Fin n` with `n : ℕ`; z-lean RS uses `Array` sizes | Benign: `Fin (n:ℕ+)` is a `Fintype`/`Nonempty`/`NeZero` instance. |
| 19 | Fold `foldOnce`/`foldAll`/`eqw` (IR:513-523), `foldCols` (TR:454), `C05.lo/hi` (TR:660-662). One fold is the affine line `lo + θ(lo+hi)` (W/C06.lean:76) | intermediate | `ProximityGap/Folding.lean` (FRI-style, characteristic ≠ 2 assumptions elsewhere), `ProximityGenerator/BinaryTensorFoldAgreement.lean`. Binius fold steps | `IOPKnowledge.EncodedFold.Code` (ZL/IOPKnowledge/EncodedFold.lean:11), `IOPKnowledge.Folding.foldN` | No ArkLib object matches "fold an interleaved oracle by columns". The z-lean `EncodedFold.Code` record is the reusable abstraction; C06 instantiates it. |
| 20 | Probability carriers: `IOPContract.prob` (ℚ, Bool events, ZL/IOPKnowledge/Contract.lean:42), `seedProb` (ℚ, Prop, ZL/LinearCodes/MCA/Definitions.lean:49) | — | `Pr{let x ←$ᵗ S}[…] : ENNReal` via `SampleableType` | — | Bridged by `W/I00.lean:73-80` (`prEvent_le_coe_iff_seedProb_le`). |
| 21 | Query tuples with replacement, `QueryTuple t n := Fin t → Fin n` (IR:44). Laws in TR C04 (`queryLaw`, `zetaLaw`, `termCoord`) | intermediate | none generic (FRI/STIR specification-specific) | none (CodeSampling covers pads, not queries) | C04 is a client-side sampling library (§4.5). |

---

## 2. Zook's imports of ArkLib coding theory, the theorems used, and the adapter size

### 2.1 Imports (grep over `Zook/ Upstreaming/ Review/ scripts/`)

| File | ArkLib import | Purpose |
|---|---|---|
| TR:10 | `ArkLib.Data.CodingTheory.ReedSolomon` | statement of `RS.C01` (TR:1815-1822): the range equals `ReedSolomon.code` |
| W/C03.lean:3 | `…ProximityGap.BCIKS20.EpsCa` | `rs_mcaError_le_of_le_relUDR` |
| W/C03.lean:4 | `…ProximityGenerator.Interleaving` | `mcaError_interleaved_eq` (re-exported via Errors) |
| W/C07.lean:2 | `…BerlekampWelch.BerlekampWelch` | BW decoder |
| W/F02.lean:1, W/F03.lean:2-3 | `ProofSystem.ConstraintSystem.R1CS`, `Spartan.Algebra.Layout`, `Data.MvPolynomial.Multilinear` | not coding theory |

No file in `Upstreaming/` imports ArkLib. z-lean itself depends only on Mathlib and CompPoly (ZL/lakefile.lean:46-49).

### 2.2 ArkLib declarations Zook actually uses (grep of qualified names in `W/C0*.lean`, TR)

| Declaration (pinned location) | Used in |
|---|---|
| `ReedSolomon.code` (AL/ReedSolomon.lean:65) | 23 occurrences in C01, C02, C03, TR |
| `ReedSolomon.mem_code_iff_eval` (:214) | C01:77, :81 |
| `ReedSolomon.dist_eq_of_le` (:524) | C02:156, :169, :181; C03:237 |
| `Code.dist` (`‖·‖₀`, AL/Basic/Distance.lean:213), `Code.pairDist_ge_code_mindist_of_ne` (:316) | C02:92-97, :178 |
| `ModuleCode`, `InterleavedSymbol`, `^⋈`, `projectedWord`, `projectedCodeSubmod` | C03:113-160 |
| `IsMCA`, `AffineLineGenerator`, `mcaError` (AL/ProximityGenerator/Basic.lean:119, :414, :191) | C03:174-276 |
| `relativeUniqueDecodingRadius` (AL/Basic/DecodingRadius.lean:38) | C03:232-250 |
| `ProximityGap.mcaError_interleaved_eq` (AL/ProximityGap/Errors.lean:1063) | C03:269 |
| `ProximityGap.rs_mcaError_le_of_le_relUDR` (AL/ProximityGap/BCIKS20/EpsCa.lean:179) | C03:272 |
| `prEvent_mono` (VCVio `EvalDist/ProbabilityNotation.lean:389`), `SampleableType.ofFintype` | C03:264, :284 |
| `BerlekampWelch.decoder`, `decoder_eq_some`, `hammingDist_le_of_decoder_eq_some` | C07:318-395 |

Zook does **not** use any of the following:

- the ArkLib `caError`/`epsCa` route (`rs_epsCa_le_of_le_relUDR`, EpsCa.lean:81);
- the DG25 natural-number route: `ReedSolomon_ProximityGapAffineLines_UniqueDecoding` (AL/ProximityGap/DG25/ReedSolomon.lean:44) and `affine_gaps_lifted_to_interleaved_codes` (AL/ProximityGap/DG25/MainResults.lean:863);
- `minDist_interleavedCodeSet` (AL/InterleavedCode.lean:414);
- `fromColGenMat`.

### 2.3 Adapter code between ArkLib statements and Zook's frozen predicates (measured code lines)

| File | Section (lines) | Code lines | Role |
|---|---|---:|---|
| C00 | §6 domains and embeddings (271-324) | 35 | builds `Fin n ↪ F` from `domN` + O1 normalizers, because ArkLib RS takes an embedding |
| C01 | §1 `msgPoly`, `enc_rsFam_eq_eval`, `msgPoly_mem_degreeLT`, `range_enc_rsFam`, `range_enc_pow2` (40-97) | 43 | **code identification**: the image of the novel-basis encoder equals `ReedSolomon.code` |
| C01 | `range_levelCode`, `range_auxCode`, `c01` (155-179) | ~16 | per-level instances of the identification |
| C02 | §1 Hamming bridges (36-62) | 21 | `disagreeRows = hammingDist` plus three transported lemmas |
| C02 | §4 RS: `u_of_rs`, `level_dist`, `aux_dist`, `level_u`, `aux_u`, `rs_c02`, `uHyps_rsParams` (146-221) | 56 | ArkLib distance `n−K+1` ⇒ frozen U |
| C03 | §1 radius and agreement bookkeeping (54-109) | 40 | `relRad : ℝ≥0`, `|T| ≥ n(1−δ)` ⇔ `n ≤ |T|+rad`, agreement set |
| C03 | §2 code identification on the interleaved code (111-163) | 42 | Zook `encI` ⇔ `ReedSolomon.code α K ^⋈ Fin w`, `mem_projected_iff` |
| C03 | §3 far pair + close line ⇒ `IsMCA` (165-222) | 50 | event inclusion |
| C03 | §4 relUDR and the probability bound (224-312) | 70 | `relRad ≤ relUDR`; `Pr ≤ mcaError = mcaError(base) ≤ n/|F|`; `ENNReal → ℚ → ℕ` |
| C03 | §5-6 RS instance and RSParams (314-382) | 45 | `ca_mono`, `le_caCount`, per-level/aux instances, `caHyps_rsParams` |
| C07 | §4 BW decoder (305-430) | 97 | `bwDecCol`, `enc_eq_eval_comp`, `colDom_injective`, `bwDecCol_dc/sound/eq_some_iff/eq_none_iff/eq_decSpec` |
| C07 | §5 RS slot (432-474) | 24 | `decColRS`, `rs_c07`, `c07_target` |
| **Total ArkLib-facing adapter** | | **≈539** | |

Supporting, not counted above:

- the probability bridge `W/I00.lean:57-80` (~20 code lines), shared with other files;
- C07 §1 `triCoeffs` (79) and §2 `novelCoeffs` (17), which exist only because BW returns a monomial-basis polynomial.

Ratios of adapter to frozen statement:

- **C03** has 255 code lines to prove a 4-line frozen target (TR:1830-1833) from a 1-line ArkLib theorem chain. About 200 of those lines are pure translation (bridges i–iv, documented in C03:28-41).
- **C01** spends about 59 lines, and it is the only place where the novel basis meets ArkLib.
- **C07** spends 121 lines on BW plus 96 on coefficient recovery.

Three facts the adapter numbers show:

1. **Word representation is not the cost.** ArkLib's `InterleavedWord`/`InterleavedSymbol` are definitionally Zook's row-as-symbol functions (#17).
2. **The cost is the change of measure.** The bridges convert absolute ℕ radii to relative `ℝ≥0`/`ℝ`, and ENNReal probabilities over a supremum back to a ℚ count (C03 §1, §4: 110 lines).
3. **A cheaper ArkLib route exists and is unused.** DG25's `e_ε_correlatedAgreementAffineLinesNat` is stated with absolute `e` and count `ε`. Together with `affine_gaps_lifted_to_interleaved_codes` (needs `ε ≥ e+1`) and `ReedSolomon_ProximityGapAffineLines_UniqueDecoding` (`ε = n`), it would remove the `relRad`/`relUDR`/ENNReal bridges. It would need one reparameterisation, from `(1−r)u0 + r·u1` to `u0 + θ·u1`, i.e. the pair `(u0, u1−u0)`, plus `jointProximityNat₂` ⇔ `JointlyClose`. The DG25 files contain only commented-out `-- sorry` markers (MainResults.lean:486, :1123). They have no live `sorry`. Building this route is the one experiment not yet done. It is the cheapest candidate for shrinking C03 by a further ~60-80 lines (estimate).

---

## 3. z-lean `LinearCodes`: modules, overlap with ArkLib, clients

### 3.1 Module list (pinned `e37bbcb`)

| Module | Physical | Code | Used by a client? | Overlap |
|---|---:|---:|---|---|
| `NovelBasis` | 85 | 44 | yes: IR:4 via `Upstreaming/NovelBasis` | CompPoly AdditiveNTT `NovelPolynomialBasis` (different hypotheses: 𝔽q-linear-independence vs `ℕ → F` + normalizers) |
| `NovelBasisDegree` | 144 | 117 | yes: W/F04 | same |
| `NovelBasisFFT` | 328 | 268 | yes: TR:8, C00, C01 | CompPoly AdditiveNTT `Algorithm`/`Correctness` |
| `NovelBasisRank` | 85 | 63 | yes: TR:9, C01, C07, C08 | — |
| `NovelBasisPad` | 121 | 88 | yes: C08:3 | — |
| `CodeSampling` | 116 | 88 | yes: C08:1, M05:2, MaskLayout:92-96 | none (ArkLib has no PAD notion) |
| `Uniform` | 153 | 120 | yes: M00 via `Upstreaming/UniformMask` | — |
| `SuffixMask` | 281 | 235 | yes: M01 (mask algebra, not codes) | — |
| `MCA/Definitions` | 227 | 117 | **only `seedProb`**: I00:2, ZL/IOPKnowledge/ProbBridge.lean:2 | `Generator`, `ZeroEvading`, `MutualCorrelatedAgreement`, `CorrelatedAgreement` all duplicate ArkLib (below) |
| `Algebraic/{Agreement,Code,Restriction}` | 616 | 379 | transitively only (imported by MCA/Definitions) | duplicates Mathlib `hammingDist`/`hammingNorm` and ArkLib `minDist`, `IsMDS`, `projectedCodeSubmod` |
| `InterleavedDistance` | 170 | 138 | **no** (only the `Upstreaming.lean:10` barrel) | `minDist_interleavedCodeSet` (AL/InterleavedCode.lean:414) + RS distance; Zook's own C02 route |
| `LinearCode` (class) | 119 | 29 | no | ArkLib `LinearCode ι F` (different notion, same name) |
| `ReedSolomon`, `ReedSolomonProperties`, `ReedSolomonSoundness` | 1,090 | 810 | no | ArkLib `ReedSolomon.code`, `minDist_of_le`, `isMDS_code` (Array-based computable encoder is the only unique part; CompPoly also has computable evaluation) |
| `MCA/*` other than Definitions | 8,755 | 5,473 | **no** | see §3.2 |
| `Examples/RSSmokeTest`, `Research/Capstones` | 180 | 78 | no | — |
| **Total `LinearCodes/`** | **12,470** | **8,047** | | |

Of the 8,047 code lines, the client-used set is 1,023 code lines: NovelBasis* 580, CodeSampling 88, Uniform 120, SuffixMask 235, plus `seedProb` inside MCA/Definitions. Another 379 lines (Algebraic/*) are compiled only transitively. About **6,530 code lines (≈10,300 physical) have no client**: MCA 5,473 + RS 810 + LinearCode 29 + InterleavedDistance 138 + Examples/Research 78. The `IOPKnowledge.EncodedFold` record (43 physical / 34 code) lives in `IOPKnowledge/`, not `LinearCodes/`, and is used by C06:89.

### 3.2 Does the MCA development duplicate ArkLib? (statement comparison)

| z-lean MCA (ZL/LinearCodes/MCA/…) | ArkLib (pinned) | Verdict |
|---|---|---|
| `structure Generator F S ℓ` with `toFun : S → Fin ℓ → F`; `combine` (Definitions.lean:31, :39) | `abbrev Generator S ℓ F := S → ℓ → F` (AL/ProximityGenerator/Basic.lean:66) | duplicate, incompatible packaging |
| `ZeroEvading G ε` (ℚ, Definitions.lean:170) | `IsZeroEvadingGenerator` (Basic.lean:70), powers/affine/multilinear instances (AL/ProximityGenerator/ZeroEvading.lean:83-223) | duplicate. ArkLib has more instances |
| `MutualCorrelatedAgreement G c εMCA` over `Submodule F (Fin n → F)`, bad event "∃ T, |T| ≥ n(1−γ), combination ∈ c|T, some row ∉ c|T", ℚ (Definitions.lean:201) | `IsMCA`/`mcaError`/`IsMCAGenerator` over any `ModuleCode ι F A` (Basic.lean:119, :191, :285). Same event shape (`isMCA_iff_vecMul`, :172) | duplicate. ArkLib's is more general (module alphabets, any index type) |
| `CorrelatedAgreement` (per-row far, Definitions.lean:216); `MCA_implies_CA` (CAImplications.lean:82) | `caError`/`epsCa` (Errors.lean:92, :230); `mcaError_le_epsCa_of_two_mul_lt_dist` (:721); `mcaError_eq_epsCa_of_two_mul_lt_dist` (:1036) | overlapping. ArkLib's CA is the joint-proximity form, which is the one protocols use |
| **`MCA_unique_decoding_bound`** (BCGM25 Thm 6.1, UD regime): `seedProb ≤ (max(nγ,1)+1)(ℓ−1)/|S|` for MDS `G`, `γ(ℓ+1) < δ_C/n` (Case2Capstone.lean:464) | **`isMCAGenerator_of_isMDSGenerator`** (BCGM25 Thm 6.1, AL/ProximityGenerator/MDSGenerator.lean:878) with `mdsMCAError` (:98): `(⌊nγ⌋+1)(ℓ−1)/s` for `γ < δ_C/(ℓ+1)`, then a list-decoding regime, then 1 | **duplicate, and ArkLib is at least as strong.** `⌊nγ⌋+1 ≤ max(nγ,1)+1`. ArkLib already uses the integer-honest `+1` correction that z-lean's header (Case2Capstone.lean:23-40) and `Lemma53Examples.lean` argue for. ArkLib also covers module alphabets |
| `MCA_list_decoding_bound` (BCGM25 Thm 6.2) parameterised by an arbitrary `IsListDecodable c τ L` (ListDecoding/MCA.lean:201) | `mdsMCAError`'s middle regime (Johnson-type `1−(ρ+η)^{1/(ℓ+1)}`). `JohnsonBound/`, `ListDecodability/`, `Connections/ListDecodingAndCA` | partial overlap. The "any list-decodability certificate" form is the one z-lean statement without an exact ArkLib twin |
| `Generator.IsMDS` (UniqueDecoding.lean:180), `MaximalDomain` (`IsCADomain`, `IsMaxAgreementDomain`) | `IsMDSGenerator` (Basic.lean:102); `IsMaxAgreementDomain`, `IsMaxCADomain` (AL/Basic/LinearCode.lean:353, :364); `isMaxCADomain_inf_of_isMDSGenerator` (MDSGenerator.lean:475) | duplicate |
| `Tensor.tensorProduct`, `tensorProduct_inducedCode_minDist_at_least` (Tensor.lean:44, :295) | `TensorGenerator`, `isMCAGenerator_tensorGenerator` (AL/ProximityGenerator/TensorGenerator.lean:178) | duplicate |
| `JohnsonBound` (`JohnsonListSize n = n²`, JohnsonBound.lean:71) | `johnson_bound` (AL/JohnsonBound/Basic.lean:206) | ArkLib is the real Johnson bound |
| `RS/Submodule`: `reedSolomonSubmodule` (:123), `_minDist` (:174), `_isMDS` (:323) | `ReedSolomon.code` (AL/ReedSolomon.lean:65), `minDist_of_le` (:422), `isMDS_code` (:518) | duplicate |
| `rs_MCA_caseA` (BCIKS18 Thm 1.2 / BCGM25 Thm 9.2 shape, `Array` inputs, RS/MCABound.lean:660); `ReedSolomonCode.mcaProximityGapError_proven_sound` (ReedSolomonSoundness.lean:62) | `rs_mcaError_le_of_le_relUDR` (UD), `linear_mcaError_le_one_point_five_johnson` (AL/ProximityGap/CapacityBounds/JohnsonMca.lean:39), `affineMcaError_le` (AL/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean:330), BCIKS20 `proximity_gap_RSCodes` (AL/ProximityGap/BCIKS20/ReedSolomonGap.lean:38) | overlapping. ArkLib covers the RS MCA regimes Zook could need, on function-typed codes |
| `Applications/STIR`, `Profile` (STIR/WARP profile bounds, ℚ) | ArkLib `ProofSystem/Stir` (specification layer) | no Zook use; profiler-oriented |

### 3.3 Keep, bridge or retire (public-good perspective)

**Recommendation:** retire MCA (and RS*, LinearCode, InterleavedDistance, Algebraic/*) from z-lean's main library. Move them to an archive branch or a `LinearCodes.Research` lib target. Optionally upstream two pieces to ArkLib. The reasons follow.

1. **No client.** Zook takes RS, CA and BW from ArkLib (C01-C03, C07). It uses only `seedProb` from MCA/Definitions. Nothing else in z-lean imports MCA except `ProbBridge` (for `seedProb`).
2. **Duplicated statements, and ArkLib is ahead.** The headline theorem (BCGM25 Thm 6.1) exists in ArkLib in a more general and slightly tighter form, on the code type every ArkLib protocol consumes. ArkLib `main` is 158 commits past this pin (see `arklib_client_study.md`), so the gap only widens.
3. **Bridging costs more than it returns.** A bridge needs:
   - `Array ↔ function`: z-lean RS works on `Array F`, and `MCA/RS/ArrayBridge.lean` already spends 209 physical lines on this inside z-lean;
   - structure `Generator` ↔ function `Generator`;
   - ℚ `seedProb` ↔ ENNReal `Pr`;
   - `Submodule (Fin n → F)` ↔ `ModuleCode ι F A`.

   Estimate: 250-400 lines of bridge for a development with zero consumers. Judged by the next client's cost, a second MCA vocabulary is a liability: an auditor has to learn which of two `LinearCode`s, two `IsMDS`s and two `CorrelatedAgreement`s is meant.
4. **What is worth saving (upstream to ArkLib, not bridge).**
   - (a) `MCA_list_decoding_bound` in its "any `IsListDecodable` certificate" form;
   - (b) `Lemma53Examples` as a regression test for the real-number-form gap (ArkLib already encodes the fix);
   - (c) the computable `Array` RS encoder, if CompPoly does not already serve that role.
5. **Move `seedProb` first.** Relocate it (and its 10 lemmas, Definitions.lean:49-104; SeedProbLemmas.lean) to `IOPKnowledge/ProbBridge` so that retiring MCA does not break I00/ProbBridge. Algebraic/* then has no importer and can retire with MCA.
6. **InterleavedDistance** (ticket C05, `backlog.json`: "Separate generic interleaved distance from FFT specialization") should be **closed, not implemented**:
   - the generic statement is ArkLib `minDist_interleavedCodeSet` (+ `ReedSolomon.minDist_of_le`);
   - Zook's U already comes from ArkLib distance (C02 §4);
   - the module has no consumer.

---

## 4. Proposed code layer (C01 design note made concrete)

### 4.1 Principles

- **One view.** It holds generator data and nothing else. ArkLib's code object is *derived* as `fromColGenMat gen`, so no third code model is introduced. Capabilities are `Prop` definitions, never structure fields and never a class carrying data (RESUME:312-316).
- **The core is Mathlib-only and lives in z-lean** (`LinearCodes/View/*.lean`). z-lean does not depend on ArkLib today (ZL/lakefile.lean:46-49), and adding ArkLib (≈351k lines, CompPoly pin conflict, see `lakefile.toml` G01 comments) is a separate decision. **The ArkLib bridge file** therefore goes in one of two places:
  - (i) a separate optional lib target `LinearCodes.ArkLibBridge` with its own `require Arklib`, in z-lean or a sibling package;
  - (ii) an upstream PR to ArkLib, which already has `fromColGenMat` and every theorem used.

  Option (ii) has the lowest audit cost for the next client.
- **Zook's frozen constants stay.** `Bsm2.{CodeFam,enc,encInter,disagreeRows,Close,decSpec,rsFam}` and `G06R2.{agreeSet,decAll,ColDecoder}` are kept and bridged by `rfl`/`Iff.rfl`/`disagreeRows_eq_hammingDist`. `LevelCode` and its Props are intermediate. They become `toView` plus `abbrev`s, or are replaced outright.

### 4.2 Lean sketch (Mathlib-only core)

```lean
namespace LinearCodes

/-- Generator-matrix view of a linear code: block index `ι`, message dimension `K`. -/
structure CodeView (F : Type*) [Field F] (ι : Type*) [Fintype ι] (K : ℕ) where
  gen : ι → Fin K → F            -- = Matrix ι (Fin K) F; Zook `LevelCode.gen`, `CodeFam n K`

namespace CodeView
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {K : ℕ} (C : CodeView F ι K)

def enc : (Fin K → F) →ₗ[F] (ι → F)                       -- x ↦ ∑ i, c i * gen x i
def encI (w : ℕ) : (Fin w → Fin K → F) →ₗ[F] (ι → Fin w → F)   -- rows-as-symbols (ArkLib InterleavedWord)
def code : Submodule F (ι → F) := LinearMap.range C.enc
theorem code_eq_fromColGenMat : C.code = LinearCode.fromColGenMat C.gen    -- [bridge file]

-- closeness, agreement, analysis decoder (absolute radius, Mathlib `hammingDist`)
def Close (rad w : ℕ) (v : Fin w → Fin K → F) (y : ι → Fin w → F) : Prop :=
  hammingDist (C.encI w v) y ≤ rad
def agree (w) (v) (y) : Finset ι := univ.filter fun x => ∀ c, C.encI w v x c = y x c
theorem close_iff_agree : C.Close rad w v y ↔ Fintype.card ι ≤ (C.agree w v y).card + rad
def JointlyClose (rad w : ℕ) (u0 u1 : ι → Fin w → F) : Prop
noncomputable def decSpec (rad w : ℕ) (y : ι → Fin w → F) : Option (Fin w → Fin K → F)

/-! Capabilities: Props only. -/
def Inj : Prop := Function.Injective C.enc
def UniqueDec (rad : ℕ) : Prop :=                       -- width 1; every width follows
  ∀ a b, a ≠ b → 2 * rad < hammingDist (C.enc a) (C.enc b)
def CA (rad w e : ℕ) : Prop :=                           -- Zook count form; ε = e/|F| is the client's
  ∀ u0 u1, ¬ C.JointlyClose rad w u0 u1 →
    (univ.filter fun θ : F => ∃ v, C.Close rad w v (u0 + θ • u1)).card ≤ e
def padRow (S : Fin P ↪ Fin K) : ι → (Fin P → F) →+ F   -- pad columns as an additive row map
def PadSurj (S : Fin P ↪ Fin K) (budget : ℕ) : Prop :=
  Sampling.DistinctSurjective (C.padRow S) budget        -- existing z-lean predicate

/-! Generic consequences (moved from C02 §2-3, C07 §3, C08, C03 §1). -/
theorem uniqueDec_iff_interleaved : C.UniqueDec rad ↔ ∀ w v v', v ≠ v' →
    2 * rad < hammingDist (C.encI w v) (C.encI w v')
theorem inj_of_uniqueDec, close_unique, decSpec_eq_some, decSpec_eq_none
theorem ca_mono
-- decoders
def DC (rad) (dec : (ι → F) → Option (Fin K → F)) : Prop :=
  ∀ v z, hammingDist z (C.enc v) ≤ rad → dec z = some v
theorem DC.unique, decAll_of_close, decAll_of_decSpec, eq_decSpec_of_DC_sound
-- PAD ⇒ uniform reads (wrappers of CodeSampling.readShiftLaw / realizeReads)
theorem padSurj_readShiftLaw, padSurj_exists_sample
end CodeView
```

**ArkLib bridge file** (`LinearCodes/View/ArkLib.lean`, or as a PR into ArkLib):

```lean
/-- Capability: the view's code is ArkLib's RS code on an embedded domain. -/
def CodeView.IsRS (C : CodeView F ι K) (α : ι ↪ F) : Prop :=
  (C.code : Set (ι → F)) = ReedSolomon.code α K

theorem CodeView.uniqueDec_of_isRS (h : C.IsRS α) (hinj : C.Inj)
    (hrad : 2 * rad + K ≤ Fintype.card ι) (hK : 0 < K) : C.UniqueDec rad
  -- ReedSolomon.dist_eq_of_le + Code.pairDist_ge_code_mindist_of_ne   (from C02 §4)

theorem CodeView.ca_of_isRS (h : C.IsRS α) (hrad0 : 0 < rad)
    (hrad : 2 * rad + K ≤ Fintype.card ι) (hK : 0 < K) (hw : 1 ≤ w) :
    C.CA rad w (Fintype.card ι)
  -- route A (today): IsMCA + mcaError_interleaved_eq + rs_mcaError_le_of_le_relUDR  (from C03 §1-4)
  -- route B (unbuilt): DG25 ReedSolomon_ProximityGapAffineLines_UniqueDecoding
  --                     + affine_gaps_lifted_to_interleaved_codes  (all-ℕ)

/-- Berlekamp–Welch + degree check + coefficient read-back, for any coefficient map that
inverts the encoder on `degreeLT F K`. -/
noncomputable def bwDecoder (α : Fin n ↪ F) (coeffs : F[X] → Fin K → F) :
    (Fin n → F) → Option (Fin K → F)
theorem bwDecoder_DC (h : C.IsRS α) (hc : ∀ p ∈ degreeLT F K, C.enc (coeffs p) = p.eval ∘ α)
    (hrad : 2 * rad + K ≤ n) : C.DC rad (bwDecoder α coeffs)   -- (from C07 §4)
theorem bwDecoder_sound, bwDecoder_eq_none_iff
```

**Generic triangular read-back** (in `LinearCodes/NovelBasis*` or a Polynomial helper; moved from C07 §1-2). `triCoeffs b K f` for any family `b` with `natDegree (b i) = i`, plus both inverse laws. The novel basis instantiates it.

**Zook side after the change:**

```lean
def LevelCode.toView (L : LevelCode F) : CodeView F (Fin L.n) L.K := ⟨L.gen⟩
theorem LevelCode.U_iff  : L.U ↔ L.toView.UniqueDec L.rad          -- C02 u_iff_row, 1 line
theorem LevelCode.CA_iff : L.CA w e ↔ L.toView.CA L.rad w e        -- Iff.rfl after hammingDist rewrite
theorem LevelCode.PAD_iff : L.PAD ↔ L.toView.PadSurj (padEmb L) L.padLen
theorem Bsm2.close_iff : Close cf n K m rad v y ↔ (⟨cf n K⟩ : CodeView _ _ _).Close rad m v y
-- RS instance (stays in Zook or in z-lean NovelBasis): one lemma per level
theorem rsFam_isRS : (levelCode (rsFam β) l).toView.IsRS (C00.levelDomEmb β hN hl)   -- C01 range lemma
```

### 4.3 Bridges

| Bridge | ArkLib input | Replaces (Zook) |
|---|---|---|
| `code_eq_fromColGenMat` | `LinearCode.fromColGenMat` (AL/Basic/LinearCode.lean:452) | nothing today (new, ~10 lines). It lets every ArkLib theorem on `LinearCode ι F` apply to a view |
| `IsRS` + `uniqueDec_of_isRS` | `ReedSolomon.dist_eq_of_le` (:524), `Code.pairDist_ge_code_mindist_of_ne` (AL/Basic/Distance.lean:316), optionally `minDist_interleavedCodeSet` (AL/InterleavedCode.lean:414) | C02 §2 `u_iff_row`, `u_of_inj_dist`; §4 |
| `ca_of_isRS` | `IsMCA`, `mcaError_interleaved_eq`, `rs_mcaError_le_of_le_relUDR`, or DG25 | C03 §1-4 (202 code lines) |
| `bwDecoder_DC/sound` | `BerlekampWelch.decoder`, `decoder_eq_some`, `hammingDist_le_of_decoder_eq_some`, `not_exists_of_decoder_eq_none` | C07 §4 (97) |
| `seedProb ↔ Pr` | (VCVio `Pr`) | stays in ProbBridge/I00 (shared) |

### 4.4 Which Zook files shrink or disappear

| File (code lines now) | After | Why |
|---|---:|---|
| C00 (229) | ~80 | §3-5 and §7 have no consumer (delete or move to the layout library, W08). §1-2 and §6 stay as RS-instance data |
| C01 (153) | ~95 | INJ (§2) and the RS identification stay as instance facts and feed `rsFam_isRS`. The 46-line char-3 control moves to a check file (still charged) |
| C02 (140) | ~20 | generic §1-3 → library; §4 → `uniqueDec_of_isRS` + per-level glue |
| C03 (255) | ~35 | §1-4 → `ca_of_isRS`; keep `le_caCount` and per-level/aux/RSParams glue |
| C04 (149) | ~25 | query laws → library sampling; keep frozen-target assembly |
| C05 (197) | ~175 | protocol inclusions stay; helpers `enc_sub`, `encInter_lin`, `close_of_rows` → `CodeView.enc` linearity/agree |
| C06 (252) | ~235 | protocol leaf bounds stay; `prob_mono`, `prob_of_never` deleted (§5) |
| C07 (315) | ~45 | §1, §3, §4 → library; §2 `novelCoeffs` → NovelBasis; keep the RS slot |
| C08 (117) | ~90 | generic part → `padSurj_readShiftLaw`; RS PAD proofs stay |
| C09 (102) | ~85 | `blinderLin`, `foldEnc` → `encI` linearity; layout pairing stays (ticket L03) |
| IR §4 (74) | 74 | frozen definitions kept; intermediate Props could become abbreviations of the view |

### 4.5 Generic code operations the library should provide

| Operation | Today | Library form |
|---|---|---|
| **Encoded fold** | `IOPKnowledge.EncodedFold.Code`/`count` (ZL/IOPKnowledge/EncodedFold.lean:11, :23); instantiated in W/C06.lean:87-113 with C05 `foldClose`/`foldFar` + U + CA | add a `CodeView` instance constructor: `EncodedFold.ofView (C) (U) (CA) : EncodedFold.Code …`, with the column-fold `foldCols` and the facts "fold of close is close" (C05:129) and "far ⇒ (lo, lo+hi) not jointly close" (C05:89) proved once for any view. A second code already exercises the record (RESUME) |
| **Switch** | C05:156-205 (`switchAfter_iff_pair`, `pair_kernel_split`, `switchIff`), C06:189 `switch_holds` | generic part: under `UniqueDec` of the next code, the decoded next oracle determines the switch claim, and a far next oracle makes it false. The `msgCell`/LAY-DP pairing stays in Zook |
| **Pad restriction** | `Sampling.DistinctSurjective`, `realizeReads`, `range_reads`, `readShiftLaw`, `batchSurjective` (ZL/LinearCodes/CodeSampling.lean:18-92) + C08 wrappers | `CodeView.PadSurj` as above; the multi-column `batchRow` instance is already generic |
| **Sampling laws** | C04: `prob_forall_mem` (queryLaw), `prob_zeta_eq` (zetaLaw), `prob_pass_two`, `prob_affine_eq_inv`, `termCoord` (W/C04.lean:145-246) | a `QuerySampling` module: with-replacement tuples on any `Fintype`; `Pr[∀ i, Q i ∈ D] = (|D|/n)^t`; one random linear check `Pr[a + Σ ζ_i r(Q_i) = 0]`; shared-tuple joint pass. Proofs reuse `Uniform.seedProb_comp_masked_surjective` (ZL/LinearCodes/Uniform.lean:65) |
| **Interleaving** | rows-as-symbols everywhere | `encI`, `uniqueDec_iff_interleaved`, `ca`-width invariance (via ArkLib `mcaError_interleaved_eq` or DG25 Thm 3.1), `minDist_interleavedCodeSet` re-export. **Not** z-lean InterleavedDistance |
| **Decoders** | C07 §3 generic DC facts | `CodeView.DC`, `decAll`, agreement with `decSpec`; `bwDecoder` in the bridge |

### 4.6 Estimates (all estimated; counted in code lines)

| Quantity | Estimate | Basis |
|---|---:|---|
| **Moved** from Zook into the generic library | **≈520-560** | generic code facts ≈260 (C02 §1-3 79, C03 Agree ≈25, C05 §0 19, C07 §3 88, C08 generic ≈20, C09 Code 17, C00 `encL` 20); ArkLib bridges generalised ≈200 (C02 §4 ≈35, C03 §1-4 ≈160); sampling ≈125 (C04); BW generic part. Novel-basis-specific lines (C01 §1, C00 §6, C07 §2, C08 RS) are **not** counted as moved: by the RESUME rule they stay charged to Zook even if hosted in z-lean |
| Library code **added** for those | ≈450-550 | generalisation roughly cancels deduplication; plus `code_eq_fromColGenMat` and `IsRS` (~20) |
| **Zook dead code deleted** (no consumer) | ≈150 | C00 §3-5 + §7 ≈140 (encL counted above), C02 `u_of_rs` 13, C07 empty §6 |
| **Zook duplicates deleted** (§5) | ≈60-80 | prob helpers, Hamming transports, `mem_projected_iff`, `close_one_iff`, `colDist_le_of_close`, linearity re-proofs |
| **Adapter overhead** that remains | ≈60-90 in Zook; ≈60 in the bridge | Zook: `toView`, four `_iff` lemmas, per-level/aux/RSParams glue for U/CA/PAD/DC. Bridge: the relative-radius and ENNReal→ℚ conversions, done once (≈110 today in C03 §1/§4; ≈60 after generalising; ≈20 on the DG25 route) |
| **Net Zook change** in C00-C09 (1,909 code lines) | **−750 to −900** | the three rows above, minus the remaining overhead |
| **z-lean retire-able** (unused or ArkLib-duplicating) | **≈6,530 code (≈10,300 physical)**; ≈6,900 if Algebraic/* goes with MCA | §3.1 |

**Not established by this study**, and so not counted:

- the DG25-route saving (−60-80 more in C03, estimate);
- any change to IR (frozen).

None of this was compiled.

---

## 5. Zook-local lemmas that duplicate ArkLib, Mathlib or z-lean (deletable or one-line replacements)

### 5.1 Verbatim or near-verbatim duplicates

| Zook declaration | Duplicate of | Action |
|---|---|---|
| `C06.prob_mono` (W/C06.lean:59) | `IOPKnowledge.Conditioning.prob_mono` (ZL/IOPKnowledge/Conditioning.lean:39). The body is identical. Already re-exported by `W/S02.lean:104` and used directly in `W/FoldProtocol.lean:75` | delete; use at C06:206, :312, :327 |
| `C06.prob_of_never` (W/C06.lean:68) | `IOPKnowledge.ProbBridge.prob_eq_zero_iff` (ZL/IOPKnowledge/ProbBridge.lean:34; I00 re-export) | inline `(prob_eq_zero_iff _).mpr` |
| `C03.mem_projected_iff` (W/C03.lean:123) | ArkLib `mem_projectedCodeSubmod_iff` (AL/Basic/LinearCode.lean:328) + `projectedCode` (:316) | replace (≈10 lines → 1-2) |
| `C02.hammingDist_col_le` (W/C02.lean:57) | Mathlib `hammingDist_comp_le_hammingDist (fun _ r => r c)` (ML/InformationTheory/Hamming.lean:116), after `disagreeRows_eq_hammingDist` | replace |
| `C07.colDist_le_of_close` (W/C07.lean:215) | the same fact as `C02.hammingDist_col_le` (internal duplicate), hence the same Mathlib lemma | replace |
| `C02.disagreeRows_comm`, `C02.disagreeRows_triangle` (W/C02.lean:47, :51) | Mathlib `hammingDist_comm` (Hamming.lean:55), `hammingDist_triangle` (:59) via C02:40 | inline at the 2 use sites |
| `C07.close_one_iff` (W/C07.lean:255) | ArkLib `hammingDist_fin_one` (AL/InterleavedCode.lean:559) + C07:201 `colDist_eq_hammingDist` | replace |
| `C05.enc_sub`, `C05.encInter_lin` (W/C05.lean:71, :76); `C09.blinderLin_holds`, `foldEnc_holds` (W/C09.lean:88, :93) | `map_sub`/`map_add`/`map_smul` of `C00.encL`/`encInterL` (W/C00.lean:109, :120), which no one uses | keep one linear map (library `CodeView.enc`); derive these by `simp [map_*]` |
| `C03.agreeSet`, `card_agreeSet_add`, `le_card_agreeSet_add` (W/C03.lean:82-108) | frozen `Bsm2.close_iff_agree` (IR:202). Same `card_filter_add_card_filter_not` proof for the `LevelCode` view instead of the `CodeFam` one | merge into `CodeView.close_iff_agree` (not deletable while `LevelCode` and `CodeFam` are separate types) |

### 5.2 Dead code (no consumer outside its own file; grep, measured)

- `C00.encL`, `encInterL`, `assemble*`, `colSplit`, `auxSplit`, `levelEncSplit`, `levelEncSplit_affine`, `auxEncSplit` (W/C00.lean:109-269), and `enc_rsFam_eq_transform(_zeroExtend)` (W/C00.lean:332-350): ≈140 code lines. The source/pad split could serve the future layout library (W08). Otherwise delete it.
- `C02.u_of_rs` (W/C02.lean:155, 13 lines). It is superseded by `level_u`/`aux_u`, which take the `u_of_inj_dist` route.
- `C07` §6 "Solver-swap adapter" (W/C07.lean:476-487) is an **empty section**. The module doc (C07:43-47, :60-62) advertises `SolverSpec`, `decoderWith`, `decoderWith_eq_some`, `bwDecColWith*`, none of which exist. Delete the section and fix the doc.

### 5.3 Candidates that depend on a design choice

- `C07.triCoeffs`, `triCoeffs_sum`, `sum_triCoeffs` (W/C07.lean:79-161, 79 lines). These can be replaced by the `Basis.repr` of Mathlib `Polynomial.Sequence` (imported by ZL/LinearCodes/NovelBasisRank.lean:2) or by z-lean `exists_prefix_coefficients` (NovelBasisRank.lean:52). C07 chose an explicit recursion ("no `Classical.choose`", C07:27-30), but the decoder is noncomputable anyway (C07:32-41). Either delete it in favour of `repr`, or move it to the library as the generic triangular read-back (§4.2).
- `C04.card_queryTuple` (W/C04.lean:141) is `simp [QueryTuple]`. Keep it as a simp lemma in the library sampling module.

### 5.4 Duplicates on the library side (z-lean vs Mathlib/ArkLib)

These are retire candidates, not Zook deletions:

- z-lean `hammingDistance`/`hammingWeight` and about 20 lemmas (ZL/LinearCodes/Algebraic/Agreement.lean:33, Code.lean:39-171) duplicate Mathlib `hammingDist`/`hammingNorm` (ML/InformationTheory/Hamming.lean:41, :138).
- z-lean `reedSolomonSubmodule` (+`_minDist`, `_isMDS`) duplicates ArkLib `ReedSolomon.code`, `minDist_of_le`, `isMDS_code`.
- z-lean `InterleavedDistance.{distance, minimum_distance, unique_decoding}` duplicates Mathlib `hammingDist` + ArkLib `minDist_interleavedCodeSet`, and has no consumer.
- z-lean MCA `Generator`, `ZeroEvading`, `MutualCorrelatedAgreement`, `Generator.IsMDS`, `MaximalDomain`, `Tensor`, `MCA_unique_decoding_bound` duplicate ArkLib `Generator`, `IsZeroEvadingGenerator`, `IsMCA`/`mcaError`, `IsMDSGenerator`, `IsMaxCADomain`, `TensorGenerator`, `isMCAGenerator_of_isMDSGenerator` (§3.2).
- There are three novel-basis developments: z-lean NovelBasis*, CompPoly AdditiveNTT `NovelPolynomialBasis`, and ArkLib Binius (which imports CompPoly). Consolidating them is out of scope here. It should be decided before any novel-basis code moves into a "public-good" library.
