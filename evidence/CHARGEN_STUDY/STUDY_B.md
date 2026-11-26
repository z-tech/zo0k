# STUDY_B: list decoding as a proved regime next to unique decoding (level 0 included)

Study only, 2026-11-23. Written under `evidence/CHARGEN_STUDY/` only. No SPEC, Lean (`Bizook/**`), `Review/`,
`Bizook/Scaffold/tasks.json`, or LD_STUDY file was edited. "bizook" is the protocol; `bizook3` is only the old crate name.
`STUDY_A.md` did not exist when this was written; nothing here depends on it.

**Labels** (every statement carries one).
- **[Lean]** proved in a Lean file of this repo or of a pinned dependency. Axioms were audited only where a file is named.
- **[scratch]** computed by a script in `study_b_scratch/` (a patched copy of the LD_STUDY generator). A computation, not a proof.
- **[paper]** stated and proved on paper in a source I read this session (file:line).
- **[derived]** my own argument, read nowhere and checked by nobody. Includes every Lean-statement change I describe.
- **[LD_STUDY]** read in the LD_STUDY files; I did not re-read the underlying paper.
- **[conj]** conjecture or unproved.

---

## 0. Summary (under 400 words)

**Level 0 can be list-decoded under the Review contract, with no rewinding and no challenge-dependent selection [derived].**
The contract's extractor sees `(x, Π)`; it cannot see challenges (`Review/IOPContract.lean:179-199`). Take
`E_L(x,Π)` = the message part of the first (fixed order) element of the list of `W1` that satisfies `R`, else today's FAIL
value. Keep `nativeState` (`TargetsRev2.lean:112-117`) with `R x (D x Π₁)` read classically. Make every claim that mentions
the decoded `W1` existential over the list; each front-end and stage-0 fold term gains a factor `|Λ(W1)|`. `empty` is
untouched. `W1` needs no out-of-domain (OOD) step, because nothing is switched into it; LD_STUDY charges one
(conservative). The price is outside the contract: E00 FC-9(iii) ("no lists, no `R`", `E00.md:406`) and `I04.access`
(extractor independent of `x`) must be relaxed.

**OOD hiding is characteristic-free [paper].** Zook Lemmas 9.1, 9.3, 9.8 and Thm 9.6's ZK clause carry no characteristic
hypothesis (`zook…extract.txt:2903-3182`). One uniform translation cell per OOD sample in `W2` hides the answer in any
characteristic [derived].

**Proved bounds [Lean]** (ArkLib `51a35e41`, standard axioms): Johnson-range affine-line MCA for RS over any finite field and
injective domain (`CapacityBounds.lean:192`), interleaving factor 1, pairwise-Johnson list sizes, OOD collision
(`OutOfDomSmpl.out_of_dom_smpl_2`). Beyond Johnson over binary fields: not proved, and counterexamples exist [LD_STUDY].

**The decisive number [scratch].** With challenges in GF(2^128), list-decoding level 0 meets 2^-100 (both ledgers) only for
`N ≤ 2^17` (2^16: proof ×0.75, cost ×1.07; 2^17: ×0.78, ×1.02); at 2^18 it is no gain, and at 2^19–2^24 infeasible.
So a paper whose primary regime is list decoding at every level cannot stay at GF(2^128) challenges. With GF(2^128)
symbols and GF(2^256) challenges: proof ×0.57–0.65 against unique decoding at the same rates (2^16–2^26), cost ×0.98–1.01,
but level-0 list bounds reach 2·10^5 (2^20) to 7·10^7 (2^26). Capping lists at 4096 leaves proof ×0.91–0.94 (against the SPEC-rule control). That layout changes
the statement and its masks (open).

**One Lean development [derived].** Put `L`, `tOod` and the MCA counts in the shape; unique decoding is `L = 1, tOod = 0`.
`CodeHyps` already takes a count function `ca`.

**Cards [derived, estimates].** Today 80 integrated. Unique + list: 34–43 reopened, 8–12 new. Char-generic alone: 25–45
reopened, 6–12 new. Both in one gate: 45–62 reopened, 14–22 new.

Unresolved questions are in §10.

---

## 1. Sources and runs

Read this session: `Review/IOPContract.lean` (all); `Bizook/Capstone/{InterfacesRev2,TargetsRev2}.lean` (excerpts);
`Work/{C03,I04}.lean` (headers); `evidence/G03/SPEC.md` §7.3, §8.2; `evidence/LD_STUDY/{RESULT,SOURCES,BRIEF}.md`,
`gaps/L3_COMPOSED_GAPS.md`, `sourcecheck/*`, `ld_study.py`; Zook Feb 25 text
(`evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt`, lines cited); `evidence/G02/PLAN.md:385-402`;
`evidence/E00/E00.md:406`; ArkLib at the pin (`.lake/packages/Arklib`, rev `51a35e41`, `lake-manifest.json`) and z-lean
(`.lake/packages/sumcheck`); `evidence/PACKING_STUDY/STUDY.md`; `rust/zook/{DESIGN,README}.md`, `rust/README.md`,
`Zook/HANDOFF.txt`; `evidence/H02/CLOSURE.md`; `Bizook/Scaffold/tasks.json`.

Not re-read (taken from LD_STUDY, label [LD_STUDY]): BCIKS20, BCHKS25, BCGM25, ECCC TR26-237, better.codes. Not obtained:
Zook's Nov 16 2026 revision; [Hab25]; [DKT26]. Zook line numbers refer to the Feb 25 extract.

**Runs [scratch].** `study_b_scratch/ld_study_copy.py` is `evidence/LD_STUDY/ld_study.py` (sha256
`c79fa45d…207d6`) plus one switch `NOOODW1` (no OOD for `W1`, §3). Three lines differ (`diff` clean otherwise). `run_ld.py`,
`cap.py`, `terms.py`, `same_rate.py` call it; outputs are in `study_b_scratch/out/`. With the switch off the copy is the
LD_STUDY generator. Sanity check: its baseline U at 2^20 prints reads 7,678, bytes 451,616, λ_q 102, error 2^-100.618, as in
LD_STUDY `RESULT.md` §3 and SPEC v3.4 §13.1. All profile numbers below use LD_STUDY's model: error ≤ 2^-100 summed over
rounds; the ledger "cu" is SPEC's column-union ledger, "f1" is interleaving factor 1; proof bytes and the whole-prover cost
proxy as defined in `LD_STUDY/INPUTS.md`. They are estimates.

---

## 2. Extractor and state function with lists at level 0

### 2.1 What the contract requires [Lean]

`IOP.KnowledgeSound` (`IOPContract.lean:179-199`): there exist coins `C`, an extractor
`E : Stmt → Seq Π(rounds) → C → Wit` and a `StateFunction`, such that for every `x`, round `n+1` and prover,
`Pr[(x, E(x,Π)) ∉ R ∧ afterVerifier(n+1) = 1 | afterProver(n) = 0] ≤ κ_{n+1}(x)`.
- `E` sees all proof strings and `x`, never the verifier challenges `ρ`.
- `E` may use coins, but the coins sit inside the probability space. A random choice from a list of size `L` succeeds with
  probability `1/L`, so randomness cannot help; selection must be deterministic.
- `E` has no efficiency requirement in the contract.

`StateFunction` (`:154-169`): `empty : afterVerifier x 0 _ _ = false`; `proverMoves : afterVerifier x i = false →
afterProver x i (pf.snoc s) = false` for `i < rounds`; `full : afterVerifier x rounds = false → decision = false`.
- `empty` and `proverMoves` at `i = 0` force `afterProver x 0 (Π₁) = false` for **every** `Π₁`. The state cannot become 1 on
  the prover's first message. The first verifier challenge pays for all of the first claim: Zook's polarity (state 1 on a
  valid initial witness, `extract.txt:1511-1520`) is not available here [derived from the structure].
- The repo's `nativeState` (`TargetsRev2.lean:112-117`, [Lean]) sets `afterProver x 0 := false` and, for `i ≥ 1`,
  `afterVerifier x i pf ρ := firstValid R D x pf || badBefore bad x i pf ρ`, with `firstValid := R x (D x (pf 0))`
  (`:102`). `TerminalLaw` (`:106`): accept ⇒ `R x (D x Π₁) ∨ ∃ j, bad_j`.

### 2.2 What `E_B` becomes [derived]

Today: `E_B` unique-decodes `W1` column by column and returns `wpart` (`SPEC.md:653-671`; Lean `I04.agree`,
`TargetsRev2.lean:1779-1795`: `EB = (decSpec … (firstWord …)).elim 0 wpart`, with `decSpec` returning `some v` only for a
unique close `v`, `InterfacesRev2.lean:222`).

List version. Let `Λ := {V : Close^{m0}_{δ0}(Enc V, Π₁)}` (the interleaved ball at radius `δ0`, past the unique radius).
```
E_L(x, Π, ()) :=  wpart(V*)   where V* is the first element of Λ (fixed total order) with R x (wpart V*)
                  else: wpart(V) if Λ = {V};  0 otherwise            // identical to E_B whenever Λ has at most one element
```
Choose `D x Π₁ := E_L`; then `R x (D x Π₁)` holds iff some element of `Λ` yields a satisfying witness.
- **Rewinding-free, straight-line, deterministic, challenge-free.** It reads `Π₁` and `x` only.
- **Why no list-element selection by challenges is needed.** The back-end claims are already existential:
  `∃ v, Close … ∧ PS(v) = run` (`SPEC.md:700-715`; Lean `DClaim` etc., LD_STUDY `gaps` A1 [V]). The state function never
  has to pick a list element. The extractor picks one by the relation. This answers `G02/PLAN.md:395` for level 0.
- **Why it is sound** [derived]. Condition on `afterProver = 0`, i.e. no element of `Λ` is valid. Replace each claim that
  names the decoded `W1` by its existential form over `Λ`:
  - `C_1 := ∃V∈Λ, res̃_{wpart V}(τ) = 0`;
  - `C_2 …C_η` likewise (`D2` stays decoded, §2.4);
  - `D_{0,0} := C_η`;
  - `D_{0,j} := ∃v Close(·, O_0^{(j)}) ∧ PS_{0,j}(v) = run` (already existential).
  Every `V∈Λ` has an invalid `wpart`, so each has a nonzero residual polynomial. Then `bad_0 = C_1` has probability
  `≤ |Λ|·ℓ/|F|`, and each later front-end transition `¬C_j ∧ C_{j+1}` has probability `≤ |Λ|·deg/|F|`, by a union bound over
  `Λ`. Stage-0 folds charge `e^mca + root_deg·|Λ_{m0/2^j}|·|Λ(W2)|/|F|`, as `gaps` A4 does for later levels
  (`gaps` A4 bound is [U] there too). `empty`, `proverMoves` and `full` are `nativeState`'s generic proofs, unchanged;
  `TerminalLaw` is the chain argument `terminalLaw_of_chain` (`SPEC.md:733`), unchanged in form.
- **Empty list.** `Λ = ∅` makes `C_1 … C_η`, `D_{0,0}` false. `W1` is then far, charged at the first fold by MCA
  (`C05.foldFar` has no hypothesis).
- **No OOD for `W1`.** OOD is used where an oracle is the destination of a switch (Zook Lemma 9.9 items 2–3, Thm 10.2 has
  `ε_ood,i` only for `i ∈ [n-1]`, `extract.txt:3665-3715`). Nothing is switched into `W1`; the front-end claims range over
  the whole list. [derived; reading of Thm 10.2.] LD_STUDY charges an OOD for `W1` when `reg0 = LD`
  (`ld_study.py:385-386`, cells `ood0`): that is conservative by 16 cells and under 0.002 bits (§5.4).

### 2.3 What changes in the Lean targets [derived]

- `I04.agree` (`TargetsRev2.lean:1779`): premises `C07.DC` and `U` of level 0 become a list-decoder specification; its
  conclusion is the `E_L` equation above. In the unique regime it reduces to today's statement.
- `I04.access` (`:1790`) says the output depends only on `Π₁`, for all `x, x'`. `E_L` depends on `x` (through `R`), so
  `access` becomes "depends only on `(x, Π₁)`". Nothing in the contract needs `x`-independence (`E` takes `x`).
- `EB` is built from a computable `ColDecoder` through `firstMessageExtractor` (`:295`). `E_L` is a `noncomputable def`
  using `Classical.choose`. Today's `E_B` is already a noncomputable Lean definition: efficiency is paper-only
  (`evidence/H02/CLOSURE.md` item 2).
- **Efficiency on paper** [derived]: `E_L` costs one list decoding of `W1` (Guruswami–Sudan type; I found no decoder in
  ArkLib that I used) plus `|Λ|` evaluations of `R` at `O(N)` each. It violates E00 FC-9(iii) as worded ("No search over
  `F^q`, lists, challenge spaces or `R`; `Classical.choose` only in the analysis `dec`", `E00.md:406`). It still meets
  FC-9(iv) (straight-line, deterministic). The worst-case cost is governed by `|Λ|`: §5.3 shows pairwise-Johnson bounds up
  to 2·10^5 at 2^20 in the wide-field layout.
- `R00` (claim family), `S03/S04/S05/S06`, `C05/C06`, `R02/R06/R07/S02` change premises; see §7.

### 2.4 Alternatives considered

- **Keep `W2` unique** (as `gaps` D2 recommends [U]): fold, switch and γ bounds then carry factor 1 for `W2`. List-decoding
  `W2` too adds its own OOD step and private cells; LD_STUDY's ledger charges `|Λ(W2)|` anyway. §5 uses `W2` unique.
- **Unique-decoding `E` at a smaller radius with a bad event for the gap** (the L3 hybrid): not available if level 0 is
  list-decoded: a `W1` between the unique and list radii would have no extractor value.
- **Randomized or "best agreement" selection:** unsound, as above.

---

## 3. OOD step and hiding in every characteristic

**Soundness side.**
- Collision bound. Zook Lemma 9.1 [paper, `extract.txt:2903-2922`]: for an F-additive code with zero-knowledge encoding and a
  zero-evader of error `ε_zero`, `Pr[∃u≠v∈Λ(C,f,δ): ze(ρ)·u = ze(ρ)·v] ≤ |Λ|²/2 · ε_zero`.
- Machine-checked instance. ArkLib `OutOfDomSmpl.out_of_dom_smpl_1/2` [Lean, `Stir/OutOfDomSmpl.lean:152, 250`; audited
  standard axioms in `LD_STUDY/sourcecheck/AxiomAudit.out`]:
  `Pr_{r∈(F∖φ(ι))^s}[∃u≠u'∈Λ: u(r_i)=u'(r_i) ∀i] ≤ (l²/2)·(degree/(|F|−|ι|))^s` for a single RS word,
  given `IsListDecodable`. Hypotheses: any finite field, injective domain. For interleaved `W` this needs a bridge: distinct
  tuples differ in some column [derived]. The code is Bizook's novel-basis code, identified with the imported RS code by `C01`.
- Where the step sits [`gaps` A3, [U]]: OOD on each destination oracle `O_{s+1}`, measured on the level vector `v'`
  (body and carried cells), not on fresh pads (Zook's "message part, not the randomness part").
  Switch bound `(A/n)^t(1−1/|F|) + 1/|F| + (L−1)/|F|`. At `L = 1` this is today's `C06.switch` bound
  (`TargetsRev2.lean:872-881`) [derived].

**Privacy side.** Zook Def. 9.2, Lemma 9.3 [paper, `extract.txt:2927-2999`; read in full]: for `r ≥ t` extra uniform cells,
`ze'(ρ,M) := [ze(ρ), M]` with `M` a uniform `t×r` matrix of full column span is `(r,0)`-private: `y = t_ρ + M r` is
uniform because `r ↦ M r` is onto `F^t`; the zero-evader error becomes `max{ε_zero, 1/(|F|^t−1)}`. The proof uses spanning
matrices, bijections `M ↦ MR`, `M ↦ LM` and counting; no division by 2, no characteristic hypothesis. Same for Def. 9.2,
Lemma 9.8 and Thm 9.6's ZK clause (`:3178-3182`) [paper]. The characteristic condition in this paper sits only at the
sumcheck mask (Lemma 2.11 `:824`, 6.4 `:2187/2237`, Thm 9.10 `:3590`, 10.2 `:3775`), which Bizook replaces with its sum-zero
fold masks (SM1–SM3). This confirms `G02/PLAN.md` §2.2 and `gaps` C1.

For Bizook [derived]:
- One OOD sample per switch: add one uniform cell `r_s` to the message of `W2` and let `y_s = ze(z_s)·v'_{s+1} + r_s`. This is
  a one-time-pad translation, hence perfect in every characteristic. `W2` hides its rows at `S2` by its own pads `p2`, as now.
  Because `W2` is unique-decoded, two list elements share `r_s`, so only Lemma 9.3's case `r = 0` is needed.
- Several samples per switch (`t_ood ≥ 2`): use the matrix `M` of Lemma 9.3 (or `[I | 0]`).
- `privacy budget = 0` is kept. The SPEC lists OOD values as a known leak today (`SPEC.md:872-880`): they must become a new
  block of the core uniform vector `Y` with its own coin block, and the simulator samples `y_s` uniformly. This is the
  adaptable item `gaps` C2–C5.
- Level 0: no OOD, hence nothing new to hide for `W1`. The packed front end of PACKING_STUDY is unaffected.
- Pad counts at list levels shrink (`κ_s := t_s`).
- **Open** (`gaps` C3c) [U]: reusing the level pads `p_{s+1}` for OOD privacy; not needed with the `W2` cell.

---

## 4. Proximity gaps and list decoding: what is a theorem

**A. Proved in Lean at the pin** (ArkLib `51a35e41`, Lean v4.35.0; `LD_STUDY/sourcecheck/AxiomAudit.out` prints only
`propext, Classical.choice, Quot.sound` for each):

| statement | name (file:line) | hypotheses | use here |
|---|---|---|---|
| affine-line MCA, RS, strictly below Johnson, with an exception count linear in `n` | `CodingTheory.rs_mcaError_le_johnsonExceptionCount` (`ProximityGap/CapacityBounds.lean:192`) | any finite field, any `domain : ι ↪ F`, `1<k<n`, `η>0` | fold bound of list levels |
| printed [BCHKS25 Thm 4.6] line bound | `rs_mcaError_le_in_johnson_range` (`:235`) | RS, `δ<1−√((k−1)/n)` | weaker (2^4–2^20, LD_STUDY); not enough at 2^20, 2^24 |
| interleaving costs factor 1 on the line | `ProximityGap.mcaError_interleaved_eq` (`Errors.lean:1063`) | `0<t` | width reduction |
| MCA, relUDR | `rs_mcaError_le_of_le_relUDR` (`BCIKS20/EpsCa.lean:179`) | `0<δ≤relUDR` | today's `C03` |
| CA, full Johnson range (BCIKS20 Thm 1.4) | `RS_correlatedAgreement_affineLines` (`BCIKS20/AffineLines/Main.lean:40`) | RS | `n²`-type; correlated agreement only |
| pairwise-Johnson list size, any alphabet | `Code.finset_card_le_pairwiseJohnson` (`JohnsonBound/Pairwise.lean:43`); `ReedSolomon.code_isListDecodable_pairwiseJohnson`, `Interleaved.interleavedCodeSet_isListDecodable` (`ReedSolomon/Interleaved.lean:211`) | `n·D < A²` | `L_s`; interleaved padded codes need a bridge to `Close` |
| OOD collision | `OutOfDomSmpl.out_of_dom_smpl_1/2` | list-decodable RS | §3 |
| z-lean MCA via squared Johnson, `O((l+1)n²)` | `LinearCodes.rs_MCA_list_decoding_bound` (`MCA/RS/MCABound.lean:101`) | RS, Johnson | `n²` type; unused |

Bizook's `C03` already goes through ArkLib's `IsMCA` event (header `Work/C03.lean:25-30`: far pair + close line word ⇒ `IsMCA`,
then `mcaError_interleaved_eq`, then `rs_mcaError_le_of_le_relUDR`). The list producer swaps the last step for
`rs_mcaError_le_johnsonExceptionCount` and the radius bridge `relUDR` for Johnson [derived]. The current interface exposes only
plain CA (`LevelCode.CA`, `InterfacesRev2.lean:272-276`: `¬JointlyClose → #θ ≤ e`). The list-level fold needs the **mutual**
form: if a fold is close, each underlying `O_j` is close on the same set. A new `MCA w e` hypothesis is therefore needed
(`gaps` A4 [U]; the ArkLib event delivers it).

**B. Not machine-checked.**
- BCHKS25 Thm 1.3 (CA, relUDR to Johnson range): ArkLib calls it an external admit (`BCIKS20/EpsCa.lean:30-40`); its
  declaration is `CapacityBounds/UniqueDecoding.lean:109`. I did not examine whether it carries a `sorry`.
- Two solicited `sorry`s in ArkLib's baseline: `exists_rs_epsCa_large_near_capacity` (`CapacityBounds.lean:341`, a lower bound) and
  `rs_random_domain_lambda_le` (`ArkLib/scripts/axiom_baseline.json`). None of §A depends on them [LD_STUDY audit].
- Another `sorry` at `ListDecodability/Bounds/ReedSolomon.lean:729` ([AGL24] random-domain result); unrelated.

**C. Conjectures and negative results.**
- BCIKS20 Conjecture 8.4 (up to capacity): ArkLib states its Johnson theorem "does not assert" it
  (`BCIKS20/Curves.lean:648`). The Johnson-range theorems above are **not** capacity results.
- ArkLib documents lower bounds near capacity and at Johnson: `exists_rs_epsCa_large_at_johnson_radius` ([BCHKS25 Cor 1.7], char 2,
  `CapacityBounds/JohnsonLower.lean:870`), `rs_epsCa_eq_one_of_entropy_rate` ([CS25], `Entropy.lean:976`),
  `exists_rs_epsCa_large_near_capacity` ([KKH26], admitted).
- [LD_STUDY] (ECCC TR26-237): on binary additive domains beyond-Johnson proximity gaps fail; the proven range ends at the
  Johnson radius. The beyond-Johnson positive results need large characteristic. Hence every sweep in this study and in
  LD_STUDY stops strictly below Johnson.
- Folded RS up to capacity (`frs_mcaError_le`, ABF26) is proved but is a different code, not Bizook's RS.

**Statement for the paper** [derived]: the list-decoding regime is a *proved* regime for radii `δ < 1 − √ρ` (padded rate `ρ`).
"Up to capacity" is not claimed, and in char 2 additive-domain it is refuted beyond Johnson.

---

## 5. Error budget and query counts

All numbers [scratch], model of `LD_STUDY/INPUTS.md`: `p = 64`, `N = 2^k`, rate sweep `{1/2,1/4,1/8}` per group (level 0,
later levels, `W2`), `W2` unique, one OOD sample per list level, no OOD for `W1`. U is SPEC v3.4 (`SPEC.md` §13.1: 2^16 reads
5,637, bytes 336,016; 2^20 reads 7,678, bytes 451,616; 2^24 reads 9,757, bytes 582,160).

### 5.1 Level 0 listed, GF(2^128) challenges and symbols (`L0` runs, `out/noood_*_L0.txt`)

Best-proof point; ratios against U. Column-union ledger = SPEC's both-ledgers rule.

| N | cu ledger | f1 ledger |
|---|---|---|
| 2^16 | 36 points; proof ×0.749, cost ×1.070, reads 3,963 (U 5,637); level 0 n=2^14, t=130, L=4; level 1 t=63, L=11 | 69; proof ×0.643, cost ×1.547 |
| 2^17 | 12; proof ×0.776, cost ×1.021 (U 5,911 reads, 402,800 B) | 24; proof ×0.677, cost ×1.071 |
| 2^18 | 3; proof ×1.038, cost ×1.014 | 21; proof ×0.728, cost ×1.064 |
| 2^19 | **none** | 6; proof ×0.982 |
| 2^20 | **none** | 3; proof ×1.028, cost ×1.015 |
| 2^24 | **none** | **none** |

Reading: with 128-bit challenges, `E0/|F|` grows with the level-0 length; only the radius just past unique decoding survives
above `n0 ≈ 2^17`, and there list size 2 buys nothing. Variants (`L0s`: later levels list only when short; `L0u`: only level 0
list) are no better at 2^20 (`out/noood_20_f1_L0s.txt`: proof ×0.97, cost ×1.07). The hybrid L3 (unique level 0, list later,
`W2` unique) stays feasible: best proof ×0.78 (2^20) and ×0.83 (2^24) at cost ×1.59–1.63 (rates 1/8); best cost ×0.71 at
proof ×1.33. Level-0 rate 1/2 is available to unique decoding as well, so the ×0.7 cost belongs to the rate, not to the
regime (LD_STUDY `RESULT.md` §3, §9).

### 5.2 Wider challenge field: GF(2^128) symbols, GF(2^256) challenges (`E256` runs)

Level 0 and all later levels listed, `W2` unique. Same-rate unique control `U2x(8,8,8)` and SPEC-rule control `U2x(4,4,4)`
in the same layout.

| N | LD reads | UD(8,8,8) reads | LD bytes | UD(8,8,8) bytes | proof / cost vs same-rate UD | proof / cost vs SPEC-rule UD | largest list bound at level 0 |
|---|---|---|---|---|---|---|---|
| 2^16 | 2,814 | 4,747 | 227,072 | 347,392 | ×0.654 / ×1.011 | ×0.586 / ×1.384 | 5.6·10^4 |
| 2^20 | 3,703 | 6,630 | 292,448 | 484,192 | ×0.604 / ×1.008 | ×0.546 / ×1.442 | 2.1·10^5 |
| 2^24 | 4,649 | 8,442 | 368,576 | 629,600 | ×0.585 / ×0.991 | ×0.533 / ×1.466 | 4.9·10^6 |
| 2^25 | 4,779 | 8,837 | 401,376 | 702,208 | ×0.572 / ×0.987 | ×0.522 / ×1.470 | 7.3·10^6 |
| 2^26 | 4,995 | 9,252 | 414,656 | 729,440 | ×0.568 / ×0.983 | ×0.528 / ×1.475 | 7.4·10^7 |

(`out/same_rate.out`, `out/cap_*.txt`.) At 2^20 the 8,8,8 LD profile has levels `n = 2^19, 2^16, 2^12`, `t = 68, 51, 55`,
radii `δ = 0.646, 0.748, 0.723`, i.e. level 0 sits at the Johnson radius of rate 1/8 (`1−√(1/8) = 0.646`). Its dominant error
terms are switch 1 (2^-101.5), terminal (2^-101.8) and switch 0 (2^-102.0); folds are at 2^-180 (`out/terms.out`).
The unique control at the same rates has `δ = 0.437, 0.468, 0.453`, `t = 123, 113, 118`.

List-size caps. Restricting every level's list bound ≤ 4096 forces radii just above unique decoding (`L = 2`): ×0.91–0.94
proof, ×1.45–1.52 against the SPEC-rule control (`out/cap_*.txt`). Caps up to 2^20 cost nothing at 2^20–2^25.
The list bounds are *proved upper bounds* (pairwise Johnson, `Code.finset_card_le_pairwiseJohnson`); actual lists may be
smaller, but only these enter a proof.

Cost proxy: whole-prover bit-operation estimate of `LD_STUDY/INPUTS.md` C2, primary unit costs, one scenario; these ratios
are estimates. At the same rates, list decoding does not change prover cost; against the SPEC-rule control the ×1.4–1.5 is
rate 1/8 against 1/4. The GF(2^256) layout multiplies absolute cost against GF(2^128) (×2.6–2.7 in this model).

**What the 256-bit layout means for the statement** [LD_STUDY §8, derived]: challenges in `E = GF(2^256)`, symbols of `W1` in
`B = GF(2^128)`; masks and pads over `E` are stored as `[E:B]` cells of `W1`; the hidden linear claim has an `E`-valued
target against a `B`-valued `f1`. That re-derivation is **open** (LD_STUDY `gaps` list it for L2/U2). It would prove an R1CS
over `B`, not the GF(2^128)-challenge capstone. No matched unique-decoding protocol in that layout is specified either:
U2 is supported at the error-ledger level only.

### 5.3 What the numbers say about "list decoding primary"

- Over one field GF(2^128), there is no list-decoding level-0 profile at `N = 2^19…2^24` that meets 2^-100 [scratch].
- For the packed Flock comparison sizes in PACKING_STUDY (2^17 ML-DSA public key; 2^22–2^25 BLAKE3/SHA chains), only the
  wide-challenge layout has level-0 list profiles; at 2^17 over GF(2^128) there is one (proof ×0.78, cost ×1.02, cu).
- "Benchmark parameters from the best of either regime" is a per-size, per-layout selection:
  GF(2^128): `N ≤ 2^17` list at level 0 (modest gain); `N = 2^18…2^24` unique level 0 with list later (proof ×0.78–0.83
  at rate 1/8, or the rate-1/2 cost win that unique decoding also has); GF(2^256) challenges: list at every level.

### 5.4 Cost of the `W1`-OOD simplification

`ood` vs `noood` runs differ only in the 16 cells for `W1`'s OOD (zk 32→16 at 2^16) and ≤ 0.002 bit of error
(`out/ood_16_cu_L0.txt` vs `out/noood_16_cu_L0.txt`: error 2^-100.064 vs 2^-100.066, identical bytes). Neither changes a class.

---

## 6. One Lean development for both regimes

Facts [Lean]:
- `LevelShape` already carries `rad` and `t` per level (`InterfacesRev2.lean:79-89`); `Shape`, `Params` and the capstone are
  code-generic: `CodeHyps (cf) (sh) (ca : CACounts) (ca2)` requires `Inj ∧ U ∧ PAD ∧ CA(w, ca l w)` per level and `W2`
  (`TargetsRev2.lean:406-410`), as explicit premises of `H00`, discharged for RS by producers `RS.C01/C02/C03/C08`.
- The generic capstone is "code-generic only (layout/schedule fixed)" (`evidence/H02/CLOSURE.md` item 4).
- `C06.fold`, `C06.switch`, `C06.gamma` state the leaf bounds with `U` as hypothesis (`:859-889`).

**Option A: regime numbers inside the shape (recommended) [derived].**
- `LevelShape` gains `L : ℕ` (list bound at the chosen radius, per width) and `tOod : ℕ`. Unique decoding is `L = 1,
  tOod = 0`. No inductive tag is needed; mixed shapes (level 0 listed, `W2` unique) are just numbers.
- `CodeHyps` becomes `RegimeHyps`: `Inj`, `PAD`, `List w (L)` (at most `L` interleaved codewords in any ball of radius
  `rad`) and `MCA w (ca l w)`. `U` implies `List 1`; the relUDR producer gives `MCA` through ArkLib
  `rs_mcaError_le_of_le_relUDR` exactly as `C03` does now; the Johnson producer uses `rs_mcaError_le_johnsonExceptionCount`
  and the pairwise-Johnson list bound.
- `schedule`/`length_schedule` get `+ 2·#{levels with tOod>0}` rounds (OOD challenge, OOD answer) or one merged round
  (`gaps` A9); for `tOod = 0` everywhere it equals today's `ℓ+5+Σμ+S`.
- Leaf statements are stated with `L` and `MCA`: switch bound `(A/n)^t(1−1/q) + 1/q + (L−1)/q`, fold `ca + root_deg·L·L₂`, γ
  `… + L₂`; at `L = L₂ = 1` they reduce to today's.
- Extractor: `E_L` of §2.2 with `E_L = E_B` when every list is a singleton (`I04.agree` for `L = 1`).
- The existing headline (`H04.corollary_bizookModel128`, H02 item 5) is re-derived as a corollary at `L ≡ 1, tOod ≡ 0` by `simp`
  on the new ledger. The unique-decoding profiles (nine sizes) stay literally the same shapes.
- Risk: every changed integrated card has a frozen check (`evidence/<ID>/FrozenCheck.lean`), and anonymous-constructor `Shape`
  literals in `TargetsProfiles.lean` break when fields are added (named-field literals with defaults do not). The H02
  audits need a delta.

**Option B: two instantiations of a regime-generic assembly [derived].**
- Define `structure Regime` bundling the hypotheses, schedule extension, extractor, and error terms; instance `UD` wraps the
  existing proved cards untouched; instance `LD` is new. Generic assembly (`I05`, `I07`, `S01`, `H00`) quantifies over `Regime`.
- Keeps the audited unique closure frozen, but the P/M/S/V layers (about 28 cards) exist twice, and a mixed shape (level 0
  listed, `W2` unique) needs the per-level mixture anyway, which pushes back to option A.

**Recommendation** [derived]: A, if both regimes are to be co-equal theorems in the paper; B only if the audited unique
closure must not be touched. Counts in §7.

---

## 7. Card counts

Unit: a "card" is a task of `Bizook/Scaffold/tasks.json`. Today: 84 tasks, 80 integrated, 4 open (E01–E04, efficiency only);
`Bizook/Capstone/Work` has 69 files, 30,890 lines. "Reopened" = statement or proof changes, "new" = a card with a new
statement. All figures are [derived] estimates; layer grouping follows `PACKING_STUDY/STUDY.md` §4.

### 7.1 List decoding (char 2, GF(2^128) statement; level 0 listed)

| layer | cards | changed, low–high | reason |
|---|---|---|---|
| code, decoding, pads | C00–C09, F04 (11) | 6 | C02 (regime facts), C03 (MCA producer), C05, C06 (leaf bounds), C07 (decoder to list spec), F04 (radius conditions); C00, C01, C04, C08, C09 as-is |
| generic probability, simulation | I00, I01, M00, M06, V00 | 0 | |
| char-2 masks, rounds, aggregation | M01, R05, R08 | 0 | masks unchanged (`gaps` D1) |
| relation | F02, F03, F05, F07, R01, R09 | 0–1 | `wpart` per list element |
| front-end security | R02, R03, R04, R06, R07, S02 | 2–4 | union over `Λ(W1)`; wrappers (new) around per-witness lemmas |
| protocol objects | P00–P05 | 5–6 | coins (OOD cells), schedule, verifier OOD form, honest answers, model |
| privacy assembly | M02–M05, M07, M08 | 5–6 | new `Y` block, coin block, simulator |
| soundness assembly | R00, I02–I07, S00, S01, S03–S06 | 8–11 | R00 claim family, I02/I03 schedule, I04 extractor, S03–S06 |
| ledger, profiles, capstone | V01–V04All, H00, H04, H04All | 8–9 | new ledger rows, queries incl. OOD, profiles |
| **reopened** | | **34–43** | lines touched about 17–22k of 30.9k |

New cards (8–12): MCA predicate and RS Johnson producer; interleaved list-size bridge; OOD collision instance;
SW-OOD leaf; fold-list leaf; γ-list leaf; list extractor and its state (`E_L`); front-end union-over-list wrappers;
OOD private-cell privacy/simulator block; regime shape and schedule lemma; LD profile numerics; unique-regime
recovery corollary. About 3–6k new lines. Relative to the L3 hybrid in `LD_STUDY/gaps` (about nine leaf statements, plus schedule,
coin, ledger, observation, profile layers), level-0 listing adds about 4–7 cards: the extractor, the front-end union
wrappers, `R00` level-0 claims.

### 7.2 The table

| scenario | reopened | new | total touched | basis |
|---|---|---|---|---|
| unique decoding only (today) | 0 | 0 | 0 | 80 integrated, 4 open efficiency cards |
| + characteristic-generic | 25–45 | 6–12 | 31–57 | **provisional, STUDY_A absent.** 73 Lean files mention `CharP F 2` (112 uses in `TargetsRev2.lean`); the char-2 specifics are the novel-basis code layer (C00–C02, C08, F04), field (F00), the char-2 masks and rounds (M01, R05, R08, SM1), and every capstone binder; Zook's mask replaces SM1 for char ≠ 2 (new math) |
| + list decoding | 34–43 | 8–12 | 42–55 | §7.1 |
| + both, one gate (regime and characteristic designed together) | 45–62 | 14–22 | 59–84 | assembly layers (P, M, S, V, H: about 28 cards) are reopened once; overlap of the two sets about 50–70% of the smaller |
| + both, sequential | 59–88 | 14–24 | 73–112 | the assembly layers are reopened twice |

Each increment also needs one G03-style gate (SPEC plus independent review), as PACKING_STUDY assumed for packing
(about 50–55 cards and a gate for the packed front end; not added here).
Option B (§6) trades reopening for duplication: about 0 reopened but 36–40 new cards for the list stack alone.

---

## 8. Interaction with packing (PACKING_STUDY)

[PACKING_STUDY §0, [S]/[D] there] The packed front end ends in a K-linear claim on the committed oracle; back end unchanged; the
extractor is "decode `W1` → packed `P` → unpack", with Booleanity automatic (K08).
- **Extractor** [derived]: `E_L` selects the first list element whose unpacked bit vector satisfies the Boolean R1CS. Every
  list element unpacks to a Boolean vector (trace-dual coordinates are surjective, K02/K08), so only `R`, not Booleanity,
  selects.
- **Soundness** [derived]: each new packed front-end term of PACKING_STUDY §1.2 (skip, lincheck `2/|K|`, link `1/|K|`, bridge
  `2/|K|`) gains factor `|Λ(W1)|`; negligible in a 128-bit field at lists of at most 2^20.
- **Sizes.** The packed profiles: 2^17 (ML-DSA public-key verification), 2^22 to 2^26 (SHA-256 chain / BLAKE3). Over GF(2^128)
  challenges list decoding at level 0 exists only through 2^17 (§5.1), so for the Flock-comparison sizes it needs the
  wide-challenge layout (§5.2), whose statement (an extension field over the 128-bit packing field) is a new design:
  open for packing, where the packing study already left a `[K:F2]` structure.
- **Largest packed size.** PACKING_STUDY found no column-union shape at 2^26 under the SPEC rule. In my scratch copy, with
  level-0 rate 1/2 and later rate 1/8, there is a unique-decoding shape at 2^26 (6 points, `out/noood_26_cu_Ur.txt`, e.g.
  `Urate 2,8,8`, 11,346 reads, 735,424 B). Level-0 rate 1/2 is outside SM-R (a user decision); noted, not endorsed.
  The wide-challenge layout has shapes at 2^26 in both regimes.
- **Hiding.** No new packed-specific masks: OOD hiding (§3) acts on the later levels, the same as for the unpacked protocol.

---

## 9. What differs from Zook

Sources: the Zook paper (ePrint 2026/391, Feb 25 text), `rust/zook/DESIGN.md`, `rust/README.md`, `Zook/HANDOFF.txt`.
"Zook" below means three different objects; do not conflate.

| | Zook paper (Chiesa–Fenzi–Weissenberg) [paper] | `rust/zook` crate | Bizook (this repo, SPEC v3.4) |
|---|---|---|---|
| statement | HVZK IOP for R1CS, all ZK needs `char(F) ≠ 2` | masked-vector opening over `F_q`, `q = 8380417`, challenges in `F_q[X]/(X^6−7)`; "corresponds to the `Zook/` Lean model" (`rust/README.md`) | R1CS over GF(2^128), char 2 |
| decoding | Johnson/list with relaxed relations; errors carry `|Λ(C,δ)|` (e.g. Thm 9.10, 10.2) | **unique decoding** ("standard mode", 110-bit target, no proof of work; `DESIGN.md`) | unique, 2^-100; this study: list as a second regime |
| mask construction | sumcheck mask polynomials in separate oracles, `char ≠ 2` (Lemma 6.4) ; code-switching with OOD and private zero-evaders (§9) | a committed mask half `r` (32 of 64 columns), four dedicated mask rows per column, top `pad = queries+6` coefficients random; "no written proof for items 3 and 4" of the ZK argument (`DESIGN.md`) | sum-zero fold masks (SM1–SM3), LAY-DP pads, pad-surjectivity; privacy proved in Lean (M01–M08) |
| product gadget | R1CS via the zero-knowledge sumcheck; no gadget of Bizook's shape | per product triple, `z_j = r_j + t·a_j` with auxiliary cells `r_j`, `r_j b_j` committed (2 cells per triple) | one hidden gadget `T = ρ1+λa, U = ρ2+λb, π = ρ1ρ2, σ = ρ1 b + ρ2 a` (`SPEC.md:477`) |
| extractor | per-round `E_rbr(x,y,tr‖ρ,w)` taking a state witness; chained backwards; straight-line, deterministic, total `O(t_enc)`; states carry the relaxed-relation witness `(f̄,…)` so the list element is chosen by the existential quantifier (`extract.txt:1505-1535, 3300-3345`) | none stated in `DESIGN.md` | one contract extractor `E_B(x, Π)`, reads `Π₁` only; this study: `E_L` classical selection by `R` |
| OOD | per new oracle, private zero-evader | none (unique decoding) | none today; later levels only (§3) |
| machine-checked | nothing in the paper | no Lean proof of the Rust (`rust/README.md`: "no `IOP.Fulfils` instance has been constructed"); 268 Rust tests | 80 integrated Lean cards, H02 audits (standard axioms; `E_B`, decoder, simulator, prover, verifier noncomputable), headline `H04.corollary_bizookModel128` |
| `Zook/` Lean dir | | | 8 proved theorems (Basic 4, Base 1, Encoding 2, Instances/Base 1; `Base.complete`, `Base.ior_complete`); the component and contract targets are named propositions, unproved (`Zook/HANDOFF.txt`) |

Where this study's list regime is closest to the paper: OOD collision, private zero-evader, list-factor errors. Where it
differs: the knowledge notion. The paper's RBR knowledge soundness quantifies `∃ w` inside the probability and its extractor
maps witnesses backwards (Def. 3.6–3.7); Review's contract has one extractor on `Π` and a state function of the transcript
with `empty = false`. `∃ w` is internalised as "some list element is valid" in the state (`R x (D x Π₁)`), which is why
`E_L` needs the relation (§2).

---

## 10. Unresolved questions

1. **Challenge field.** Is a challenge field wider than GF(2^128) acceptable for the paper's list-decoding regime? With
   128-bit challenges, level-0 listing exists only through `N = 2^17` (§5.1). The 256-bit layout makes the headline an R1CS over
   the base field with extension challenges, whose masks are open (§5.2).
2. **Extractor policy.** May FC-9(iii) be amended to allow bounded list enumeration plus an `R` check, and `I04.access` weakened
   to depend on `x`? Which list-size cap (§5.2: 4096 costs most of the gain)?
3. **`W1` OOD.** I claim `W1` needs none (§2.2); LD_STUDY charged one. It needs a second reader of Zook Thm 10.2 and a
   Lean-shaped argument for the existential claim chain.
4. **`W2`.** Keep unique (all numbers here) or list-decode it with its own OOD cells?
5. **Ledger.** Column-union (SPEC) or factor 1: it decides feasibility at 2^17–2^19 and the sizes in §5.1.
6. **Lists in the extractor.** The list-size bounds are proved upper bounds; real lists may be tiny. A smaller proved bound, or
   an efficient joint list decoder, would shrink the extractor and cap trade-off. No such decoder was checked in ArkLib here.
7. **Interleaved bridge.** `Close` for padded interleaved RS to ArkLib's list-decodable predicate (A8 of `gaps`) is not written;
   the OOD collision lemma is stated for a single RS word.
8. **STUDY_A** will fix the characteristic-generic row of §7.2; the "both" rows must be re-derived from it.
9. **Zook Nov 16 revision** not obtained; the `char ≠ 2` and §2.5 statements are from the Feb 25 text.
10. **Cost proxy.** One unit-cost scenario here; LD_STUDY found the 25% threshold inside its sensitivity range.

---

## 11. Files

- `evidence/CHARGEN_STUDY/STUDY_B.md` (this file).
- `evidence/CHARGEN_STUDY/study_b_scratch/`: `ld_study_copy.py` (LD_STUDY generator plus `NOOODW1`), `run_ld.py`, `cap.py`,
  `terms.py`, `same_rate.py`, and `out/` (all raw outputs; `out/noood_<k>_<ledger>_<kind>.txt`, `out/ood_*` for the original
  `W1`-OOD charge).
- Reproduce: `cd study_b_scratch; PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=. python3 run_ld.py noood 20 cu L0`
  (arguments: `ood|noood`, `log2 N`, `cu|f1`, kind among `L0 L0s L0u L3 Ur E256 E256u E256w E192 E192u`).
