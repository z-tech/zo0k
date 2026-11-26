# G06 review — semantic review of the installed typed targets (rev 2, code-generic)

Reviewer: independent session, 2026-11-20. Scope: statement semantics only (build and axioms were
checked by the coordinator). Read-only outside `evidence/G06_review/`.

## Inputs reviewed (sha256 at reading)

| object | sha256 |
|---|---|
| `Bizook/Capstone/InterfacesRev2.lean` (= `evidence/G06/InterfacesRev2.installed.lean`) | `507838dd…c2f4` |
| `Bizook/Capstone/TargetsRev2.lean` (namespace `G06R2`), rev 2 as first reviewed | `c79cd083…dc21` |
| `Bizook/Capstone/TargetsRev2.lean` **rev 2.1** (coordinator: explicit `[CharP F 2]` on RS.C01/C02/C03/C08; backup `evidence/G06/TargetsRev2.before_charp_fix.lean`) | `20d54df2…77c5` |
| `Bizook/Capstone/TargetsProfiles.lean` | `cb1bd2cf…ba14` |
| `evidence/G06/G06.md` | `94f899cc…f90e` |
| `evidence/G03/SPEC.md` (v3.3) | `51775187…d108` |
| rev-1 twin `evidence/G06_draft/Targets.lean` (`G06Draft`), `Bizook/Capstone/Interfaces.lean` | read |
| contract `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Capstone/{GenericTargets,Targets}.lean` | read |
| `evidence/G04_final/{G04_FINAL.md,NamedExtractor.lean}`, `evidence/G05_codegeneric/CODE_GENERIC.md`, `evidence/G03_privacy/PRIVACY.md` | read |
| ArkLib `ProximityGap/{Errors,BCIKS20/EpsCa}.lean`, `Basic/DecodingRadius.lean` | read (statements only) |
| `Bizook/Scaffold/tasks.json` entries H00, H04, S06, I04, I06, V02, V02a, P05, V04 | read |

## Files written here

| file | content | result |
|---|---|---|
| `lean/H04Vacuous.lean` (+`.out`) | a "satisfiability-oracle" `Generic.Candidate` proves the whole contract `Capstone`; hence `H04.Target mode satFamily` is a theorem for every `mode` | exit 0; axioms `{propext, Classical.choice, Quot.sound}` |
| `lean/I04False.lean` (+`.out`) | `¬ I04.Target` at an admissible `Params (ZMod 2) 1 1` whose level-0 code satisfies `U` (decoder slot violating DC) | exit 0; same axioms |
| `scripts/smr_rule_sweep.py` (+`.out`) | the SPEC v3.3 Q4/SM-R rule, via the SPEC's own generator `g03_params.py`, at `N = 2^5..2^24` | no LAY-DP shape at 15 of 20 sizes |
| `scripts/smr_rule_confirm.py` (+`.out`) | per-level trace (`B_s` vs `κ_s`) and the generator's `sm_profile` at every `λ_q ∈ 101..110` at failing sizes | no shape at any `λ_q` |
| `lean/SigDump.lean` (+`.out`, `SigDump_targets.txt`) | `#check @`-equivalent dump of EVERY declaration of `InterfacesRev2`, `TargetsRev2` (rev 2.1), `TargetsProfiles`, with the surviving instance binders | 576 declarations; 204 `Prop`-valued defs tabulated |
| `lean/CharTwoMissing.lean` (+`.out`) | odd-characteristic counterexamples for targets that elaborated without `[CharP F 2]`: `¬ R05.Target (ZMod 3)`, `¬ M01.Target (ZMod 3)`, `¬ R06.Target (ZMod 5)` | exit 0; standard axioms |
| `SHA256SUMS` | | |

Commands: `lake env lean evidence/G06_review/lean/<f>.lean`; `python3 -I evidence/G06_review/scripts/<f>.py`.

---

## 0. Verdict

**ACCEPT WITH CORRECTIONS.** The leaf algebra, code, privacy and ledger targets state the intended
mathematics in characteristic two. I checked each one against SPEC v3.3 §§4–9 and found no vacuous or
false leaf there. Separately, D5: nine slot-free char-2 target families (plus R04, a concern) lost `[CharP F 2]` at
elaboration. The
code record U/INJ/CA/PAD is sufficient and consistent with the RS instance. H00 concludes exactly the
five contract predicates plus the named extractor and simulator.

Five statement-level defects must be corrected before release. Each is backed by a Lean witness, a
script, or an explicit counterexample construction. All Lean witnesses were re-run against the rev 2.1
oleans.

| id | target | defect | evidence |
|---|---|---|---|
| **D1** | `H04.Target` (and the rev-1 twin) | **Vacuous.** The model family is a free slot, so a model that is not Bizook satisfies it. | `lean/H04Vacuous.lean`: `h04_target_satisfied_by_satModel` |
| **D2** | `I04.agree` / `I04.Target` | **False as stated.** It has none of the premises DC, U, radDC that G06.md lists. | `lean/I04False.lean`: `I04_target_false` |
| **D3** | `S06.Target`, `I06.Target` | **Unprovable for the generic decoder slot.** The premise `C07.DC` is missing. G04's own closing lemma needs `hDC`. | §3 D3 (argument) |
| **D4** | `RS.V04general` with the SPEC's SM-R rule | **False.** The rule yields no `RSLevel` shape at many `N ≤ 2^24`. SPEC §2.2 and §13.4 claim otherwise. | `scripts/smr_rule_sweep.out`, `smr_rule_confirm.out` |
| **D5** | R01, R03, R05, R06, R07, R08, M01, C05, C06 (R04 as a concern) | **False in odd characteristic.** These slot-free char-2 targets elaborate WITHOUT `[CharP F 2]` (same class as the coordinator's RS.C01 finding). | `lean/CharTwoMissing.lean` (R05, M01, R06) + §6; signatures in `lean/SigDump_targets.txt` |

Corrections are listed in §4. They are local and do not touch the interface (`InterfacesRev2`).
§6 is the requested signature audit.

---

## 1. Per-target verdict table (`G06R2`, `TargetsRev2.lean`)

Legend: OK; CONCERN (exact text); DEFECT (counterexample or vacuity argument).

### Frozen forms and vocabulary
| object | verdict | note |
|---|---|---|
| `KnowledgeSoundWith`, `knowledgeWithFor` | OK | Body identical to `IOP.KnowledgeSound` (arbitrary finite `T`, `Aux`, `P₁`, adaptive `P₂`, fresh `ρ_{n+1}`). The `Nonempty C` field is supplied at `knowledgeFor`. |
| `nativeState`, `chainBad`, `TerminalLaw`, `firstMessageExtractor` | OK | `empty : afterVerifier x 0 = false` holds by the `if 0 < i` guard, and `afterProver x 0 = false` gives the unconditioned round-1 law. Verbatim from G04 (Lean-checked there). |
| `mkIOP`, `mkModel` | OK | `privacyError = 0`, `queries = queriesOf`, `knowledgeError = κ`, budgets from `Params`. |
| `DB`, `EB` | OK | Reads only `pf ⟨0,_⟩`; coins `Unit`; no `R`, no challenge; `need = n0 − rad0`; one `wpart`. |
| `ZeroKnowledgeWith`, `privacyWithFor`, `M03.simOf` | OK | Body identical to `IOP.ZeroKnowledge`. The test ranges over the **whole** `View`, so this is joint privacy. |
| `LevelCode.{Inj,U,CA,PAD}` (rev 2) | OK | U is row distance at every width, equivalent to `2·rad < dist` for linear codes. CA is correlated agreement on an affine line with a common disagreement set (not MCA). PAD requires full row rank of the pad block at `≤ padLen` distinct rows. See §2.4 for CA(w) versus CA(1). |
| `CodeHyps`, `PADHyps`, `UHyps` | OK | Contains INJ, U and PAD at every level and at `W2`; CA at widths `2^{μ−j}` (`j=1..μ`); CA(1) for the last level and `W2`. INJ is redundant (`C02.injOfU`) but harmless. |
| `kappaProfile`, `kappaCaseSplit`, `declaredLedger`, `closedForm`, `caOf` | OK | Match SPEC §8.3 row by row; front total `(4ℓ+5)/|F|`; `max(e,2)`, `(A/n)^t(1−1/|F|)+1/|F|`, `max(e_a,e_b,1)`. |

### F / C series
| target | verdict | note |
|---|---|---|
| F04.Target | OK | Every clause follows from `Adm`/`LevelAdm`; `agreeA + rad + 1 = n` uses `rad < n`. |
| C02.Target | OK | Uniqueness by the row triangle inequality. `injOfU` is the case `w = 1`. `closeBridge` is definitional. |
| C04.Target | OK | With replacement, exact. `zetaLaw` holds for every `a`: if `a ≠ 0` the probability is `(1−p)/|F|`, and `t = 0` is fine. |
| C05.Target | **DEFECT D5** (switchIff) / OK (rest) | `switchIff` is a char-2 rewrite of `SwitchAfter` (`… + c + run + Σζ(enc+Fs) = 0`), and the signature has no `[CharP F 2]`. Otherwise: foldFar (`V = (v0 ‖ v1−v0)`), foldClose (linearity), switchIff (pairNext + U(l') + char 2), switchNone, gammaRoot, termIncl: each checked by hand. |
| C06.fold | **DEFECT D5** (no `[CharP F 2]`) / OK in char 2 | In char 2: O far: `≤ e` by CA on `(lo, lo+hi)`. O close: U at width `2^r` forces `fold_θ V`; `h*(0)+h*(1) = PS_j(V) ≠ run` and degree ≤ 2 give `≤ 2`. Both cases are needed and exclusive, so `max e 2`. The bit order of `stageX` matches `foldCols` (top bit). |
| C06.switch | OK | Needs U only for `l'`. Because of `¬StageEnd`: either `v'` is not close (zeros `≤ A`), or it is close and `a ≠ 0` (`≤ 1/|F|`). `Onext` is fixed before `(Q, ζ)`. |
| C06.gamma | OK | Three exclusive cases, giving `max(ea, eb, 1)`. `auxCode`↔`codeAt` differ only in pad fields, which U and CA do not use. |
| C06.term | OK | `ua, u2` are fixed before `(Q, S2)`. Which coordinate fails is prefix-determined (`termIncl`). |
| C07.DC / C07.Target | OK / CONCERN | CONCERN: "explicit" is not enforced by the type. The decoder can be noncomputable (e.g. built from `decSpec`). D-4 is out by decision, so H02 must check that the RS slot is BW + degree check + `NovelCoefficients`. |
| C08.Target | OK | PAD at the distinct rows gives a uniform image; repeats are consistent shifts, so the law is joint over all columns. |
| C09.Target | OK | `pair0` and `placeNextInv` checked against `layoutCol`/`msgCell` (body and carried branches, `B=0` and `C=0` edges). `pairNext` needs `StepAdm`. |

### R series
| target | verdict | note |
|---|---|---|
| R00.Last | OK | Slot pin. S05, I06 and P03 depend on it through the slot, not through a premise; that is consistent with the slot convention. |
| R02, R09 | OK | Characteristic-independent (Schwartz–Zippel; F03 residual `AB − C`). |
| R01, R03, R05, R06 | **DEFECT D5** (no `[CharP F 2]`) / OK in char 2 | False in odd characteristic: `R01.resTable` (`+Cz`, while F03 `cubeResidual_eq` is `AB − Cz` by `rfl`), `R03.sumQ`, all of `R05` (Lean, ZMod 3), `R06.alpha`/`foldRoot` (Lean, ZMod 5). In char 2: `sumQ`'s tail term `2^ℓ·tail = 0` needs `ℓ ≥ 1`, which is stated; `alpha`/`foldRoot` use the generic partial-sum identity. |
| R04 | CONCERN (D5 class) | Slot-parameterized but carries no `[CharP F 2]`; the compression `c1 := run + c2 + c3` has no honest message function in odd characteristic. In char 2 it is a statement about the slot message functions; true for the honest ones (degree 3 / 2). |
| R07 (I4, I5, comp, stageEnd, termHonest) | **DEFECT D5** (I4/I5/comp; no `[CharP F 2]`) / OK in char 2 | I re-derived I4 and I5 symbolically in char 2. The two `λ²εE·zC(0)` terms cancel as intended. `comp` holds; `Level0Adm` suffices, and `B0 > 0` is not needed. |
| R08 (lam, eta) | **DEFECT D5** (no `[CharP F 2]`) / OK in char 2 | `Δ = Qfront(α)+R`. For eta, `eL1 = eL2 = 0` together with I5 gives a nonzero quadratic in η. |

### M series (privacy)
| target | verdict | note |
|---|---|---|
| M01 | **DEFECT D5** (sm1, stageStart, sm23, frontA1; no `[CharP F 2]`; Lean ZMod 3) / OK in char 2 | SM1/stageStart (`μ=0` edge OK), maskCoeffEq, sm23 (SM2 constant `[j+1<μ]s_{j+2}(1)+[j+1=μ]tail`), sm3Bij, frontA1, frontBij: each re-derived. |
| M02.qSpec, M02.canonSpec | OK | Query slots are the challenge components. Canonicalization handles with-replacement repeats. |
| M03.Target | OK / CONCERN | CONCERN: "witness-free by type" does not stop `Psi` from computing a witness from `x` by search, because the contract has no efficiency clause. Pinning `Psi` to SPEC §7.4 is an H02/B01 audit item. |
| M04 (ltri, front, gadget, fold) | OK | The L-TRI order front, ρ, p_0, M_0, …, p_{S−1}, M_{S−1}, p2, g_a, g2 matches SPEC §9. Each shift depends only on earlier blocks (kernel zero on `p_s`). `ltri` holds as stated, including the empty-type edge. |
| M05 (rows, w2, responses, unif) | OK | `unif` is the **joint** law of the canonical core vector. |
| M07.Target | OK / CONCERN | Joint law over the whole `View`, with exact equality. An extra read (G03_privacy NC2''/NC3, reviewer F1) makes it false, as it should. CONCERN: `cs` and `b` are free; they must be `idx.denote` and `P.code` (M08 does this). |
| M08.Target | OK | |

### P / I / S / V series
| target | verdict | note |
|---|---|---|
| P00.Target | CONCERN | Text: "`W1 … ∃ pads … placeLevel0 … (msg1Of w c.1) pads`". It should pin `pads = c.2.2.1 ⟨0, _⟩` (the level-0 pad coins), as W2 pins `p2`. `W2` also leaves the `σ` cell unpinned. A prover with fixed pads satisfies P00 but not M08, so this is not a soundness hole. |
| P01.Target | OK | Weak by design (`decisionCore` slot). It is pinned by S01, S06, M08 and V01. |
| P02 / P03 | OK / CONCERN | The UHyps premise is needed (decoding the honest words). CONCERN: `{sh}` and `b` are free, not `P.shape` and `P.code`. |
| P04 | OK | |
| P05 | OK | |
| I02, I03 | OK | Index formulas re-derived. `order` matches INV-3. |
| **I04.agree / I04.Target** | **DEFECT D2** | No premise at all. With `decCol := fun _ => none`, `E_B ≡ 0` while `decSpec` returns the true message. Lean: `I04False.I04_target_false`, at a code satisfying U (`idCode_U`). G06.md §5 says the hypotheses are "DC (C07), U (C02), F04.radDC", but the Lean statement has none of them. |
| I04.access | OK | |
| I05.Target | OK | True by definition (`if 0 < 0`). Harmless. |
| **I06.Target** | **DEFECT D3** | No DC premise; see §3 D3. CONCERN: `{sh}` is free with no admissibility, and `b` is free. |
| I07.Target | OK | Exactly G04 `knowledgeSoundWith_of_claimChain` (Lean-checked there). |
| LeafCert (all kinds) | OK | Each kind is the SPEC §8.3 statement with prefix-fixed objects universally quantified (arbitrary or malformed words, messages and masks) and probability over the round's own challenge type: full `F` with zero included; `QueryTuple × F^t` with replacement. `.barrier ↦ True` occurs only out of range. `.maskSum`'s `1 ≤ ℓ` follows from `Adm`. |
| S00, S01, S02, S03, S04, S05 | OK | S01 needs no code hypothesis (linearity only). S05 holds for any `D` once R00.Last holds (`terminalLaw_of_chain`). |
| **S06.Target** | **DEFECT D3** | No `C07.DC` premise. Also, `b` (the code used by `E_B`) is a free argument while CodeHyps is stated about `P.code`; it must be `P.code`, as H00 passes it. |
| V00, V01 | OK | |
| V02 (decl, dom, just, nonneg) | OK | `dom` holds for admissible shapes (`rad < n`, out-of-range `levelAt` gives `1 ≤ 1+1/|F|`). V02a/P05/V02 split: see §2.6. |
| V03 (sumEq, budgetHyp → budgetsFor) | OK | `budgetHyp` is numeric (`closedForm ≤ budget < 1`) and does not hide a security conclusion. |

### H series and RS instance
| target | verdict | note |
|---|---|---|
| **H00.Target** | OK (after D3) / CONCERN | It concludes `capstoneFor (mkModel …)` (complete, KS, ZK, query, BoundsValid), `S06.Target` (named `E_B`) and `privacyWithFor … simOf` (named simulator). Premises: `CodeHyps`, `DC` and `budgetHyp`, each a genuine code, decoder or numeric condition, and jointly satisfiable at the RS instance. It is not vacuous: the named-extractor conjunct defeats the sat-oracle verifier of D1, and `queriesOf` together with ZK defeats a read-everything verifier. CONCERN: `tasks.json` H00 says "with all code/rank/state/simulator assumptions discharged", but the generic H00 keeps CodeHyps and DC as premises. The coordinator must either rule that these count as "explicit admissible data" of the generic deliverable, or reword the ledger. |
| **H04.Target** | **DEFECT D1** | See §3 D1. It also omits the named extractor and simulator, and does not discharge CodeHyps and DC explicitly. CONCERN: the accept text says "discharging every … numeric hypothesis", but `budgetHyp` remains a premise. |
| RS.C00spec / C00dom / C00enc / F04normalizers / C01 / C02 / C08 / C07 | OK | `rsFam` at `n = 2^d` uses `Nat.log 2 (2^d) = d`. PAD at the aligned high block holds because `basis_{2^k+j} = Ŵ_k·X_j` and `Ŵ_k ≠ 0` on the affine domain (INV-7). The pad-first `W2` is a prefix Vandermonde. |
| RS.C03 | OK | Consistent with ArkLib `rs_mcaError_le_of_le_relUDR` (needs `0 < δ ≤ relUDR = ((dist−1)/2)/n`; `RSLevel` gives `0 < rad` and `2rad+K ≤ n`) and `mcaError_interleaved_eq`. MCA ⇒ CA, so the count `n` holds at every width (factor 1). The column-union count `w·n` is weaker. |
| RS.discharge | OK | Covers every conjunct of `CodeHyps (rsFam β) shape (caOf mode) n2`. |
| **RS.V04general** | **DEFECT D4** (for `rule := SM-R`) | See §3 D4. As a statement with a free `rule` it is well formed, but the SPEC's rule cannot discharge it. |
| RS.V04profile, TargetsProfiles | OK | Profiles re-run: the SPEC sizes 2^16, 2^20 and 2^24 pass (`smr_rule_sweep.out`, exact). `rsParams20` inhabits the H04 premises. |

Rev-1 twin (`G06Draft`, fallback): I04, S06 and H04 have the same D1–D3 defects; its section variables need the same D5 audit. Its H00 concludes only
`capstoneFor` (no named extractor or simulator), so it is weaker than the rev-2 H00.

---

## 2. Answers to the review questions

**2.1 Triviality, vacuity, hidden conclusions (q1).**
- No leaf target is trivially true or false in characteristic two. In odd characteristic several are false because `[CharP F 2]` was dropped (D5, §6).
- Coin spaces are finite and nonempty: `Unit`, `Chals × SimCoins` and `Coins` (by type: `ℕ+` lengths).
- `budget < 1` is required both in `BoundsValid` and in `budgetHyp`.
- No `Params`/`RSParams` field is a security statement: `adm`, `terminalOK` and `rsLevels`/`rsAux` are numeric, and `basisIndep` is algebraic.
- No premise assumes KnowledgeSound. I07's per-round premises are the hypotheses of a generic lemma.
- CodeHyps, DC and budgetHyp are jointly satisfiable at the RS instance (rsParams20 at factor 1: `2^-100.645`).
- The one vacuous target is **H04** (D1).

  The contract itself is satisfiable by a sat-oracle model with zero errors, because it has no
  efficiency clause (`lean/H04Vacuous.lean`, `satModel_capstone`). So any target that ends in
  `capstoneFor` of an unpinned model is empty. This is the risk the `Targets.lean` docstring names
  ("not an arbitrary satisfiability solver"), now kernel-checked.

**2.2 Hypotheses and producers (q2).**
- Every `Prop` premise is genuine and names a producer:
  - U is distance; CA is proximity; PAD is rank; DC is decoder completeness; budgetHyp is numeric;
  - StepAdm and Level0Adm are layout conditions;
  - PADHyps and UHyps are subsets of CodeHyps.
- None restates the conclusion.
- Defect: the **missing** premise DC in I04, I06 and S06 (D2, D3). G06.md §5 names DC as I04's
  hypothesis, so this is a Lean/table mismatch.

**2.3 Challenge structure, queries, provers, privacy, extractor, state (q3).** All correct as stated:
- **Fresh challenge after a fixed prefix.** `RoundStep` fixes `pf` (n+2 strings) and `ρ` (n+1), then samples `r`. Every LeafCert quantifies the prefix-fixed objects, then takes the probability over that round's challenge.
- **Field challenges.** Full `F` with zero included, and denominators `|F|`. There is no `|F|−1` anywhere. The `(1−1/|F|)` factor in SWITCH is exact.
- **Queries.** Sampled with replacement (`QueryTuple = Fin t → Fin n`). Repeats are handled by the `image` bound in C08 and by `canon` in M02.
- **Provers.** Arbitrary and adaptive provers are quantified (`P₁`/`P₂` in KS, arbitrary words in the leaves).
- **Privacy is joint over the whole view** (M07/M08 tests on `View`; M05.unif on the full core vector). The extra-row controls of G03_privacy would falsify M07, as they should.
- **Extractor.** The named extractor reads only `Π₁` (`I04.access`, `extractVia_reads_only_first`).
- **State function.** The empty-state-false law is `nativeState.empty`, and `afterProver x 0 = false` (I05).

**2.4 Code-record hypotheses (q4).**
- **Sufficiency.** U/INJ/CA/PAD are sufficient for every generic leaf:
  - fold needs U and CA(`m/2^j`);
  - switch needs U at the next level;
  - γ needs U and CA(1) for the last-level and aux codes;
  - terminal needs nothing;
  - privacy needs PAD with `t ≤ κ`;
  - completeness needs only linearity;
  - extraction needs U plus DC, and DC is in H00.
- **Consistency with RS.** `ε_s = n_s/|F|` at relUDR is consistent: `RSLevel` meets ArkLib's `0<δ≤relUDR` exactly.
- **CA(w) is a correct and sufficient hypothesis.** It is stronger than necessary: ArkLib proves, for **any** linear code, `mcaError = epsCa` when `2δn < dist` (`mcaError_eq_epsCa_of_two_mul_lt_dist`), and `mcaError_interleaved_eq` for any module code. So CA(1) + U ⇒ CA(w) with the same count, modulo the T2 bridges (counted versus sup-probability; row-major interleaving). CODE_GENERIC's caution is therefore resolvable on the instance side. Keeping CA(w) is safe: it does not weaken H00's usability for RS, because RS.C03 provides it at every `w`.

**2.5 H00 / H04 (q5).**
- **H00** (after D3): exactly `Contract`'s four predicates plus `BoundsValid`, plus the named `E_B` (S06) and the named `simOf`. Its premises are admissible data (`Params`), code hypotheses, DC and a numeric budget.
- **H04**: DEFECT D1. Fix in §4.

**2.6 V02a/P05/V02 (q6).** Consistent, and the cycle is broken:
- `V02a` is integrated (deps {G06}). Its `kappaProfile`, `declaredLedger` and `caFactor1` agree by `rfl` with `G06R2`'s (`evidence/V02a/FrozenCheck.lean`).
- `P05` deps include V02a; `V02` deps are {S06, M08, V02a}.
- H00 hard-codes `declaredLedger ca ca2 q P.shape`, which is the V02a object.
- Note: the Lean statement of V02 (dom/just/nonneg) does not use S06 or M08, so V02 could move earlier. This is optional.

**2.7 Targets not provable as stated (q7).** D2 (Lean), D3 (argument below), D4 (script) and D5 (Lean,
odd characteristic). D1 is the opposite case: it is trivially provable.

---

## 3. Defects in detail

### D1 — `H04.Target` is satisfied by a non-Bizook model

`H04.Target mode model := ∀ p q (P : RSParams Field128 p q) idx, p+q ≤ 2^24 → … → Targets.capstoneFor (model P.toParams idx)`.
The `model : ModelFamily128` argument is unconstrained.

`lean/H04Vacuous.lean` defines `satModel cs`: one round, empty proof string, and a verifier that reads
nothing and outputs `decide (∃ w, Sat x w)`. The extractor is a witness search, the state is
`decide (0 < i ∧ ∃ w, Sat x w)`, and the simulator is `(x, ρ, no answers)`. All errors and budgets are 0.
- It proves `Generic.Targets.capstoneFor (satModel cs)` (all five parts).
- It proves `h04_target_satisfied_by_satModel : ∀ mode, H04.Target mode (fun _ idx => satModel idx.denote)`.
- Exit 0, standard axioms.

So H04 as stated certifies nothing about Bizook. The `TargetsProfiles` example even instantiates it with
a placeholder `mkModel … (.done true)`. H02's "definitional type check at the frozen slots" cannot repair
this, because the slot is the model itself.

### D2 — `I04.agree` is false without DC (and U)

`lean/I04False.lean` builds the counterexample:
- `shR0`: one column, body 4, κ 1, carried 1, `n = K = 6`, `rad = 0`; `Adm 1 1` holds by `decide`.
- `idCode` (`gen x i = [x = i]`), which satisfies `(levelCode idCode l0).U` (`idCode_U`).
- `decNone := fun _ => none`.
- `pfOnes`.

Then `EB … = 0` (`EB_zero`) while `decSpec(firstWord pfOnes) = some 1` (`decSpec_ones`), and `wpart 1 = 1`.
This gives `I04_target_false`. U holds, so the missing premise is DC, which no `decCol` slot supplies by type.

### D3 — `S06.Target` / `I06.Target` are unprovable for the generic decoder slot

In the generic H00, `decCol` is universally quantified, and `C07.DC` is its only constraint (H00
premise). For H00 to be assembled from S06/I06, they must hold for every decoder satisfying DC. As
stated, they must hold for every decoder whatsoever, and that is false.

Take `decCol := fun _ => none`, so `D_B = E_B ≡ 0`, and a statement `x` with `Sat x w` for some `w` but
`¬Sat x 0`. Example: `p = q = 1`, one constraint `w₀·x₀ = x₀`, `x₀ = 1`. Then:
1. `KnowledgeSoundWith … (nativeState …)` implies, by `empty`, `proverMoves`, `full` and a union bound
   over rounds, `Pr[accept ∧ ¬Sat(x, E_B)] ≤ Σ_r κ_r` for every prover strategy. This is the standard
   RBR ⇒ KS step, and the honest prover fits as `P₁`/`P₂` with `T = Coins × Seq Rand n`.
2. With `E_B ≡ 0` this reads `Pr[accept] ≤ Σκ = closedForm ≤ budget < 1` for the honest prover.
3. That contradicts S01/H00 completeness (`Pr = 1`).

Hence S06.Target is false at that slot. I06 (+R00.Last) implies the same `KnowledgeSoundWith` through
I07, so I06 is false too.

G04's own closing lemma `knowledgeSoundWith_EB_of_claimChain` takes `hDC` as an explicit hypothesis, and
G04_FINAL §(S06) lists "remaining hypotheses: 1. `hDC` (C07)". The rev-2 S06 target dropped it.

Secondary issue: `S06.Target`'s `b` (the code used by `E_B`) is free while CodeHyps is about `P.code`.
For `b ≠ P.code` the target is false; H00 passes `P.code`.

### D4 — the SM-R rule does not cover `N ≤ 2^24`

`scripts/smr_rule_sweep.py` calls the SPEC's own `g03_params.sm_profile(…, rule="dp", smr=True)` at
`λ_q = 101`, the smallest value the generator searches. Larger `λ_q` only raises `κ_s = t_s`, while `B_s` is
fixed.

With `p = 64`, the rule produces **no LAY-DP-admissible shape** (`κ_s > B_s` at some level) for
`N = 2^5 … 2^15, 2^17, 2^18, 2^21, 2^22`, and for small `q` (e.g. `p = 2^24−2, q = 2`). Shapes exist only at
`N = 2^16, 2^19, 2^20, 2^23, 2^24`.

The cause is structural:
- `μ_s = 4` divides the body by 16 per level, and the stop rule `K_s ≤ 512` is crossed only when `B_s` lands on `2^8`.
- Otherwise the next body is `2^4`–`2^7 < κ ≈ 122–150`. Example: `N = 2^18` gives `B = 2^14, 2^10, 2^6 = 64 < κ_2`.
- Small `N1 = q + 3ℓ + 1` gives `B_0 < κ_0`.

`scripts/smr_rule_confirm.out` gives the per-level trace and the generator's full `λ_q` search at
failing sizes.

Consequences:
- `RS.V04general mode acct SMR` is false.
- SPEC §2.2 ("`κ_s ≤ B_s` … holds for `N ≤ 2^24`") and §13.4 ("every circuit with `N ≤ 2^24`") are false
  for the stated Q4 rule.
- H04 as quantified over `RSParams` with a `budgetHyp` premise is unaffected, but it delivers the advertised
  coverage only where some admissible `RSParams` exists.
- Fix options:
  - amend the rule (e.g. per-level `μ_s ≤ log2(B_{s−1}/κ_s)`, or a final partial fold); or
  - restrict V04/H04 to exhibited profiles (`RS.V04profile`); or
  - state the admissible-`N` set exactly.

  This is a user/SPEC-level decision (§19.2 already lists "admissible N" as open).

---

## 4. Required corrections (exact)

1. **S06** (D3). Replace the target by:
   ```lean
   def S06.Target (P : Params F p q) (idx : SparseIndex F p q)
       (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K) (prover : ProverFn F p q P.shape)
       (verifier : QueryFn F p q P.shape) (κ : Ledger F p) (C : ClaimFamily F p q P.shape)
       (ca : CACounts) (ca2 : ℕ) : Prop :=
     CodeHyps P.code P.shape ca ca2 →
     C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
     ∃ hterm : TerminalLaw (mkIOP prover verifier) idx.denote.Sat (DB P.code decCol) (chainBad C)
         (roundsOf_pos p q P.shape),
       knowledgeWithFor (mkModel P idx prover verifier κ) Unit (EB P.code decCol prover verifier)
         (nativeState (mkIOP prover verifier) idx.denote.Sat (DB P.code decCol) (chainBad C)
           (roundsOf_pos p q P.shape) hterm)
   ```
   Drop the free `b`. Update H00's conjunct to `S06.Target P idx decCol prover verifier (declaredLedger …) C ca ca2`.
2. **I04** (D2). Make `agree` conditional:
   `C07.DC P.code n0 K0 rad0 decCol → (levelCode P.code P.shape.level0).U → ∀ x pf c, EB P.code decCol … = (decSpec P.code …).elim 0 (wpart …)`.
   Drop the free `b`, or add the premise `b = P.code`.
3. **I06** (D3). Add `C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol →` after `CodeHyps b sh ca ca2 →`.
   Preferably restate over `P : Params` with `b := P.code`, `sh := P.shape`.
4. **H04** (D1). Do not take a free model. State it with slot families over `RSParams` and conclude H00's
   conclusion with CodeHyps and DC discharged:
   ```lean
   def H04.Target (mode : G4Mode)
       (prover : ∀ {p q} (P : RSParams Field128 p q), ProverFn Field128 p q P.shape)
       (verifier : ∀ {p q} (P : RSParams Field128 p q), QueryFn Field128 p q P.shape)
       (decCol : ∀ {p q} (P : RSParams Field128 p q), ColDecoder Field128 P.shape.level0.n P.shape.level0.K)
       (C : ∀ {p q} (P : RSParams Field128 p q), ClaimFamily Field128 p q P.shape)
       (Psi : ∀ {p q} (P : RSParams Field128 p q), M02.PsiFn Field128 p q P.shape)
       (canon : ∀ {p q} (P : RSParams Field128 p q), M02.CanonFn Field128 p q P.shape) : Prop :=
     ∀ (p q : ℕ) (P : RSParams Field128 p q) (idx : SparseIndex Field128 p q),
       p + q ≤ 2 ^ 24 → P.knowledgeBudget = 1 / 2 ^ 100 →
       V03.budgetHyp (caOf mode) P.shape.aux.n2 P.toParams →
       let κ := declaredLedger (caOf mode) P.shape.aux.n2 q P.shape
       Targets.capstoneFor (cs := idx.denote) (mkModel P.toParams idx (prover P) (verifier P) κ) ∧
       (∃ hterm, knowledgeWithFor (mkModel P.toParams idx (prover P) (verifier P) κ) Unit
          (EB (rsFam P.field.β) (decCol P) (prover P) (verifier P))
          (nativeState (mkIOP (prover P) (verifier P)) idx.denote.Sat (DB (rsFam P.field.β) (decCol P))
            (chainBad (C P)) (roundsOf_pos p q P.shape) hterm)) ∧
       privacyWithFor (mkModel P.toParams idx (prover P) (verifier P) κ)
         (Chals Field128 p q P.shape × SimCoins Field128 (ell p q) P.shape)
         (M03.simOf (verifier P) (Psi P) (canon P))
   ```
   CodeHyps comes from RS.discharge and DC from RS.C07, both inside the proof. Mirror the fix in the rev-1 twin.
5. **V04 / SPEC** (D4). Do not release `RS.V04general mode acct SMR` as a provable card. Either:
   - (a) amend the Q4 rule so that `κ_s ≤ B_s` holds at every level for every `N ≤ 2^24`, then re-run
     `smr_rule_sweep.py`; or
   - (b) replace it by `RS.V04profile` at the exhibited sizes, plus an exact admissible-`N` set.

   Correct the SPEC §2.2/§13.4 sentences accordingly (SPEC owner).

6. **Characteristic two** (D5). Add `[CharP F 2]` EXPLICITLY to the binder list of every def below, as rev 2.1 did for RS.C01/C02/C03/C08. A section `variable` is not enough: Lean drops an instance variable that the body does not use.
   - `R01.resTable`, `R01.Target`; `R03.sumQ`, `R03.Target`; `R04.front`, `R04.fold`;
   - `R05.front`, `fold`, `frontBij`, `foldBij`, `Target`;
   - `R06.alpha`, `R06.foldRoot`, `R06.Target`;
   - `R07.I4`, `I5`, `comp`, `Target`; `R08.lam`, `eta`, `Target`;
   - `M01.sm1`, `stageStart`, `sm23`, `frontA1`, `Target`;
   - `C05.switchIff`, `C05.Target`; `C06.fold`, `C06.Target`.

   Recommended also for every slot-dependent target listed in §6.3, unless it is restated over `P : Params` (whose type carries `[CharP F 2]`).

   Keep the existing negative control `¬ R05.front (F := ZMod 3)`, which must stop elaborating after the fix, as an `example` stated with an explicit non-char-2 instance (or delete it).

   Add the H02 regression check: re-run `lean/SigDump.lean` and require `CharP F 2` in the `inst:` list of every target that §6 classifies as char-2.

**Non-blocking (CONCERN; recommended in the same pass).**
- Free `b` / `cs` / `{sh}` in I05, I06, S05, P02, P03, P04 and M07 decouple the code, shape and relation from `P`/`idx`. State them over `P : Params` with `b := P.code`, `cs := idx.denote`.
- P00.W1: pin `pads = c.2.2.1 ⟨0, _⟩`. P00.W2: pin the `σ` cell.
- `tasks.json` H00 accept text versus the generic premises CodeHyps, DC and budgetHyp: needs a coordinator ruling.
- H04 accept "discharging every … numeric hypothesis" versus the `budgetHyp` premise: discharge it per profile, as in item 5(b).
- H02 audit items:
  - the `decCol` RS slot is BW-explicit;
  - `Psi` is SPEC §7.4, with no witness search;
  - every slot is the P00/P01/R00/M02/C07 definition.
- Optional: replace CA(w) in CodeHyps by CA(1) plus an instance-independent lemma `U ∧ CA(1) ⇒ CA(w)` (ArkLib route, §2.4).

## 5. What I did not verify
- No target is proved here beyond the two witnesses. The leaf "OK" verdicts rest on hand derivations
  against SPEC v3.3, not on Lean proofs.
- I did not re-run the coordinator's build of `TargetsRev2`/`TargetsProfiles`. I compiled my two scratch
  files against the installed oleans.
- The D3 contradiction is a paper argument (RBR ⇒ KS union bound plus completeness). It is not formalized.
- RS.C03's interleaving bridge (T2) was checked only at the level of ArkLib statement types.
- D5 members other than R05, M01 and R06 are argued on paper (§6.2), not by Lean counterexamples.

---

## 6. Signature audit (coordinator request: `#check @` over all targets)

**Method.** `lean/SigDump.lean` iterates over every constant of the three installed modules and prints
the elaborated type together with the instance binders that survived. This is `#check @<decl>` for
all of them at once. Output: `lean/SigDump.out` (576 declarations) and the table of 204 `Prop`-valued
defs `lean/SigDump_targets.txt` (`name | surviving instances | full type`).

Every target was checked for a dropped `[Fintype F]`, `[DecidableEq F]`, `[CharP F 2]`, nonemptiness or
admissibility premise that its docstring or the SPEC relies on.

**6.1 Summary.**
- **`[Fintype F]` and `[DecidableEq F]`.** Wherever they are dropped, the statement does not use them, so dropping them is harmless. Examples: `C08` has no `DecidableEq`; `C06.term` has no `Fintype` (its probability is over `QueryTuple`s); `I06.RoundStep` has no `Field`.
- **Nonemptiness.** It is by type everywhere: `ℕ+` lengths, the `Fin`-indexed products in `Coins` and `SimCoins`, and `Unit`.
- **Admissibility.** It is either an explicit premise (`StepAdm` in C05/C06/C09; `Level0Adm` in R07/R08; `j+1+r = μ`; `1 ≤ ℓ`; R07.stageEnd's bound) or comes through `P : Params`. The exceptions are the free-`{sh}` targets of §6.3 (CONCERN) and `V02.dom`, which is false for inadmissible shapes (`rad ≥ n`, odd `t`) but is only instantiated at `P.shape`.
- **`[CharP F 2]`.** This is the real gap. It survives only where `Params`, `RSParams`, `mkModel` or `Candidate` occur in the signature: `C07.Target`, `F04.*`, `H00`, `I04`, `LeafCert`, `M08`, `P05`, `S01`–`S04`, `S06`, `V01`–`V03`, `RS.*` (rev 2.1), `knowledgeWithFor`, `privacyWithFor`. It is missing from every other `F`-target.

**6.2 Slot-free targets that are FALSE without `[CharP F 2]` (DEFECT D5).** Elaborated signatures
(abbreviated `{F : Type} → [Field F] → …`; full text in `SigDump_targets.txt`) and the reason each fails
in odd characteristic:

| target | elaborated signature (surviving instances) | why false when `char F ≠ 2` | evidence |
|---|---|---|---|
| `R05.front/fold/frontBij/foldBij/Target` | `{F} → [Field F] → Prop` | compression `c1 := run + c2 + c3` needs `h(0)+h(1) = c1+c2+c3` | **Lean** `R05_target_false_char3` (G06's own control `¬R05.front (ZMod 3)` already elaborates) |
| `M01.sm1/stageStart/sm23/frontA1/Target` | `{F} → [Field F] → Prop` | cube sums produce factors `2^k·(…)` that vanish only in char 2 | **Lean** `M01_target_false_char3` (μ = 1, tail 1: sum `= 2`) |
| `R06.alpha/foldRoot/Target` | `{F} → [Field F] → [Fintype F] → [DecidableEq F] → ℕ → ℕ → ℕ → ℕ → Prop` (foldRoot) | the compressed message can equal the true round polynomial although `PS ≠ run`, so all `|F|` challenges pass | **Lean** `R06_target_false_char5` (`v = k = (0,1)`, run 4, msg (0,1): 5 of 5 θ) |
| `R03.sumQ`, `R03.Target` | `{F} → [Field F] → Prop` | `Σ_b frontMask(b) = 2^ℓ·tail + …`, not `s_1(1)` | paper (ℓ = 1, tail coin 1 over ZMod 3: LHS 2, RHS 0) |
| `R01.resTable`, `R01.Target` | `{F} → [Field F] → {p q : ℕ} → Prop` | target says `AzBz + Cz`, while F03 `cubeResidual_eq` is `AzBz − Cz` (`rfl`) | paper (any instance with `Cz ≠ 0`) |
| `R07.I4/I5/comp/Target` | `{F} → [inst : Field F] → {p q} → ConstraintSystem F p q → Shape → Prop` (I4) | the `λ²εE·zC(0)` and `λ·a_pub` terms cancel only in char 2 (residual `2λ²εE·zC(0)` / `2λ·a_pub`) | paper (needs a public C-part) |
| `R08.lam/eta/Target` | `{F} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q} → ConstraintSystem F p q → Prop` (lam) | `Δ = Qfront(α) + R`; `Qfront ≠ R` does not give `Δ ≠ 0`. Choose `R = −Qfront(α)`, `σ' = −(ρ1'b+ρ2'a)`, `π' = −ρ1'ρ2'`: then `Φ' ≡ 0`, `Pr = 1` | paper |
| `C05.switchIff`, `C05.Target` | `{F} → [Field F] → [DecidableEq F] → CodeFam F → Prop` | RHS is the char-2 rewrite of `SwitchAfter` | paper |
| `C06.fold`, `C06.Target` | `{F} → [Field F] → [Fintype F] → [DecidableEq F] → CodeFam F → LevelShape → ℕ → ℕ → ℕ → Prop` | the close case reduces to `foldRoot` (above). With the identity code (`n = K`, `rad = 0`, so U and `CA(w,0)` hold) over ZMod 5, the count is 5 > `max 0 2` | paper (+ `R06_target_false_char5`) |
| `R04.front`, `R04.fold` | `{F} → [Field F] → (ℓ : ℕ) → ((Fin ℓ → F) → F) → (… → FrontMsg F) → Prop` | no message function reconstructs a generic round polynomial under char-2 compression | paper; CONCERN only, since the slot may be built at `Params` |

These targets are true in characteristic two (each was re-derived; §1). The correction is §4 item 6.

**Char-independent `F`-targets without `CharP`: OK as stated.**
- C02.*, C04.*, C05.{foldFar, foldClose, switchNone, gammaRoot, termIncl}, C06.{switch, gamma, term}
  (in any characteristic SWITCH uses `r = enc v' − Fs`), C07.DC, C08.*, C09.*.
- R01.{satIff, mleAgree, rowComb}, R02, R03.{degree3, partialSum}, R06.eps (linear in ε),
  R07.{stageEnd, termHonest}, R09.
- M01.{maskCoeffEq, sm3Bij, frontBij}, M04.ltri, S00.*.
- `CodeHyps`/`PADHyps`/`UHyps` and the interface `LevelCode.{Inj,U,CA,PAD}` (vocabulary).
- RS.C00spec/C00dom/C00enc and `Normalizers`.

**6.3 Slot-dependent targets without `[CharP F 2]` (CONCERN).** Each takes a free `{sh}`/`b`/`cs` and a slot
whose Lean type does not mention `Params`. Characteristic two, admissibility and the protocol code
enter only through the slot DEFINITIONS (built at `P : Params`, which carries `[CharP F 2]` and `adm`):
- `I05.Target`, `S05.Target`, `P02.Target`, `P03.Target`: `[Field F, DecidableEq F]`.
- `I06.Target`, `I06.Round1`, `P04.Target`, `M02.canonSpec`, `M03.Target`, `M04.*`, `M05.*`, `M07.Target`: `[Field F, Fintype F, DecidableEq F]`.
- `P00.*`: `[Field F]`. `P01.*`, `R00.Last`, `M02.qSpec`: none.

For example, `G06R2.I06.Target : {F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → ConstraintSystem F p q → {sh : Shape} → CodeFam F → ColDecoder F sh.level0.n sh.level0.K → ClaimFamily F p q sh → Ledger F p → CACounts → ℕ → Prop`.

It has no `CharP`, no admissibility (free `sh`) and no `C07.DC` (D3). Restating these over `P : Params`
with `b := P.code`, `sh := P.shape` and `cs := idx.denote` closes all three gaps at once.

**6.4 Other observations from the dump.**
- `V02.dom`, `V02.nonneg`, `V03.sumEq`, `V01.perRound`, `I02.*` and `I03.*` have no instance binders; they are numeric or index statements.
- `H04.Target` has none, because `Field128`'s instances are fixed inside (`ModelFamily128 → Prop`). D1 is about its free model, not its binders.
- `RS.V04general` and `RS.V04profile` have none (numeric).
- No target lost an argument other than instance binders.
