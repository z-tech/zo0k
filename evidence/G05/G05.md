# G05 PROVISIONAL draft — data interfaces, parameters and stage ledger for `B^sm[Σ]` (SPEC v3.2)

Gate G05 ("Freeze data interfaces, parameters and stage ledger"; coordinator-owned). Drafted 2026-11-19.

**Status: PROVISIONAL DRAFT. Freezes nothing.**
- **Target:** SPEC **v3.2** (`evidence/G03/SPEC.md`, sha256 `425ca711…`), integrated as the G03 construction freeze
  (ledger `G03.result.integrated_scope`; handoff §25). It specifies the small-mask family `B^sm[Σ]` with layout
  **LAY-DP** at every level and invariants INV-1…INV-7.
- **Still blocking:** G04 is `open`. Its draft `evidence/G04_final/` was written against v3.1, and the handoff (§25)
  asks for an update to v3.2 (`wpart`, LAY-DP).

**Coordinator directives applied:**
1. Q4 terminal accounting is a **parameter** (`TerminalAcct`). Its default counts all `u_a` cells, pad images
   included, against a bound of 512. It stays pending the user.
2. D-4 and G-4 are **kept out of the data interface**:
   - no decoder type or decoder instance;
   - no MCA factor and no error-ledger function;
   - the extractor is frozen only as "a core applied to the first word" (`extractVia`), plus the LAY-DP `wpart`.

**Files** (all under `evidence/G05_draft/`; no repo Lean file, `Capstone/*`, `tasks.json` or other worker's evidence
edited):
- `G05_DRAFT.md` (this file);
- `Interfaces.lean` (scratch, elaborated) and `Interfaces.out`;
- `COMMANDS.txt`, `SHA256SUMS`.

Remaining dependency tags:

| tag | open item (ledger `open_parameters_not_decided`) | how this draft carries it |
|---|---|---|
| `[PARAM:Q4]` | terminal accounting (user) | `TerminalAcct` parameter, default `{reading := .ua, bound := 512}` |
| `[OUT:D-4]` | decoder adapter scope | not in the interface; `extractVia core` with `core` supplied by I04/C07 |
| `[OUT:G-4]` | margin under the column-factor fallback | not in the interface; the declared `κ` is P05/V02 data (§5.2) |
| `[OPEN:N]` | admissible `N ≤ 2^24` (beyond it, `κ > B` at the last level) | `LevelAdm` keeps `κ ≤ B` as a hard clause |
| `[OPEN:mask]` | sum-zero masks versus per-stage `µ̃ + ε` | sum-zero frozen (SPEC default); the alternative adds rounds, so a re-freeze |
| `[OPEN:last]` | whether the last stage folds | both allowed by the types (`μ_{S−1} ≥ 0`); no clause |

---

## 0. Bottom line

1. **One parameter object, one schedule function.** Everything is a function of `(F, p, q, sh : Shape)`. A `Shape`
   is a list of per-level column shapes `(μ, B, κ, C, d, rad, t)` plus the `W2` shape `(κ2, d2, rad2, t2)`. The
   Review round list is computed from it, and `rounds = ℓ + 5 + Σμ_s + S` is a Lean lemma for every nonempty
   shape. There is no fixed 13-round or `k+8` schedule.
2. **The contract types are defined.** `len`, `Rand`, `Coins` and `IOPType` elaborate with every `Fintype`/
   `Nonempty` instance the contract asks for. Every field challenge is `FullChal F = F`, zero allowed. Queries are
   `QueryTuple t d = Fin t → Fin (2^d)`, drawn with replacement (INV-6). `NonzeroChal` and `Barrier` are defined
   once.
3. **The LAY-DP column shape is a type.** It is `body B | κ pads | carried C`. `K = B + κ + C` (padded, INV-4). The
   layout functions are `placeLevel0`, `placeNext` (exact body reshape, zero-filled carried tail; with zero pads
   this is the new kernel), the position maps, and `wpart`. Two Lean lemmas tie them down:
   - `layoutCol_padPos`: the pad block holds exactly the pads;
   - `msgCell_placeLevel0`: `wpart` inverts the level-0 placement on the whole message region.
4. **Admissibility is shape only** (`ShapeAdm`, kernel-decidable). It covers SPEC v3.2 §2.2: A-domain with INV-7's
   `d ≤ e−1`, A-radius with padded `K` and enlarged `K2`, A-query (the per-level pad budgets), A-layout for LAY-DP,
   and A-fold (structural). It contains no error, budget or security statement. Q4 is a separate numeric condition
   on a parameter (`TerminalOK`).
5. **Inhabited examples** over `GF(2^8)`:
   - an `S = 1`, `μ0 = 0` base case (7 rounds);
   - a two-level LAY-DP shape (10 rounds, schedule checked entry by entry, cell total equal to the cost formulas);
   - a negative control: the archived v3-layout dimensions are rejected.

   `Params GF8 1 1` is inhabited twice with the default Q4 parameter.

---

## 1. Inputs (sha256 at reading)

| object | path | sha256 prefix | note |
|---|---|---|---|
| SPEC v3.2 (target) | `evidence/G03/SPEC.md` | `425ca711…` | integrated construction freeze |
| archived | `SPEC_v3.1_archived.md` / `SPEC_v3_archived.md` | `9e92a2cd…` / `d93f365f…` | read during drafting; superseded |
| small-mask review | `evidence/G03_smallmask_review/REVIEW.md` | `8ffc15f5…` | applied in v3.2 (§9.R) |
| G04 dossier | `evidence/G04_prep/DOSSIER.md` | `799ce8da…` | route R2, `E_B`, `C := Unit` |
| G04 final draft | `evidence/G04_final/G04_FINAL.md`, `NamedExtractor.lean` | `d5feaacd…`, `2548644c…` | `extractCore`, `KnowledgeSoundWith`; written against v3.1 |
| handoff | `evidence/HANDOFF_TECH_LEAD.md` | `3dfc6821…` | through §25 |
| ledger / scaffold | `Bizook/Scaffold/tasks.json`, `README.txt`, `SCOPE_UPDATE.txt` | `e540db62…`, `b43a56e3…`, `f60ce46e…` | G03 `integrated`; G04–G06 `open` |
| contract / targets | `Review/IOPContract.lean`, `Review/ProofTargets.lean`, `Bizook/Capstone/GenericTargets.lean` | `1d8c608a…`, `207dedc4…`, `d2963614…` | unchanged |
| generic lifts | `Bizook/Capstone/Work/F07.lean` | `ad5115dd…` | `pullbackModel`, `candidateOfPow2` |
| schedule scratch | `evidence/G03_recursive_soundness/SmallMaskSchedule.lean` | `8f486ce7…` | list-of-kinds pattern reused |

---

## 2. What the interface layer is

- **Data only.** The only `Prop` fields of `Params` are `adm` (numeric shape), `terminalOK` (numeric, on the Q4
  parameter) and `basisIndep` (𝔽₂-independence of `β`, an algebraic premise). No field states completeness,
  soundness, ZK, decoding success, CA, budget truth or query bounds.
- **Square local relation versus rectangular imported representation.**
  - The model relation is `cs.Sat` with `cs : Generic.ConstraintSystem F p q` (`= Zook.R1CS F (Fin p) (Fin q)`),
    statement `Fin p → F`, witness `Fin q → F`.
  - ArkLib's rectangular `R1CS.relation` at `pow2Size p q` (F02/F03) appears only inside algebra proofs (R01/R03/R07)
    and through the F07 adapters. It never appears in a G05 type.
  - `ell p q := Nat.clog 2 (p+q)` is F03's `(pow2Params p q).ℓ_m` by `rfl`.
- **Sparse index (D-5).** `SparseIndex F p q` holds three entry lists over `Fin p ⊕ Fin q`, with `denote` and `nnz`.
  P05 carries `idx` with `idx.denote = cs`.
- **Imports.** Only `Bizook.Capstone.GenericTargets` and Mathlib. Neither z-lean sumcheck nor ArkLib protocol is
  imported, so downstream `Work/<task>.lean` files may pick one, never both (G01 `Prover` clash).

---

## 3. Parameters

### 3.1 Field and code
- **Field.** Typeclasses `[Field F] [Fintype F] [DecidableEq F] [CharP F 2]`, plus
  `FieldShape F = (e, card_eq : Fintype.card F = 2^e, β : ℕ → F)`.
- **Independence.** `BetaIndependent e β :⇔ ∀ s : Finset (Fin e), s.Nonempty → Σ_{i∈s} β_i ≠ 0` (𝔽₂-independence
  without a `ZMod 2`-module instance). O1 (normalizers) follows in characteristic two; that is a C00/F04 proof.
- **Code.** Novel-basis RS on the affine domain `dom β d x = β_d + Σ_{j<d} bit_j(x)β_j` (INV-7).
  - `BasisEval F := (d i : ℕ) → Fin (2^d) → F` is C00's extension point: `basis(β,d,i)(L_d(x))`.
  - `enc` is linear by definition; `Bas`, `encInter`, `flatten`/`unflatten` follow (row-major, cell `x·m + c`).
  - `Close` is radius form: `≤ rad` disagreeing rows, `δ = rad/n` exact (Q2).
  - `close_iff_agree` proves it equals G04_final's agreement form with `need = n − rad`.
  - `decSpec` is the ANALYSIS decoder: classical, states and claims only.
- **GF(2^128).** `FieldShape` is built exactly as in the `GF(2^8)` example (`GaloisField.card`,
  `Module.finBasisOfFinrankEq`, `linearIndependent_iff'`). H04 needs nothing new for this layer.

### 3.2 Shape: per-level column shape, pad budgets, mask cells

`LevelShape` (level `s`, oracle `O_s`, `O_0 = W1`; LAY-DP column `(body ‖ pads ‖ carried)`):

| field | SPEC v3.2 | role |
|---|---|---|
| `μ` | `μ_s`, `m_s = 2^{μ_s}` | fold rounds = column bits (INV-5) |
| `body` | `B_s` | power of two; exact reshape `m_sB_s = B_{s−1}` |
| `κ` | `κ_s` | fresh pads at `[B_s, B_s+κ_s)`; **per-level read budget** `\|set Q_s\| ≤ κ_s` |
| `carried` | `C_s` | level-0 overflow, or level `s−1`'s pad images and carried cells |
| `d` | `d_s`, `n_s = 2^{d_s}` | affine domain, offset `β_{d_s}` |
| `rad` | `⌊δ_s n_s⌋` | `δ_s = rad/n_s`; profiles use `⌊(n−K)/2⌋` |
| `t` | `t_s` | queries, with replacement |

`AuxShape = (κ2, d2, rad2, t2)`, for `W2`, which is pad-first. `Shape = (levels, aux)`.

Derived quantities:
- `K = B + κ + C`;
- `K2 = κ2 + 4 + 2Σμ_s`: the **mask cells in `W2`**. A `μ_s = 0` stage has none (INV-2).
- `maskOffset s = 4 + 2Σ_{s'<s}μ_{s'}`: the position of `M_s` in the `W2` message. The coefficient index is `κ2 + ·`;
  `w2PadPos` gives the pad positions.
- `NS = last.K` (terminal size, pad images included);
- `N1 = q + 3ℓ + 1`;
- `S`, `level0`, `last`, `levelAt`, `n2`, `δ2`.

`B_s` and `C_s` are stored. The v3.2 Q4 rule derives them (`C_0 = ⌈max(0, N1−m0B0)/m0⌉`, `B_s = B_{s−1}/m_s`,
`C_s = ⌈(K_{s−1}−B_{s−1})/m_s⌉`), but `Adm` needs only the §2.2 inequalities. So the rule's equalities stay
profile data for V04.

### 3.3 Admissibility (`ShapeAdm`, `Adm`; shape only)

| SPEC v3.2 §2.2 | Lean |
|---|---|
| A-shape `p + q ≥ 2` | `Adm`, first conjunct |
| A-domain `1 ≤ d ≤ e−1`, `K ≤ n`, affine domain (INV-7) | `CodeAdm e d K rad`, every level and `W2` |
| A-radius `0 < δ`, `2δn ≤ n−K`, padded `K`, enlarged `K2` (INV-4) | `CodeAdm`: `0 < rad ∧ 2·rad + K ≤ 2^d` |
| A-query `1 ≤ t_s ≤ κ_s`, `1 ≤ t2 ≤ κ2` (per-level pad budgets) | `LevelAdm`; `ShapeAdm` aux conjuncts |
| A-layout, every `s`: `B_s` a power of two, `1 ≤ κ_s ≤ B_s` | `LevelAdm` (`IsPow2Le d B`) |
| A-layout, `s ≥ 1`: `m_sB_s = B_{s−1}`, `m_sC_s ≥ K_{s−1} − B_{s−1}` | `StepAdm prev l` |
| A-layout, level 0: `m0(B0 + C0) ≥ N1` | `Level0Adm (N1 p q)` |
| A-fold (INV-5) | structural (`m = 2^μ`; `foldsOf s μ` emits exactly `μ` rounds) |
| A-budget | **not in `Adm`** (V03/V04) |

Also not in `Adm`: the Q4 profile rule (16 columns, rate ≤ 1/4 including pads, `κ_s = t_s`, stop at `K_s ≤ 512`), the
SM-R alternative, O1, CA counts, D-3 thresholds other than the terminal parameter.

### 3.4 Q4 terminal accounting as a parameter `[PARAM:Q4]`
```lean
inductive TerminalReading | ua | body | uaPlusU2        -- (A) default, (B), (C)
structure TerminalAcct where
  reading : TerminalReading := .ua                      -- all u_a cells incl. pad images (N_S)
  bound   : ℕ := 512
def TerminalOK (acct) (sh) : Prop := terminalCells acct.reading sh ≤ acct.bound
```
`terminalCells`:
- `.ua ↦ N_S` (401 / 403 / 405 in Profile SM v3.2);
- `.body ↦ B_{S−1}` (256);
- `.uaPlusU2 ↦ N_S + K2` (552 / 578 / 573: fails 512 at the current stop rule).

The user's answer changes only the parameter value, and under (C) the V04 `Shape` values (stop target ≈ 340). No
type changes. `shapeS2_terminal_C_fails` shows the condition is non-vacuous.

### 3.5 Parameter bundle
```lean
structure Params (F) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (p q : ℕ) where
  field : FieldShape F
  shape : Shape
  adm : Adm p q field.e shape
  basisIndep : BetaIndependent field.e field.β
  terminal : TerminalAcct := {}
  terminalOK : TerminalOK terminal shape
  knowledgeBudget : ℚ               -- profile data (2^-100); truth is V03/V04
def privacyBudget : ℚ := 0
```
- **Generic family versus GF128 profiles.** The generic family is every `Params F p q`. Profile SM v3.2 (§13.1:
  `N ∈ {2^16, 2^20, 2^24}`, `p = 64`) is a set of particular `Shape` values. V04 owns them, checks `ShapeAdm`
  (kernel `decide` should be feasible: small naturals, `IsPow2Le` bounded by `d ≤ 23`), and checks `TerminalOK {}`.
- **Admissible `N`** `[OPEN:N]`. `N ≤ 2^24` is a statement about profiles, not an `Adm` clause.

---

## 4. Stable names and file ownership

Proposed namespace `Bizook.Bsm` (avoids the historical `Model` namespace). The scratch uses `G05Draft.Bsm` with the
same short names. Proposed coordinator-owned modules, each a slice of `Interfaces.lean`:

| module `Bizook/Capstone/Interfaces/Bsm/…` | names |
|---|---|
| `Challenge.lean` | `FullChal`, `NonzeroChal`, `Barrier`, `QueryTuple`, `card_nonzeroChal` |
| `Params.lean` | `IsPow2Le`, `ell`, `N1`, `FieldShape`, `BetaIndependent`, `Entry`, `SparseIndex` (`.denote`, `.nnz`), `denoteMat`, `LevelShape` (`.m .K .n .δ`), `AuxShape`, `Shape` (`.S .level0 .last .levelAt .sumMu .K2 .n2 .δ2 .NS .maskOffset`), `CodeAdm`, `LevelAdm`, `Level0Adm`, `StepAdm`, `ShapeAdm`, `Adm`, `TerminalReading`, `terminalCells`, `TerminalAcct`, `TerminalOK`, `Params`, `privacyBudget` |
| `Schedule.lean` | `RoundKind` (`.cells .Chal`), `frontRounds`, `foldsOf`, `backRounds`, `schedule`, `roundKind`, `roundsOf`, `len`, `Rand`, `Coins`, `IOPType`; lemmas `length_schedule`, `roundsOf_eq`, `roundsOf_pos`, `roundKind_one`, `len_one`, `roundKind_W2` |
| `Code.lean` | `BasisEval`, `dom`, `Bas`, `enc`, `encInter`, `flatten`, `unflatten`, `disagreeRows`, `agreeRows`, `Close`, `close_iff_agree`, `decSpec` |
| `Layout.lean` (LAY-DP) | `bodyPos`, `padPos`, `carriedPos`, `w2PadPos`, `vecD`, `layoutCol`, `placeLevel0`, `placeNext`, `msgCell`, `wpart`; lemmas `layoutCol_of_body`, `layoutCol_of_carried`, `layoutCol_padPos`, `msgCell_placeLevel0`; `foldOnce`, `foldAll`, `eqw` |
| `Algebra.lean` | `coin`, `thetaAt`, `suffixProd`, `frontMask`, `stageUni`, `stageTail`, `Mstage`, `maskCoeff`, `FrontMsg`, `FoldMsg`, `frontStep`, `foldStep` |
| `Stages.lean` | `LinStmt`, `LinWit`, `LinStmt.Holds`, `StageStmt`, `StageWit`, `StageStmt.BoundaryHolds`, `BlinderMsg`, `TerminalMsg`, `TermStmt`, `TermStmt.Check` |
| `Access.lean` | `firstWord`, `extractVia`, `extractVia_reads_only_first`, `queriesOf`, `queries` |
| `Sim.lean` | `SimCoins` |
| `Cost.lean` | `oracleCells`, `messageCells`, `readBound`, `proverCoinCells`, `verifierFieldChallenges`, `verifierIndexChallenges` |
| `Examples.lean` (only importer of `GaloisField`) | `shapeB0`, `shapeS2`, `shapeV3dims`, `GF8`, `gf8Field`, `gf8_betaIndependent`, `paramsB0`, `paramsS2` |

G06 typed targets go in separate coordinator files (`Interfaces/Bsm/Targets*.lean`), including G04's
`KnowledgeSoundWith`. Proofs and task-local definitions go in `Bizook/Capstone/Work/<TASK_ID>.lean`, one writer per
file:

| left open by G05 | owner file |
|---|---|
| `BasisEval` instance (novel basis on `L_d`) and encoder facts | `Work/C00.lean`, `Work/C01.lean` |
| explicit column decoder, AGR, `E_B := extractVia (extractCore …)` `[OUT:D-4]` | `Work/C07.lean`, `Work/I04.lean` |
| declared `κ` (`bounds.knowledgeError`) `[OUT:G-4]` | `Work/P05.lean` (declared), `Work/V02.lean` (justified) |
| claim family `D_{s,j}`, `C_r`, `C_γ`, `bad`, `Φ`, `σ1` assembly, `P_τ` | `Work/R00.lean`, `Work/R03.lean` |
| honest prover (uses `placeLevel0`/`placeNext`) | `Work/P00.lean` |
| `readList`, `decision`, `verifier : Query`, factored kernel `KTerm` | `Work/P01.lean` (`KTerm` cost-only, B01) |
| history, `Psi`, `sim` | `Work/M02.lean`, `Work/M03.lean` |
| `nativeState` instance | `Work/I05.lean` |
| named model (stable name chosen by the coordinator, e.g. `Bizook.Bsm.model`) | `Work/P05.lean` |

---

## 5. Stage ledger

### 5.1 Schedule (frozen data)
Review round `r ≥ 1` is `schedule ℓ sh` entry `r−1`. Round 0 and rounds past the end are `.barrier` (`len = 0`,
`Rand = PUnit`). With `F_s := ℓ + 4 + Σ_{s'<s}(μ_{s'}+1)` (G04_final §4.1):

| Review round | `RoundKind` | string (cells) | challenge type | declared reads of the string (`queriesOf`) | claim after the challenge (R00) | INV |
|---|---|---|---|---|---|---|
| 1 | `commitW1 (n0m0) ℓ` | `W1` | `Fin ℓ → F` (`τ`) | `m0·t0` | `C_1` (pays extraction) | — |
| 2 | `maskSum` | `µ̃` (1) | `F` (`ε`) | 1 | `C_2` | — |
| `2+j`, `j ≤ ℓ` | `front j` | `(c0,c2,c3)` (3) | `F` (`α_j`) | 3 | `C_{2+j}` | — |
| `ℓ+3` | `commitW2 n2` | `W2`, mask cells included | `F` (`λ`) | `t2` | `C_λ` | INV-3 (`roundKind_W2`) |
| `ℓ+4` | `gadget` | `(T,U)` (2) | `F` (`η`) | 2 | `C_η ≡ D_{0,0}` | INV-1 |
| `F_s + j`, `j ≤ μ_s` | `fold s j` | `(c0,c2)` (2) | `F` (`θ_{s,j}`) | 2 | `D_{s,j}` | INV-2, INV-5 |
| `F_s + μ_s + 1`, `s < S−1` | `switch s (n_{s+1}m_{s+1}) t_s d_s` | `O_{s+1}` | `QueryTuple t_s d_s × (Fin t_s → F)` | `m_{s+1}·t_{s+1}` | `D_{s+1,0}` | INV-4, INV-6 |
| `k−1` | `blinders (n_{S−1}+n2+1)` | `G_a ‖ G2 ‖ µ'` (`BlinderMsg`) | `F` (`γ`) | `t_{S−1}+t2+1` | `C_γ` | INV-3, INV-5 |
| `k` | `terminal (N_S+K2) t_{S−1} d_{S−1} t2 d2` | `u_a ‖ u2` (`TerminalMsg`) | `QueryTuple t_{S−1} d_{S−1} × QueryTuple t2 d2` | `N_S+K2` | decision | INV-6 |

`k = ℓ + 5 + Σμ_s + S` (`length_schedule`).

**Example** (`schedule_shapeS2`, by `decide`), with `ℓ = 1` and two levels:
`[commitW1 16 1, maskSum, front 1, commitW2 16, gadget, fold 0 1, switch 0 16 1 3, fold 1 1, blinders 25, terminal 12 1 3 1 4]`.
Here fold `(0,1)` is round 6, switch 0 is round 7, fold `(1,1)` is round 8, the blinders are `k−1 = 9` and the
terminal is `k = 10`, all matching G04_final §4.1.

### 5.2 Per-round errors: recorded for P05/V02, **not** G05 data `[OUT:G-4]`
Following the directive, there is no `κ` function in the interface. P05 declares `bounds.knowledgeError` as a
function of `roundKind (ell p q) sh r`, and V02 justifies it. The rows to declare are SPEC v3.2 §8.3:
- the proved per-round column: `ℓ, 1, 3, 2, 2` over `|F|`; fold `max(e_s(m_s/2^j), 2)/|F|`; switch
  `(A_s/n_s)^{t_s}(1−1/|F|) + 1/|F|`; `γ` `max(e_{S−1}(1), e_2(1), 1)/|F|`; terminal `max((A/n)^t, (A_2/n_2)^{t_2})`;
- the profile column, which dominates it.

G-4 enters only through the CA count `e_s(w)` (C03: `≤ n_s` at factor 1, `≤ w·n_s` under the fallback). That is a
proof-side input, not a shape field.

---

## 6. Oracle dimensions per level, pad budgets, terminal blinder objects

| oracle | rows × columns | column dimension | pads per column (placement) | read rows | budget (`Adm`) | PAD (C08) |
|---|---|---|---|---|---|---|
| `W1 = O_0` | `n0 × m0` | `K0 = B0 + κ0 + C0` | `κ0` at `[B0, B0+κ0)` | `Q0` | `t0 ≤ κ0 ≤ B0` | `affine_highPad_uniform`: `N = d = d0`, `r = log2 B0`, `L = 1`, `p = κ0`, O1 (INV-7) |
| `O_s`, `s ≥ 1` | `n_s × m_s` | `K_s = B_s + κ_s + C_s` | `κ_s` at `[B_s, B_s+κ_s)` | `Q_s` | `t_s ≤ κ_s ≤ B_s` | same, at level `s` |
| `W2` | `n2 × 1` | `K2 = κ2 + 4 + 2Σμ_s` | `κ2` at `[0, κ2)` (pad-first) | `S2` | `t2 ≤ κ2` | `prefix_evaluation_surjective`, `L = 0` |
| `G_a` | `n_{S−1} × 1` | `N_S` (level `S−1`'s code) | blinder `g_a` | `Q_{S−1}` | shares level `S−1`'s budget | — |
| `G2` | `n2 × 1` | `K2` | blinder `g2` | `S2` | shares `κ2` | — |

- **Terminal blinder objects** (`Stages.lean`): `BlinderMsg = (G_a, G2, µ')` and `TerminalMsg = (u_a, u2)`.
  `TermStmt = (k', σ2, run, µ', γ)`, and `TermStmt.Check u` is the linear check `⟨u_a,k'⟩ + ⟨u2,σ2⟩ = µ' + γ·run`.
  The spot checks are P01's (`Bas`, `enc`).
- **Budgets are per level** and do not accumulate (SPEC §9; REVIEW §2.1).
- **The kernel is zero on fresh pads** by construction: `placeNext prev l k' 0`, by `layoutCol_padPos` (INV-4).

---

## 7. Coins and challenges

**Prover coins** (`Coins F p q sh`, a product in the L-TRI order, so `Fintype`/`Nonempty` are automatic):
1. `Fin (3ℓ+1) → F`: front masks; `m_{j,e}` at `3(j−1)+(e−1)`, tail at `3ℓ`;
2. `F × F`: `(ρ1, ρ2)`;
3. `(s : Fin S) → Fin m_s → Fin κ_s → F`: pads `p_s`;
4. `(s : Fin S) → Fin (2μ_s) → F`: fold-mask coins `M_s`;
5. `Fin κ2 → F`: `p2`;
6. `Fin N_S → F`: `g_a`;
7. `Fin K2 → F`: `g2`.

`π` and `σ` are derived, not coins. The count is `proverCoinCells` (FC-12).

**Mask coin layout** (INV-2): `(m_1, m_{2,1}, m_{2,2}, …, m_{μ,1}, m_{μ,2}, tail)`, at indices `0`, `2j−3`, `2j−2`,
`2μ−1`. For `μ = 0` there are no coins and `stageTail = 0`. Sum-zero masks are frozen `[OPEN:mask]`; the
per-stage `µ̃+ε` alternative changes the schedule, so it is a re-freeze.

**Challenges.** Full versus nonzero is decided only in `RoundKind.Chal`. Every field challenge is `FullChal F`
(Q1 = G-2), with zero allowed. `NonzeroChal F` (`card = |F|−1`) is the switch point; using it would be a re-freeze.
Counts: `verifierFieldChallenges = 2ℓ+3+Σμ+1+Σ_{s<S−1}t_s` and `verifierIndexChallenges = Σt_s + t2`.

---

## 8. Polynomial views and layout functions

- **LAY-DP.**
  - `layoutCol l body car pads c` builds column `c` = `(body[c·B, …) ‖ pads ‖ car[c·C, …))`.
  - `placeLevel0` builds the level-0 columns from `msg1` (zero beyond `N1`, overflow from `m0B0`).
  - `placeNext prev l v pads` builds level `s ≥ 1` from the folded vector `v ∈ F^{K_{s−1}}`: exact body reshape,
    carried region `v[B_{s−1}, K_{s−1})` zero-filled. With `pads = 0` it is the SPEC §5 kernel update applied to
    `k' + Σζ_qBas(Q_q)`.
  - `msgCell`/`wpart`: bodies column-major, then the overflow column-major (SPEC §7.3).
- **Fold.** `foldOnce θ` folds the top bit first: `cols[i] + θ(cols[i] + cols[i+m])`. `foldAll` applies a list of
  challenges, and `eqw θs c = foldAll θs (indicator c)`.
- **Masks.** `frontMask` (SPEC §4); `stageUni`, `stageTail`, `Mstage` (SPEC §5, INV-2); `maskCoeff` (the `σ2` update
  on the `M_s` cells).
- **Messages.** `FrontMsg = (c0,c2,c3)` with `frontStep` (`c1 := run+c2+c3`); `FoldMsg = (c0,c2)` with `foldStep`
  (`c1 := run+c2`).
- **G06 targets on these definitions** (M01/R03/R05; not proved here):
  - SM1 `Σ_b Mstage = 0`;
  - `Mstage M θ = ⟨M, maskCoeff θ⟩`;
  - SM2/SM3;
  - `foldAll = Σ_c eqw_c·cols_c`;
  - `frontStep`/`foldStep` equal the reconstructed polynomial for arbitrary messages and zero challenges;
  - `placeNext` agrees with the factored kernel (B01/C09).

---

## 9. Stage statements and witnesses

| arrow | statement (data) | witness / message (data) | closed form in G05 | left to R00 |
|---|---|---|---|---|
| after `η` | `LinStmt = (σ1, σ2, µ)` | `LinWit = (f1, f2)` | `LinStmt.Holds` | `C_1..C_η`, `Φ`, `σ1` assembly (LAY-DP placement) |
| stage `s`, after `j` folds | `StageStmt cols K K2 = (s, j, kernel, σ2, run, θ)` | `StageWit = (v, f2)` | `BoundaryHolds` (`cols = 1`) | `D_{s,j}` (mask and hidden-constant terms; bit order of `foldOnce`), switch to `D_{s+1,0}` |
| blinders | — | `BlinderMsg = (G_a, G2, µ')` | — | `C_γ` (N6′ hypotheses) |
| terminal | `TermStmt = (k', σ2, run, µ', γ)` | `TerminalMsg = (u_a, u2)` | `TermStmt.Check` | spot checks, decision |

---

## 10. Extractor access, simulator coins, E01 cost interface

### 10.1 Extractor access (D-4 kept out)
- `firstWord p q sh pf` is `Π₁` reshaped to `rows × columns` (through `len_one : len p q sh 1 = n0·m0`).
- `extractVia p q sh core` is the Review extractor type with `C := Unit`, `fun _ pf _ => core (firstWord pf)`.
- `extractVia_reads_only_first` (Lean): the output depends on nothing but `Π₁`, for any `core`.
- `wpart l0 q` is the LAY-DP witness projection; `msgCell_placeLevel0` shows it inverts the honest placement.

I04 defines `E_B := extractVia p q sh (extractCore decCol (enc b d0 K0) (n0 − rad0) (wpart level0 q) 0)` with
C07's explicit decoder. This uses G04_final `extractCore`, and `close_iff_agree` reconciles `need = n0 − rad0`. The
D-4 scope question changes only `decCol`, which is outside this interface.

### 10.2 Simulator coins
`SimCoins F ℓ sh` is a fixed-size superset of SPEC §9's `Y`. It holds `T_sc`, `(T,U)`, one `m_s`-row slot per query
per level, the fold messages, `W2` cells at `S2`, `u_a` and `u2`. M03 decides how repeated slots are used.

### 10.3 E01 cost interface (names frozen; bounds are B01/E02)
- **Primitives:** `M`, `A`, `Enc(n,K)`, `PtEval(K)`, one-column `Dec(n,K)` (cost only; the algorithm is C07's),
  sparse access per `idx.nnz`, one cell read. Explicit hypotheses, discharged for GF128 in B01; no hardware claims.
- **Size parameters:** the `Shape` fields plus `p, q, nnz`.
- **Exact counts** (FC-1/2/3/4/12): `oracleCells`, `messageCells`, `readBound`, `roundsOf`, `proverCoinCells`,
  `verifierFieldChallenges`, `verifierIndexChallenges`. `cells_shapeS2` checks the first two against the schedule.
- **Setup versus online:** setup is index-only (`O(nnz)`). `V_in` is never called sublinear. `V_pf` is under
  LAY-DP (FC-7), using a factored body kernel plus a dense pad/carried part (`KTerm`, B01).
- **FC-0:** costs are stated for the named algorithms (I04's `E_B`, P00, P01, M03).
- **Not fields:** no asymptotic bound is a structure field.

---

## 11. Extension points

**Allowed without re-freezing** (additive):
- **X1** `BasisEval` instance (C00).
- **X2** the explicit decoder and `core` for `extractVia` (C07/I04).
- **X3** claim family over the frozen statement types (R00/I06).
- **X4** `KTerm` factored kernel (B01).
- **X5** declared `κ` rows in P05 (V02).
- **X6** new `Shape` values (V04 profiles; SM-R is just another shape whose `n0` is sized by the body).
- **X7** M03's use of `SimCoins`.
- **X8** the Q4 parameter value (`TerminalAcct`).

**Re-freeze triggers** (new revision and hash; consumers recheck):
- any change to `LevelShape`/`AuxShape`/`Shape` fields, or to `CodeAdm`/`LevelAdm`/`Level0Adm`/`StepAdm`/
  `ShapeAdm`/`TerminalOK`;
- any change to `RoundKind`, schedule order or `RoundKind.Chal`;
- any change to coin order, the `K`/`K2` formulas, the mask coin layout, the LAY-DP position maps, or `wpart`;
- adopting per-stage `µ̃+ε` `[OPEN:mask]`;
- an alignment rule for `κ > B` `[OPEN:N]`.

---

## 12. Choices and their dependencies (v3.2)

| # | draft choice | depends on | if resolved otherwise |
|---|---|---|---|
| D1 | `TerminalAcct` parameter, default `(.ua, 512)` | Q4 (user) | parameter value only; V04 shapes under (C) |
| D2 | no decoder in the interface; `extractVia` + `wpart` | D-4 (coordinator/user) | only C07/I04's `decCol` changes |
| D3 | no `κ` function in the interface | G-4 (user) | only P05/V02 rows and V04 margins |
| D4 | `κ ≤ B` is a hard `LevelAdm` clause | admissible `N` | a new alignment rule is a re-freeze; inside `N ≤ 2^24` no effect |
| D5 | sum-zero masks; no per-stage `µ̃/ε` rounds | `[OPEN:mask]` | re-freeze of the schedule and `Coins` |
| D6 | `μ_{S−1} ≥ 0` allowed | `[OPEN:last]` | none (both covered) |
| D7 | all challenges full-field; pad-first `W2`; `idx` model data; relUDR `rad` in profiles | lead defaults Q1, Q2, Q3 (W2 part), D-5 | Q1 change re-freezes `RoundKind.Chal` |
| D8 | `B_s`, `C_s` stored, not derived | SPEC derives them in the Q4 rule only | none; V04 profiles satisfy both |
| D9 | `extractCore`/`need` correspondence | G04_final is against v3.1 | G04's v3.2 update must use `wpart` = LAY-DP (§10.1); no G05 change expected |

---

## 13. How each downstream task consumes the interfaces

| task | consumes |
|---|---|
| **F04** | `Adm`, `ShapeAdm`, `CodeAdm`, `LevelAdm`, `StepAdm`, `BetaIndependent`, `TerminalOK`. Proves side conditions (domains, `K ≤ n`, `t ≤ κ ≤ B`, unique-decoding radius, O1/INV-7). Nonvacuity witnesses: `paramsB0`, `paramsS2`; GF128 shapes from V04. |
| **I02** | `schedule`, `roundKind`, `roundsOf`, `len`, `Rand`, `RoundKind.Chal`, `length_schedule`, `roundKind_one`, `roundKind_W2`. Adds index lemmas (fold `F_s+j`, switch `F_s+μ_s+1`, blinders `k−1`, terminal `k`) and `Seq` take/snoc/glue facts. |
| **I03** | `RoundKind.cells`, `flatten`/`unflatten`, `queriesOf`, `firstWord`. |
| **I04** | `extractVia`, `extractVia_reads_only_first`, `firstWord`, `wpart`, `close_iff_agree`, `len_one`, `roundsOf_pos`. Defines `E_B` with C07's decoder (`[OUT:D-4]`). |
| **I05** | `roundsOf_pos`, I04's `E_B`. Builds `nativeState` with `Valid := cs.Sat x (E_B …)`. |
| **I06 / I07** | `Rand` (challenge laws), `QueryTuple` (with replacement), R00 claims, P05 `κ`. |
| **R00** | `LinStmt`/`LinWit`, `StageStmt`/`StageWit`, `BlinderMsg`, `TerminalMsg`, `TermStmt`, `foldOnce` bit order, `maskCoeff`, `maskOffset`, `w2PadPos`, `placeNext` (switch kernel). |
| **R01** | `SparseIndex.denote`, `ell`, `N1`; the F03 layout via F07. |
| **R02** | `commitW1` challenge `Fin ℓ → F`. |
| **R03** | `frontMask`, `Mstage`, `stageUni`, `stageTail`, `maskCoeff`, coin layouts. |
| **R04** | `FrontMsg`, `FoldMsg`, `foldOnce`/`foldAll`, P00 messages. |
| **R05** | `frontStep`, `foldStep`. |
| **R06** | `front`/`fold` challenge types (`FullChal`). |
| **R07 / R08** | `LinStmt.Holds`, `TermStmt.Check`, `W2` layout (`w2PadPos`, `maskOffset`), INV-1. |
| **R09** | `wpart`/`msgCell`, `msgCell_placeLevel0`, `SparseIndex.denote`, F02 pullback. |
| **C00** | `BasisEval` (instance), `dom` (INV-7), `enc`, `Bas`, `FieldShape.β`. |
| **C01 / C02** | `enc`, `encInter`, `Close`, `decSpec`, `CodeAdm`, padded `K`. |
| **C03** | `LevelShape.δ`, `d`, `m`; supplies `e_s(w)` to P05/V02 (`[OUT:G-4]`). |
| **C04** | `QueryTuple`; the `switch`/`terminal` challenge types. |
| **C05 / C06** | `Close`, `close_iff_agree`, `TermStmt.Check`, `BlinderMsg`; the switch/terminal challenge types. |
| **C07** | `decSpec`, `close_iff_agree`, `wpart`, `firstWord` (AGR); supplies `decCol`. |
| **C08** | `padPos`, `bodyPos`, `carriedPos`, `w2PadPos`, `LevelShape.κ/t/d/body`, budget clauses, `layoutCol_padPos`. |
| **C09** | `enc`, `Bas`, `TermStmt.Check`, `placeNext`, `eqw`. |
| **M01** | `stageUni`, `Mstage`, `maskCoeff`, `frontMask`, coin index layouts. |
| **M02** | `schedule`, `queriesOf`, `RoundKind.cells`, `Coins` order. |
| **M03** | `SimCoins`, `Coins`; defines `sim`. |
| **M04 / M05** | `Coins` blocks, `padPos`, budget clauses, `FrontMsg`/`FoldMsg`, `BlinderMsg`, `TerminalMsg`. |
| **M07 / M08** | `IOPType`, `Rand`, `len`, `roundsOf`, `privacyBudget = 0`. |
| **P00** | `Coins`, `Shape`, `placeLevel0`, `placeNext`, `foldOnce`, `enc`, `maskOffset`, `w2PadPos`; the prover with `len`-typed strings. |
| **P01** | `schedule`, `Rand`, `len`, `queriesOf`, `frontStep`, `foldStep`, `TermStmt.Check`, `eqw`, `Bas`; `readList`, `decision`, `verifier`. |
| **P02 / P03 / P04** | P00/P01 objects plus `LinStmt.Holds`, `BoundaryHolds`, `msgCell_placeLevel0`. |
| **P05** | `Params`, `IOPType`, `queries`, `privacyBudget`, `knowledgeBudget`, `SparseIndex`; declares `κ`; produces `Generic.Candidate F idx.denote`. |
| **S00–S06** | I04's `E_B`, `roundsOf`, the claim chain, P05's `κ`; S06 targets G06's `KnowledgeSoundWith … Unit E_B nativeState`. |
| **V00 / V01** | `queriesOf`, `readBound`, `RoundKind.cells`. |
| **V02** | P05's `κ`, C03's `e_s(w)`. |
| **V03 / V04** | `knowledgeBudget`, Profile SM v3.2 `Shape` values, `ShapeAdm` and `TerminalOK` by `decide`, the cost counts. |
| **E01 / B01** | §10.3; `KTerm`; `SimCoins`; I04's `E_B`. |
| **H00 / H04** | `Params`, the GF128 `FieldShape` construction (§3.1). |
| **G06** | every name above; typed targets in separate files. |

---

## 14. Lean scratch (`evidence/G05_draft/Interfaces.lean`)

**Command:** `lake env lean evidence/G05_draft/Interfaces.lean` (lake root; existing oleans; nothing rebuilt).
- Exit 0; output in `Interfaces.out`.
- 0 `sorryAx`; no `sorry`/`admit`/`axiom`/`native_decide` in the file.
- Only warnings: deprecated `dif_pos`/`dif_neg` names.

**Imports:** `Bizook.Capstone.GenericTargets` (transitively `Review.*` and Mathlib only) and
`Mathlib.FieldTheory.Finite.GaloisField`. No ArkLib, no z-lean.

**`#print axioms`:**
- `[propext]`: `shapeB0_adm`, `shapeS2_adm`, `shapeV3dims_not_adm`, `shapeS2_terminal_default`,
  `shapeS2_terminal_C_fails`, `schedule_shapeS2`, `cells_shapeS2` (kernel `decide`);
- `[propext, Quot.sound]`: `layoutCol_of_carried`;
- `[propext, Classical.choice, Quot.sound]`: `card_nonzeroChal`, `length_schedule`, `roundKind_W2`, `len_one`,
  `close_iff_agree`, `layoutCol_padPos`, `msgCell_placeLevel0`, `extractVia_reads_only_first`, `rounds_shapeB0`,
  `rounds_shapeS2`, `gf8_betaIndependent`, `paramsB0`, `paramsS2`.

**Instances resolved on the example:**
- `Fintype`/`Nonempty (Coins GF8 1 1 shapeS2)`;
- `Fintype`/`Nonempty (Rand GF8 1 1 shapeS2 j)` for every `j`;
- `Fintype (SimCoins …)`;
- `IOPType GF8 1 1 shapeS2` is a well-formed type.

---

## 15. Not done; questions for the coordinator

**Not done** (owners in §4):
- prover, verifier read list and `decision`, `σ1`/`P_τ` assembly;
- `KTerm`, `Psi`/`sim`;
- the claim family and `nativeState`;
- `KnowledgeSoundWith` (G04/G06);
- the declared `κ` (P05/V02);
- Profile SM v3.2 `Shape` values and their `decide` checks (V04);
- the G06 targets of §8.

**Questions:**
1. **Namespace.** Is `Bizook.Bsm` under `Bizook/Capstone/Interfaces/Bsm/` acceptable?
2. **`Close` normal form.** Radius (here) or G04_final's `need`? `close_iff_agree` makes either cheap; one should be
   canonical.
3. **`knowledgeBudget`.** A single `ℚ` (here) or statement-indexed, as `ProofTargets.Budgets` allows?
4. **`B_s`/`C_s` storage.** Keep them stored with inequalities (here), or add the v3.2 derivation equalities as an
   optional `Q4Rule` predicate for V04?
5. **D-4 record conflict.** tasks.json G04 `result.prep` versus SPEC §19.2 (G04_final §9). G05 is neutral, since no
   decoder is in the interface.
