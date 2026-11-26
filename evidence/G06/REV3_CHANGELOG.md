# G06 TargetsRev2 — revision 3 change log

Date 2026-11-20. Sole writer: rev-3 worker (delegated by the coordinator). Input:
`evidence/G06_review/REVIEW.md` (final version, D1–D5 and §4 items 1–6 + non-blocking list),
its Lean witnesses `evidence/G06_review/lean/{H04Vacuous,I04False,CharTwoMissing,SigDump}.lean`
and `scripts/smr_rule_sweep.out`, plus the coordinator's dropped-section-instance finding.

Files written: `Bizook/Capstone/TargetsRev2.lean`, `Bizook/Capstone/TargetsProfiles.lean`,
`evidence/G06/TargetsRev2.rev2_1.lean` (backup of rev 2.1, sha `20d54df2…77c5`, equal to
`SHA256SUMS`), `evidence/G06/SHA256SUMS.rev3`, this file. `InterfacesRev2.lean`, `G06.md`,
`tasks.json`, SPEC, Work modules and other evidence were NOT edited.

Statement-level edits only. No target is proved; no `sorry`, no `axiom`. The only new proof term
is the one-line transport lemma `P00.get_zero_eq_level0` used by the definition `P00.pads0`, and
new `decide` sanity `example`s on profile data in `TargetsProfiles.lean`.

## 1. Edits, with reasons

### D5 / coordinator finding — explicit `[CharP F 2]` (section instance dropped by Lean)
Reason: Lean includes a section `variable [CharP F 2]` in a `def` only if the body uses it, so
every char-2 statement whose body does not mention `Params`/`mkModel` elaborated WITHOUT
`[CharP F 2]`, and many are false in odd characteristic (REVIEW §6.2; `CharTwoMissing.lean`
proves `¬R05.Target`, `¬M01.Target` over ZMod 3 and `¬R06.Target` over ZMod 5).
Fix pattern (no duplicate binder): `omit [CharP F 2] in` + `def X [CharP F 2] …`.

| target(s) | edit |
|---|---|
| `C05.switchIff`, `C05.Target` | explicit `[CharP F 2]` (RHS is the char-2 rewrite of `SwitchAfter`) |
| `C06.fold`, `C06.Target` | explicit `[CharP F 2]` (char-2 `foldStep` compression) |
| `R01.Target` | explicit `[CharP F 2]` (`resTable` says `AzBz + Cz`, F03 is `AzBz − Cz`) |
| `R03.sumQ`, `R03.Target` | explicit `[CharP F 2]` (`2^ℓ·tail = 0`) |
| `R04.front`, `R04.fold` | explicit `[CharP F 2]` (REVIEW concern; no consumer) |
| `R05.front/fold/frontBij/foldBij/Target` | explicit `[CharP F 2]` |
| `R06.alpha/foldRoot/Target` | explicit `[CharP F 2]` (`R06.eps` is char-independent, unchanged) |
| `R07.I4/I5/comp/Target` | explicit `[CharP F 2]` (`stageEnd`, `termHonest` char-independent, unchanged) |
| `R08.lam/eta/Target` | explicit `[CharP F 2]` |
| `M01.sm1/sm23/frontA1/Target` | explicit `[CharP F 2]` (`maskCoeffEq`, `sm3Bij`, `frontBij` hold over every field, unchanged) |
| slot-dependent `M03.Target`, `M04.Target`, `M05.Target`, `M07.Target`, `P04.Target`, `I05.Target`, `I06.Target`, `S05.Target`, `P02.Target`, `P03.Target`, `P00.{W1,W2,Target}` | explicit `[CharP F 2]` (REVIEW §4 item 6 "recommended also for every slot-dependent target … unless restated over `P : Params`"; see §3 for why they were not restated) |
| sanity control `¬ R05.front (F := ZMod 3)` | restated with the body over `ZMod 3` (the target no longer elaborates there, as REVIEW asks) + an `example` that `R05.front (F := ZMod 2)` elaborates |

LEFT WITHOUT `[CharP F 2]` (consumer constraint, decision needed — see §3):
`R01.resTable` and `M01.stageStart`. Both are premises of theorems in the integrated
`Bizook/Capstone/Work/R00.lean`, section `Bridges` (`variable {F} [Field F] [Fintype F]
[DecidableEq F]`, no CharP): `C1leaf_iff_mle` (line 774–775, `R01.resTable`),
`switchClaim_iff_start` (line 533) and `eta_of_start0` (line 718) (`M01.stageStart`). Adding the
binder there fails instance synthesis in R00. Their closures `R01.Target` / `M01.Target` DO carry
`[CharP F 2]`, and the docstrings of both children now say so. `M02.canonSpec` likewise stays
CharP-free (proved CharP-free in `Work/M02.lean` `canonSpec_holds`, section `PsiSlot`).

### D1 — `H04.Target` (REVIEW §4 item 4, verbatim)
Reason: the free `model : ModelFamily128` let a non-Bizook sat-oracle model satisfy H04
(`H04Vacuous.lean`). New statement: slot FAMILIES over `RSParams Field128`
(`prover`, `verifier`, `decCol`, `C`, `Psi`, `canon`); conclusion = H00's (capstone of
`mkModel P.toParams idx (prover P) (verifier P) κ` with the declared ledger, ∧ named extractor
`E_B` with `rsFam P.field.β`, ∧ named simulator `simOf`). `CodeHyps` (RS.discharge +
RS.F04normalizers) and `C07.DC` (RS.C07 for the slot `decCol`) are discharged inside the proof;
`V03.budgetHyp` remains the numeric premise, discharged per profile by `RS.V04profile`.
`H04.ModelFamily128` deleted (no consumer). Rev-1 twin: none installed in `TargetsRev2`
(`evidence/G06_draft` is evidence-only, untouched), so nothing to mirror.

### D2 — `I04` (REVIEW §4 item 2)
`I04.agree` now has premises `C07.DC P.code n0 K0 rad0 decCol → (levelCode P.code P.shape.level0).U → …`;
the free `b` is dropped from `agree`, `access` and `Target` (all use `P.code`). `F04.radDC`
is not a premise: it holds for every admissible `P` (F04.Target).

### D3 — `S06.Target` (REVIEW §4 item 1, verbatim) and `I06.Target` (item 3)
S06: premise `C07.DC P.code … decCol` added after `CodeHyps`; free `b` dropped (`DB`/`EB` use
`P.code`). `H00.Target`'s conjunct updated to `S06.Target P idx decCol prover verifier
(declaredLedger ca ca2 q P.shape) C ca ca2`. I06: premise `C07.DC b sh.level0.n sh.level0.K
sh.level0.rad decCol` added after `CodeHyps b sh ca ca2` (the minimal form of item 3); the
"preferably over `P : Params`" form is not applied (§3). Sanity examples (d)/(e) updated.

### D4 — V04 (REVIEW §4 item 5(b))
* `RS.V04general` kept verbatim (free `rule`) with a docstring: NOT a released card; with
  `rule := SM-R` it is false; SPEC §2.2/§13.4 coverage of every `N ≤ 2^24` refuted (REVIEW D4);
  the amended rule is a SPEC-owner/user decision.
* rev-2 per-shape `RS.V04profile mode acct p q sh` RENAMED `RS.V04shape` (same body).
* NEW `RS.smrExps := [16, 19, 20, 23, 24]` (the sweep's admissible exponents at `p = 64`),
  `RS.RSAdmissible p q sh`, and `RS.admissibleN rule exps` — the explicit exact admissible-N
  statement: for `6 ≤ k ≤ 24`, `RSAdmissible 64 (2^k−64) (rule 64 (2^k−64)) ↔ k ∈ exps`
  (rule slot = Lean encoding of SM-R, producer V04; claimed set `smrExps`).
* NEW `RS.V04profile mode acct prof := ∀ k ∈ smrExps, V04shape mode acct 64 (2^k−64) (prof k)` —
  V04general's conclusion at the exhibited sizes, for an exhibited profile table.
* `TargetsProfiles.lean`: new shapes `smr19`, `smr23` (from the SPEC generator
  `g03_params.sm_budgeted(64, 2^k−64, 4, 512, rule="dp", smr=True)`, λ_q = 102, identical in
  both G-4 modes), `decide` checks of `ShapeAdm`, `RSLevel 128`/`RSAux 128` and `TerminalOK {}`
  for both, tables `smrProfile` (factor 1) and `smrProfileFb` (fallback; differs only at 2^24),
  and an `#eval` of the exact budget at every exhibited size, both modes — all `≤ 2^-100`:
  log2 = (16: −100.430/−100.428), (19: −100.766/−100.751), (20: −100.645/−100.618),
  (23: −100.214/−100.060), (24: −100.100/−100.521) [factor 1 / fallback].
  The `H04.Target` / `V04profile` examples updated.
* **G06.md** (not edited — outside my write set): its V04 row should name `RS.V04profile`
  (with `RS.admissibleN … smrExps`) as the proved card, and `RS.V04general` as "not released
  (D4)". Coordinator to apply.

### Non-blocking (REVIEW §4 list)
* P00.W1: pads PINNED to the level-0 pad coins: `placeLevel0 sh.level0 (msg1Of w c.1) (pads0 c h0)`
  with `pads0 c h0 := get_zero_eq_level0 sh h0 ▸ c.2.2.1 ⟨0, h0⟩` (new premise
  `h0 : 0 < sh.levels.length`, holds for admissible shapes).
* P00.W2: σ cell PINNED to SPEC §4 `σ = ρ1·b + ρ2·a`, `a = Ãz(α)`, `b = B̃z(α)`
  (`mleEval (rowTable cs x w .A/.B) α`, `α := frontAlphaOf le_rfl ρ` read from rounds 3..ℓ+2 by
  `ChalView.asField`); this needs the relation, so `P00.W2`/`P00.Target` gain a first explicit
  argument `cs`. New helper defs `P00.frontAlphaOf`, `P00.pads0`.

## 2. Reviewer witnesses re-run against rev 3 (all now FAIL to elaborate, as intended)
* `H04Vacuous.lean`: exit 1 — `h04_target_satisfied_by_satModel` no longer typechecks (the
  satModel part about the contract itself is unaffected).
* `I04False.lean`: exit 1 — `I04_target_false` no longer typechecks (new arity/premises).
* `CharTwoMissing.lean`: exit 1 — `CharP (ZMod 3) 2` / `CharP (ZMod 5) 2` not synthesizable.

## 3. Not applied / left for a decision
1. **Restatement over `P : Params` of I05, I06, S05, P02, P03, P04, M07 (and M02–M05)** — not
   mechanical without breaking integrated frozen checks: `evidence/R00/FrozenCheck.lean`
   lines 40–49 instantiate S05/I05/I06/P02/P03 with `(idx.denote, paramsGeneric.code, …)`, and
   `evidence/M02/FrozenCheck.lean` lines 31–42 instantiate M03/M04/M05/M07/P04 with free
   `(cs, b, sh)`. (A first attempt restating I05/I06/S05/P02/P03 was built and broke R00's
   frozen check; it was reverted.) These targets carry an explicit `[CharP F 2]` instead;
   the free `cs`/`b`/`sh` remain (instantiated at `idx.denote`/`P.code`/`P.shape` by H00/M08).
2. **`R01.resTable`, `M01.stageStart` without `[CharP F 2]`** (see §1): fixing them requires
   `[CharP F 2]` on `Work/R00.lean` `C1leaf_iff_mle`, `switchClaim_iff_start`, `eta_of_start0`
   (or their section) — a Work-module edit outside my brief.
3. **G06.md V04 row** — not in my write set (see §1 D4).
4. `tasks.json` H00/H04 accept-text rulings (REVIEW non-blocking) — coordinator.

## 4. Builds (after the final edit)
See the report; summary: `lake build Bizook.Capstone.TargetsRev2 Bizook.Capstone.TargetsProfiles`
OK; Work F04, I02, I03, V00, C00, C01, C04, R00, V02a, M01, M02 OK; default `lake build` OK.
Frozen checks: C00, C01, C04, F02, F03, F04, F05, F07, I00, I01, I02, I03, M00, M02, M06, V00 pass.
BROKEN (consumer edits needed, verified on scratch copies):
* `evidence/M01/FrozenCheck.lean:142` `¬ G06R2.M01.sm1 (F := ZMod 3)` and `:149`
  `¬ G06R2.M01.Target (F := ZMod 3)` — expected (D5): restate 142 with the sm1 body over ZMod 3
  (verified), delete or restate 148–153 (the target no longer elaborates over ZMod 3).
* `evidence/R00/FrozenCheck.lean:42` `S06.Target paramsGeneric idx0 paramsGeneric.code dec0 …` —
  drop `paramsGeneric.code` (D3/§4 item 1 removes `b`); verified passing with that change.
* `evidence/V02a/FrozenCheck.lean:49` `S06.Target P idx P.code (fun _ => none) …` — drop `P.code`;
  verified passing with that change.

## 5. Signature table (`#check @`, before = `evidence/G06_review/lean/SigDump.out` on rev 2.1, after = the same `SigDump.lean` re-run on rev 3; every changed or new declaration)

#### `G06R2.C05.Target`
- before: `{F : Type} → [Field F] → [Fintype F] → [DecidableEq F] → Bizook.Bsm2.CodeFam F → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → Bizook.Bsm2.CodeFam F → Prop`

#### `G06R2.C05.switchIff`
- before: `{F : Type} → [Field F] → [DecidableEq F] → Bizook.Bsm2.CodeFam F → Prop`
- after: `{F : Type} → [inst : Field F] → [DecidableEq F] → [CharP F 2] → Bizook.Bsm2.CodeFam F → Prop`

#### `G06R2.C06.Target`
- before: `{F : Type} → [Field F] → [Fintype F] → [DecidableEq F] → Bizook.Bsm2.Shape → Bizook.Bsm2.CodeFam F → G06R2.CACounts → ℕ → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → Bizook.Bsm2.Shape → Bizook.Bsm2.CodeFam F → G06R2.CACounts → ℕ → Prop`

#### `G06R2.C06.fold`
- before: `{F : Type} → [Field F] → [Fintype F] → [DecidableEq F] → Bizook.Bsm2.CodeFam F → Bizook.Bsm2.LevelShape → ℕ → ℕ → ℕ → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → Bizook.Bsm2.CodeFam F → Bizook.Bsm2.LevelShape → ℕ → ℕ → ℕ → Prop`

#### `G06R2.H04.ModelFamily128`
- before: `Type 1`
- after: `(absent)`

#### `G06R2.H04.Target`
- before: `G06R2.G4Mode → G06R2.H04.ModelFamily128 → Prop`
- after: `G06R2.G4Mode → ({p q : ℕ} → (P : Bizook.Bsm2.RSParams Bizook.Capstone.Field128 p q) → G06R2.ProverFn Bizook.Capstone.Field128 p q P.shape) → ({p q : ℕ} → (P : Bizook.Bsm2.RSParams Bizook.Capstone.Field128 p q) → G06R2.QueryFn Bizook.Capstone.Field128 p q P.shape) → ({p q : ℕ} → (P : Bizook.Bsm2.RSParams Bizook.Capstone.Field128 p q) → G06R2.ColDecoder Bizook.Capstone.Field128 P.shape.level0.n P.shape.level0.K) → ({p q : ℕ} → (P : Bizook.Bsm2.RSParams Bizook.Capstone.Field128 p q) → G06R2.ClaimFamily Bizook.Capstone.Field128 p q P.shape) → ({p q : ℕ} → (P : Bizook.Bsm2.RSParams Bizook.Capstone.Field128 p q) → G06R2.M02.PsiFn Bizook.Capstone.Field128 p q P.shape) → ({p q : ℕ} → (P : Bizook.Bsm2.RSParams Bizook.Capstone.Field128 p q) → G06R2.M02.CanonFn Bizook.Capstone.Field128 p q P.shape) → Prop`

#### `G06R2.I04.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → Prop`

#### `G06R2.I04.access`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → Prop`

#### `G06R2.I04.agree`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → Prop`

#### `G06R2.I05.Target`
- before: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F sh.level0.n sh.level0.K → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F sh.level0.n sh.level0.K → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`

#### `G06R2.I06.Target`
- before: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F sh.level0.n sh.level0.K → G06R2.ClaimFamily F p q sh → G06R2.Ledger F p → G06R2.CACounts → ℕ → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F sh.level0.n sh.level0.K → G06R2.ClaimFamily F p q sh → G06R2.Ledger F p → G06R2.CACounts → ℕ → Prop`

#### `G06R2.M01.Target`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.M01.frontA1`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.M01.sm1`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.M01.sm23`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.M03.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → ((Fin p → F) → G06R2.Chals F p q sh × Bizook.Bsm2.SimCoins F (Bizook.Bsm2.ell p q) sh → IOPContract.View (Fin p → F) (fun x => F) (Bizook.Bsm2.len p q sh) (Bizook.Bsm2.Rand F p q sh) (Bizook.Bsm2.roundsOf p q sh)) → G06R2.QueryFn F p q sh → G06R2.M02.PsiFn F p q sh → G06R2.M02.CanonFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → [CharP F 2] → {sh : Bizook.Bsm2.Shape} → ((Fin p → F) → G06R2.Chals F p q sh × Bizook.Bsm2.SimCoins F (Bizook.Bsm2.ell p q) sh → IOPContract.View (Fin p → F) (fun x => F) (Bizook.Bsm2.len p q sh) (Bizook.Bsm2.Rand F p q sh) (Bizook.Bsm2.roundsOf p q sh)) → G06R2.QueryFn F p q sh → G06R2.M02.PsiFn F p q sh → G06R2.M02.CanonFn F p q sh → Prop`

#### `G06R2.M04.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → G06R2.M02.ObsFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → [CharP F 2] → {sh : Bizook.Bsm2.Shape} → G06R2.M02.ObsFn F p q sh → Prop`

#### `G06R2.M05.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.M02.ObsFn F p q sh → G06R2.M02.CanonFn F p q sh → (G06R2.Chals F p q sh → (s : Fin sh.levels.length) → Bizook.Bsm2.QueryTuple (sh.levels.get s).t (sh.levels.get s).n) → (G06R2.Chals F p q sh → Bizook.Bsm2.QueryTuple sh.aux.t2 sh.aux.n2) → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → [CharP F 2] → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.M02.ObsFn F p q sh → G06R2.M02.CanonFn F p q sh → (G06R2.Chals F p q sh → (s : Fin sh.levels.length) → Bizook.Bsm2.QueryTuple (sh.levels.get s).t (sh.levels.get s).n) → (G06R2.Chals F p q sh → Bizook.Bsm2.QueryTuple sh.aux.t2 sh.aux.n2) → Prop`

#### `G06R2.M07.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.M02.PsiFn F p q sh → G06R2.M02.CanonFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.M02.PsiFn F p q sh → G06R2.M02.CanonFn F p q sh → Prop`

#### `G06R2.P00.Target`
- before: `{F : Type} → [Field F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → Prop`

#### `G06R2.P00.W1`
- before: `{F : Type} → [Field F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → Prop`

#### `G06R2.P00.W2`
- before: `{F : Type} → [Field F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → Prop`

#### `G06R2.P00.frontAlphaOf`
- before: `(absent)`
- after: `{F : Type} → [Field F] → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → {i : ℕ} → Bizook.Bsm2.ell p q + 2 ≤ i → IOPContract.Seq (Bizook.Bsm2.Rand F p q sh) i → Fin (Bizook.Bsm2.ell p q) → F`

#### `G06R2.P00.get_zero_eq_level0`
- before: `(absent)`
- after: `∀ (sh : Bizook.Bsm2.Shape) (h : 0 < sh.levels.length), sh.levels.get ⟨0, h⟩ = sh.level0`

#### `G06R2.P00.pads0`
- before: `(absent)`
- after: `{F : Type} → {p q : ℕ} → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.Coins F p q sh → 0 < sh.levels.length → Fin sh.level0.m → Fin sh.level0.κ → F`

#### `G06R2.P02.Target`
- before: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`

#### `G06R2.P03.Target`
- before: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`

#### `G06R2.P04.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → ((Fin p → F) → G06R2.Proofs F p q sh → G06R2.Chals F p q sh → Bool) → G06R2.M02.ObsFn F p q sh → G06R2.M02.PsiFn F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → ((Fin p → F) → G06R2.Proofs F p q sh → G06R2.Chals F p q sh → Bool) → G06R2.M02.ObsFn F p q sh → G06R2.M02.PsiFn F p q sh → Prop`

#### `G06R2.Profiles.smr19`
- before: `(absent)`
- after: `Bizook.Bsm2.Shape`

#### `G06R2.Profiles.smr23`
- before: `(absent)`
- after: `Bizook.Bsm2.Shape`

#### `G06R2.Profiles.smrProfile`
- before: `(absent)`
- after: `ℕ → Bizook.Bsm2.Shape`

#### `G06R2.Profiles.smrProfileFb`
- before: `(absent)`
- after: `ℕ → Bizook.Bsm2.Shape`

#### `G06R2.R01.Target`
- before: `{F : Type} → [Field F] → {p q : ℕ} → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Prop`

#### `G06R2.R03.Target`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R03.sumQ`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R04.fold`
- before: `{F : Type} → [Field F] → (μ K : ℕ) → (Fin (2 * μ) → F) → F → (ℕ → (r : ℕ) → (Fin (2 ^ (r + 1)) → Fin K → F) → (Fin (2 ^ (r + 1)) → Fin K → F) → List F → Bizook.Bsm2.FoldMsg F) → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → (μ K : ℕ) → (Fin (2 * μ) → F) → F → (ℕ → (r : ℕ) → (Fin (2 ^ (r + 1)) → Fin K → F) → (Fin (2 ^ (r + 1)) → Fin K → F) → List F → Bizook.Bsm2.FoldMsg F) → Prop`

#### `G06R2.R04.front`
- before: `{F : Type} → [Field F] → (ℓ : ℕ) → ((Fin ℓ → F) → F) → ((Fin ℓ → F) → Fin ℓ → Bizook.Bsm2.FrontMsg F) → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → (ℓ : ℕ) → ((Fin ℓ → F) → F) → ((Fin ℓ → F) → Fin ℓ → Bizook.Bsm2.FrontMsg F) → Prop`

#### `G06R2.R05.Target`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R05.fold`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R05.foldBij`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R05.front`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R05.frontBij`
- before: `{F : Type} → [Field F] → Prop`
- after: `{F : Type} → [inst : Field F] → [CharP F 2] → Prop`

#### `G06R2.R06.Target`
- before: `{F : Type} → [Field F] → [Fintype F] → [DecidableEq F] → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → Prop`

#### `G06R2.R06.alpha`
- before: `{F : Type} → [Field F] → [Fintype F] → [DecidableEq F] → (ℓ : ℕ) → Fin ℓ → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → (ℓ : ℕ) → Fin ℓ → Prop`

#### `G06R2.R06.foldRoot`
- before: `{F : Type} → [Field F] → [Fintype F] → [DecidableEq F] → ℕ → ℕ → ℕ → ℕ → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → [CharP F 2] → ℕ → ℕ → ℕ → ℕ → Prop`

#### `G06R2.R07.I4`
- before: `{F : Type} → [inst : Field F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`

#### `G06R2.R07.I5`
- before: `{F : Type} → [inst : Field F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Prop`

#### `G06R2.R07.Target`
- before: `{F : Type} → [inst : Field F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`

#### `G06R2.R07.comp`
- before: `{F : Type} → [inst : Field F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`
- after: `{F : Type} → [inst : Field F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`

#### `G06R2.R08.Target`
- before: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`

#### `G06R2.R08.eta`
- before: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Bizook.Bsm2.Shape → Prop`

#### `G06R2.R08.lam`
- before: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → Prop`
- after: `{F : Type} → [inst : Field F] → [Fintype F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → Prop`

#### `G06R2.RS.RSAdmissible`
- before: `(absent)`
- after: `ℕ → ℕ → Bizook.Bsm2.Shape → Prop`

#### `G06R2.RS.V04profile`
- before: `G06R2.G4Mode → Bizook.Bsm2.TerminalAcct → ℕ → ℕ → Bizook.Bsm2.Shape → Prop`
- after: `G06R2.G4Mode → Bizook.Bsm2.TerminalAcct → (ℕ → Bizook.Bsm2.Shape) → Prop`

#### `G06R2.RS.V04shape`
- before: `(absent)`
- after: `G06R2.G4Mode → Bizook.Bsm2.TerminalAcct → ℕ → ℕ → Bizook.Bsm2.Shape → Prop`

#### `G06R2.RS.admissibleN`
- before: `(absent)`
- after: `(ℕ → ℕ → Bizook.Bsm2.Shape) → List ℕ → Prop`

#### `G06R2.RS.smrExps`
- before: `(absent)`
- after: `List ℕ`

#### `G06R2.S05.Target`
- before: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F sh.level0.n sh.level0.K → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`
- after: `{F : Type} → [inst : Field F] → [DecidableEq F] → {p q : ℕ} → [CharP F 2] → Bizook.Capstone.Generic.ConstraintSystem F p q → {sh : Bizook.Bsm2.Shape} → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F sh.level0.n sh.level0.K → G06R2.ProverFn F p q sh → G06R2.QueryFn F p q sh → G06R2.ClaimFamily F p q sh → Prop`

#### `G06R2.S06.Target`
- before: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → Bizook.Bsm2.SparseIndex F p q → Bizook.Bsm2.CodeFam F → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → G06R2.Ledger F p → G06R2.ClaimFamily F p q P.shape → G06R2.CACounts → ℕ → Prop`
- after: `{F : Type} → [inst : Field F] → [inst_1 : Fintype F] → [inst_2 : DecidableEq F] → [inst_3 : CharP F 2] → {p q : ℕ} → (P : Bizook.Bsm2.Params F p q) → Bizook.Bsm2.SparseIndex F p q → G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K → G06R2.ProverFn F p q P.shape → G06R2.QueryFn F p q P.shape → G06R2.Ledger F p → G06R2.ClaimFamily F p q P.shape → G06R2.CACounts → ℕ → Prop`

