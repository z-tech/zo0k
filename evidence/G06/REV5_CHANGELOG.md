# G06 TargetsRev2 — revision 5 change log

Date 2026-11-20. Sole writer: rev-5 worker (delegated by the coordinator). Trigger: P03 obstruction
(`evidence/P03/CLOSURE.txt`, `Bizook/Capstone/Work/P03.lean` `p03_target_false`, `p02_target_false`):
the frozen P02/P03 targets left the shape `sh` free with only `UHyps b sh`, and are FALSE at the
no-level shape `shE = ⟨[], ⟨κ2 := 0, n2 := 4, rad2 := 0, t2 := 1⟩⟩`, `p = q = 0`, identity code.

Files written: `Bizook/Capstone/TargetsRev2.lean`, `evidence/G06/TargetsRev2.rev4.lean` (backup of
rev 4, sha `c2f50771…afcc`, the sha recorded in `evidence/P03/sha256.txt`), `evidence/G06/SHA256SUMS.rev5`,
this file. `TargetsProfiles.lean` was audited and NOT changed (it has no free-shape target).
`InterfacesRev2.lean`, `G06.md`, `tasks.json`, Work modules and other evidence were NOT edited.

Statement-level edits only. No target is proved, and there is no `sorry` or `axiom`. Three sanity
`example`s were added.

## 1. Choice of premise

`Adm p q sh` (`InterfacesRev2.lean:145`, `2 ≤ p + q ∧ ShapeAdm (N1 p q) sh`). This is exactly the
field `P.adm : Adm p q P.shape` that the consumers H00/S01/M08 have, so they discharge it as
`P.adm` with no projection. It is the strongest available interface admissibility, so the edited
targets are the weakest that consumers still accept. The `2 ≤ p + q` part is not needed by the
counterexamples, but it costs consumers nothing. (The in-flight `Work/P02.lean` header already
assumes "rev 5: premises `Adm p q sh`, `UHyps b sh`".)

## 2. Edits

| target | edit | reason |
|---|---|---|
| `P02.Target` | `Adm p q sh →` before `UHyps b sh →` | FALSE without it: Lean `P03.p02_target_false` (η round `r = ℓ+4 = 4`: `⟨V1,σ1⟩ = 0` because `K0 = 0`, `D2 = some f2` forces `f2 = 0`, but `µ = 1`) |
| `P03.Target` | `Adm p q sh →` before `UHyps b sh →` | FALSE without it: Lean `P03.p03_target_false` (blinder round `r = 5`: `W1` cannot carry the front-mask constant, so `C_γ` fails). The honest argument needs `levels ≠ []`, `Level0Adm` (R07.comp) and `StepAdm` (C09.pairNext/placeNextInv). |
| `P04.Target` | `Adm p q sh →` before `∀ x w c ρ, cs.Sat x w →` | FALSE without it (paper argument, §3.1). The read blinder cell `µ'` differs between the honest transcript and `Ψ(obs)` whenever the honest blinder-round claim fails, which is P03's failure. |
| `M05.unif` (so `M05.Target`) | `Adm p q sh →` before `PADHyps b sh →` | FALSE without it (paper argument, §3.2). A level with `κ < t` satisfies `PADHyps` vacuously, and its read rows leak `w`. Only `unif` changed. `rows`, `w2` and `responses` are structural and hold for every shape. |
| header docstring | "Revision 5" paragraph | records the above and the unedited M07 |
| Sanity `Concrete` | `¬ ShapeAdm (N1 0 0) ⟨[], ⟨0,4,0,1⟩⟩` (`decide`), `¬ Adm 0 0 ⟨[], ⟨0,4,0,1⟩⟩`, `Adm 1 1 paramsGeneric.shape` | regression: the P03 shape is excluded, and the premise is satisfiable at the generic profile |

## 3. Counterexample arguments (paper, for the targets without a Lean refutation)

### 3.1 P04 at the P03 instance
`shE`, `idCode`, `p = q = 0`, coins `c0`, challenges `ρ0` (`γ = 1`), `cs` arbitrary (`Sat` is vacuous).
The verifier reads the blinder string's `µ'` cell (one of M02's `derivedCells = t_{S−1} + t2 + 1`).
- Honest (`P00.muPrimeH`): `µ' = ⟨g_a,k'⟩ + ⟨g2,σ2⟩ = 0` (P03 CLOSURE: `G_a = G2 = Enc(0)`, `µ' = 0`).
- `Ψ(obs)` (`M02.muPrime`): `⟨u_a,k'⟩ + ⟨u2,σ2⟩ − γ·run`. Here `u_a` has length `NS = 0`, `u2 = g2 + γ f2 = 0`, and `run = µ = 1`, so the value is `−1 = 1`.

In general, `muPrime − muPrimeH = γ·(⟨v,k'⟩ + ⟨f2,σ2⟩ − run)`. It vanishes for all `γ` exactly when
the honest blinder-round claim holds, which is P03's claim. So P04's read equality fails wherever
P03 fails. M02 is integrated and unchanged.

### 3.2 M05.unif (and M07) at a `κ < t` level
`p = 0`, `q = 1`. One level `⟨μ 0, B 1, κ 0, C 0, n 1, rad 0, t 1⟩`, aux `⟨κ2 0, n2 ≥ K2, rad2 0, t2 0⟩`,
identity generator. `PAD` at `padLen = 0` is vacuous (`r ≤ 0`, target `Fin 0 → F`), so
`PADHyps` holds. `Adm` fails in several clauses, but the clause that matters is `LevelAdm`'s `t ≤ κ`:
a read row with no pad coverage.
- By the integrated `P00.W1`, `W1`'s only cell is `placeLevel0 … (msg1Of w M)` at body position 0, which is `w_0`.
- `M02.coreOf` puts that cell in the level-0 row block of `SimCoins`.
- At `w = 0` the coordinate is constantly 0, while under `prob` over `SimCoins` it is uniform.
- `ev := (row = 0)` gives `1 ≠ 1/|F|`.

`M07` fails for the same reason: take `cs` with all-zero matrices so every `w` satisfies it, and a
`test` that reads that W1 cell. M07 also fails at the P03 instance through the `µ'` cell of §3.1.

## 4. Audit of every other free-`{sh}` / free-`b` target (no edit)

| target | verdict |
|---|---|
| `M07.Target` | FALSE without admissibility (§3.2, §3.1). **NOT edited**: the integrated `evidence/M03/FrozenCheck.lean` (lines 38–46) pins `M07.Target cs b prover verifier (psi b cs) canon = (PADHyps b sh → …)` by `rfl`, so adding a premise breaks an integrated FrozenCheck. **Coordinator decision needed:** either (a) add `Adm p q sh →` and have M03's FrozenCheck example updated, or (b) leave M07 false and let M08 (over `P : Params`) not consume it. |
| `M03.Target` | slot pin `sim = simOf …`, true for every shape |
| `M04.*` (integrated) | structural coin-shift identities, true for every shape; untouched |
| `M02.qSpec/canonSpec` (integrated) | proved for every shape (`Work/M02.lean`) |
| `P00.*` (integrated) | definitional prover facts, W1 carries `0 < levels.length`; untouched |
| `P01.Target` | read discipline and HYP-RP; `Work/P01.lean` proves it for every shape |
| `I05.Target` | `afterProver x 0 … = false` is the `else false` branch of `nativeState`, true for every shape |
| `S05.Target` | `TerminalLaw` for `chainBad C` is a telescoping argument (`C k` = decision, `bad 0 = C 1`), shape-independent |
| `I06.Target` | soundness chain under `CodeHyps` and `DC`. No counterexample found. Degenerate layouts lose information, which hurts completeness, not soundness. At the no-level shape the η polynomial keeps its `η²λ²R` coefficient (I4 with `K0 = 0`), and a `StepAdm` failure at a switch still leaves the ζ-spot-check against `Fs` (bound `≤ (zeros/n)^t + 1/|F|`, with `zeros ≤ n−2rad−1 ≤ A` under U). Left unchanged. CAVEAT: the natural proof route uses leaves whose frozen statements carry `Level0Adm` (R08.eta) or `StepAdm` (C06.switch). An I06 worker should report if it needs `Adm`. Adding it would not break any integrated check (R00 FrozenCheck only builds `: Prop`). |
| `S00.Target` | `inv1/inv4/inv4σ1` quantify internally; `I02.order` is proved for every shape (integrated I02) |
| `C06.Target` | `switch` already carries `StepAdm`; `fold/gamma/term` take explicit code premises; true for every shape |
| `I02/I03` (integrated) | proved for every shape |
| `R07/R08` (integrated) | already carry `Level0Adm` where needed |
| `S01–S04, S06, V01–V03, H00, I04, C07, M08, P05` | over `P : Params` (carry `P.adm`) |
| `TargetsProfiles.lean` | no free-shape targets; unchanged |

## 5. Validation

- `lake build Bizook.Capstone.TargetsRev2 Bizook.Capstone.TargetsProfiles`: success.
- `lake build Bizook.Capstone.Work.{F04,I02,I03,V00,C00,C01,C02,C03,C04,C05,C08,C09,R00,R01,R02,R03,R04,R05,R06,R07,R08,M01,M02,M03,M04,P00,V02a}`: success.
- `lake env lean evidence/<m>/FrozenCheck.lean` and `evidence/<m>/Audit.lean` for each of those 27 modules: all exit 0, with no error lines.
- Regression: `lake build Bizook.Capstone.Work.P03` now FAILS, as intended. In `p03_target_false` (line 289) and `p02_target_false` (line 365), `hT uhyps_idCode` no longer typechecks, because the first premise is now `Adm 0 0 shE`, which is false (`¬ Adm 0 0 ⟨[], ⟨0,4,0,1⟩⟩` is a sanity example). `evidence/P03/FrozenCheck.lean` is expected to fail for the same reason. Work/P03 is not integrated and was not edited.
- Side effect: the failed `lake build Bizook.Capstone.Work.P03` removed `P03.olean`, so `lake env lean evidence/P03/FrozenCheck.lean` now stops with "object file … P03.olean does not exist". The rev-4 obstruction record is still documented by `evidence/P03/*.out`, which were built against `evidence/G06/TargetsRev2.rev4.lean`.
