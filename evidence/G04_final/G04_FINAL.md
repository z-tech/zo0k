# G04 final: contract-transfer route and extractor access for `B^sm[Σ]` (SPEC v3.2, LAY-DP)

Gate G04 ("Freeze contract-transfer route and extractor access"), 2026-11-19. **Revision 2 of this draft.** It is
updated to SPEC **v3.2** at the coordinator's request after G03 was integrated. §11 lists exactly what changed
against revision 1 (written against v3.1).

**Status.** This is evidence for the coordinator to integrate G04. It freezes nothing by itself. It changes no
contract, target, interface, ledger or spec. It proposes no competing construction and decides no user-level item.

Evidence classes:
- **[EST]**: audited Lean (G01 ledger or an integrated task);
- **[EST-local]**: local `Upstreaming` lemmas audited in peer evidence;
- **[LEAN-scratch]**: `lake env lean` exits 0 with standard axioms only; not a repo module;
- **[PAPER]**: a written derivation;
- **[REV-sm]**: the independent small-mask review, as folded into SPEC v3.2 §9.R;
- **[COMP]**: a toy-field regression or an exact-rational profile computation; never a proof.

---

## 0. Bottom line

1. **Route: R2 for `B^sm[Σ]` with layout LAY-DP.** The verifier state and the extractor are native to the Review
   contract. Library mathematics (Mathlib, ArkLib, z-lean, integrated I00/I01) enters only through fixed-prefix
   counting, probability and decoder lemmas. No ArkLib `rbrKnowledgeSoundnessWith` certificate is transferred, and
   none exists for this construction (§6).

2. **Extractor: `E_B` of SPEC v3.2 §7.3.** It decodes `Π_1 = W1` column by column with an explicit unique decoder
   (FAIL branch, explicit `deg < K0` check, common-agreement check), then applies the **LAY-DP** projection
   `wpart`. That projection takes the column bodies `V_c[0,B_0)` followed by the carried overflow
   `V_c[B_0+κ0, K0)`, and keeps the first `q` cells.
   - It reads no challenge, no coin (`C := Unit`) and no string other than `Π_1`. It never consults `R`.
   - **Agreement with the analysis decoder** is Lean-checked in abstract form: on every word,
     `E_B = dec^{m0}_{δ0}.elim 0 wpart` (`G04Final.extractCore_eq_anaDec`). It holds for **any** `wpart`, so the
     LAY-DP change does not touch it.
   - **The LAY-DP `wpart` itself** is now Lean-checked: it inverts the LAY-DP placement on the first `q` message
     cells **for every pad value**, so it never reads a pad (`G04FinalDP.wpartDP_layout`,
     `wpartDP_pad_independent`).

3. **State function: the native claim-chain state** `nativeState(chainBad C)`, with `Valid :⇔ cs.Sat x (E_B Π)` and
   the v3.2 claim chain (§4).
   - It is false before the first challenge, for every statement.
   - Round 1 pays for extraction. Every later round is a local transition.
   - `full` holds automatically.

4. **Named target for G06** (§7). `KnowledgeSoundWith π R κ C E S` is definitionally the body of
   `IOP.KnowledgeSound` (`Iff.rfl`, Lean-checked).
   - It elaborates against the real `Generic.Candidate` and implies `Targets.knowledgeFor` unchanged.
   - `G04Final.knowledgeSoundWith_EB_of_claimChain` concludes the **named** target for `E_B`.
   - **Citation fix for SPEC v3.2 §8.4.** That section still cites `knowledgeSound_of_claimChain`, which concludes
     only the existential predicate. It should cite the named versions instead (§7).

5. **Mismatch ledger.** All 24 mismatches between the ArkLib/z-lean extractor notions and Review map to
   I02–I07 or S04–S06 (one to G06), with exact lemma names (§5). None is an obstruction.

6. **What remains open.** Everything protocol-specific is [PAPER] (+[REV-sm], +[COMP]) and has a named producer (§9).
   The D-4 adapter scope stays at user/policy level. G04 does not depend on how D-4 is answered: any per-column
   decoder that satisfies decoder completeness plugs in.

---

## 1. Inputs (sha256 at reading)

| object | path | sha256 |
|---|---|---|
| **SPEC analysed: v3.2 (G03 integrated, per coordinator)** | `evidence/G03/SPEC.md` | `425ca711a5cbd16d8416ce87fb273ba5eb1bdfcccf4d3df1bbb8ae4a266d991a` |
| previous SPEC (revision 1 of this draft) | `evidence/G03/SPEC_v3.1_archived.md` | `9e92a2cd…acef` |
| small-mask review (folded into SPEC §9.R) | `evidence/G03_smallmask_review/REVIEW.md` | `8ffc15f5…f03f5f` |
| handoff (all addenda) | `evidence/HANDOFF_TECH_LEAD.md` | `38a4258e…eb7bc` |
| scaffold guide and scope | `Bizook/Scaffold/README.txt`, `SCOPE_UPDATE.txt` | `b43a56e3…9a8a` / `f60ce46e…b315` |
| ledger (cards G04, I02–I07, S04–S06, E03, B01, C07, P01, R09, C01/C03/C05/C06, F04) | `Bizook/Scaffold/tasks.json` | `00676fd8…246f` (at first reading) |
| G04 dossier and scratch | `evidence/G04_prep/DOSSIER.md`, `NativeRoute.lean`, `FactorizationTransfer.lean` | `799ce8da…3173`, `7ccfc81c…5466`, `60a47c2f…e92e` |
| soundness (small mask, full mask) | `evidence/G03_recursive_soundness/SOUNDNESS_SMALLMASK.md`, `SOUNDNESS.md` | `0e052af3…0886`, `db5d4a77…19a3` |
| scratch Lean | `…/ChainLaw.lean`, `SmallMask.lean`, `SmallMaskSchedule.lean`, `SourceAudit.out` | `afd19558…50b9`, `480e4221…7d60`, `8f486ce7…0758`, `2001497a…feab` |
| contract (frozen) | `Review/IOPContract.lean` | `1d8c608a…6402` |
| targets | `Review/ProofTargets.lean`, `Bizook/Capstone/GenericTargets.lean` | `207dedc4…324c`, `d2963614…cf69` |
| I01 (integrated) | `Bizook/Capstone/Work/I01.lean` | `afff69c5…05ea` |
| G01 ledger | `evidence/G01/REUSE_LEDGER.txt` | `d63dc6b0…fb30` |
| pins | ArkLib `51a35e41` (`.lake/packages/Arklib` HEAD), z-lean `d6202f1f`, mathlib `56a00585`, Lean 4.35.0 | – |

**SPEC v3.2 sections this draft depends on:**
- §2.1–§2.2: `K_s = B_s + κ_s + C_s`, A-radius with the padded `K`, A-layout, A-fold;
- §3.3: LAY-DP;
- §4: `σ1` placed by LAY-DP, INV-1;
- §5: SM1, the switch, the blinded terminal;
- §5.INV: INV-1 to INV-7;
- §6: the round table;
- §7.2: the read list and decision;
- §7.3: `E_B` and `wpart`;
- §8: claims, bounds and the named target;
- §13.1: profile values.

A later change to any of these reopens the matching section here.

---

## 2. Allowed extractor inputs

The contract fixes the type `E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit`, with
`∃ C [Fintype C] [Nonempty C]` outermost. The coins `c` are uniform on `T × Rand (n+1) × C` and independent of the
malicious coins and of the fresh challenge.

| input | allowed by the contract | used by `E_B` |
|---|---|---|
| statement `x` (public input `Fin p → F`) | yes | no (the output does not depend on `x`) |
| all `k` proof strings, every cell, including cells the verifier never reads and strings `P₂` writes after `ρ_{n+1}` | yes | **only `Π_1`** (`m0·n0` cells) |
| independent coins `c ∈ C` (finite, nonempty, fixed before `x`, shared by all rounds) | yes | `C := Unit` |
| any challenge (`ρ_1..ρ_n` chosen by `P₁`, the fresh `ρ_{n+1}`, later challenges that are never sampled) | **no** (absent from the type) | – |
| round index `n`, `aux`, malicious coins `T`, query positions or answers, output witness, query logs, failure (`OptionT`), rewinding, oracle access to the prover | **no** | – |
| the relation `R`/`cs` (witness search) | the type allows it; **policy forbids it** (dossier F5; I04/E03/B01 hints) | **no** |

**Why the policy must be frozen as a named definition.** [LEAN-scratch]
`G04Prep.knowledgeSound_of_soundness_searchExtractor` shows that plain RBR soundness plus a witness-searching `E`
already yields the existential `KnowledgeSound`. Only a target that names `E` enforces extraction from proof strings
(§7).

**What the contract forces.** [LEAN-scratch] `afterProver_zero_eq_false`: every state is false after `Π_1`, for every
statement. Round 1 must therefore pay for extraction from `Π_1` against every continuation. `W1 = Π_1` carries the
witness in its LAY-DP bodies (and overflow, if any), committed before `τ`.

---

## 3. The extractor `E_B` (SPEC v3.2 §7.3)

### 3.1 Definition

```
E_B(x, Π, ()):  reads ONLY Π_1 = W1 (cells x·m0 + c); no challenges, no coins, no relation
  for c < m0:  y_c := (Π_1[x·m0 + c])_{x<n0}
               f_c := UniqueRSDecode(L_0, y_c, K0, e)    // FAIL branch; explicit check deg f_c < K0
  if any FAIL, or |{x : ∀c, f_c(L_0(x)) = y_c[x]}| < need:  return 0      // need = ⌈n0(1−δ0)⌉
  V_c := NovelCoefficients(f_c)                                         // V_c ∈ F^{K0}, K0 = B_0 + κ0 + C_0
  msg1 := concat_c V_c[0, B_0)  ‖  concat_c V_c[B_0+κ0, K0)             // LAY-DP: bodies, then carried overflow
  return msg1[0..q)                                                     // wpart
```

- **Radius.** `e` is any integer with `⌊δ0n0⌋ ≤ e` and `2e < n0 − K0 + 1`. INV-4 (`2δ0n0 ≤ n0 − K0` with the padded
  `K0`) makes `e = ⌊δ0n0⌋` admissible.
- **Decoder.** The Lean instance is Berlekamp–Welch; the B01 algorithm is Gao.
- **Pads.** `wpart` never reads the pad block `V_c[B_0, B_0+κ0)`.

**Level-0 parameters in Profile SM v3.2** ([COMP], SPEC §13.1; `(m0, B_0, κ0, C_0, K0, n0, t0)`):

| `N` | level-0 parameters | where the witness sits |
|---|---|---|
| `2^16` | `(16, 4096, 123, 0, 4219, 2^15, 123)` | `q = N − 64 < m0B_0`: bodies only |
| `2^20` | `(16, 65536, 123, 0, 65659, 2^19, 123)` | bodies only |
| `2^24` | `(16, 1048576, 125, 1, 1048702, 2^23, 125)` | bodies only. `N1 − m0B_0 = 9` tail cells overflow into the carried region, and `wpart` does not need them. |

The general `wpart` covers witnesses that reach the overflow, because LAY-DP requires `m0(B_0+C_0) ≥ N1 ≥ q`.

### 3.2 Analysis decoder versus explicit decoder

| object | where it appears | definition |
|---|---|---|
| `dec^{m0}_{δ0}(W1)` (analysis decoder, Classical) | **only inside claims** (`D1`); never in `E_B` | the unique `V` with `Close^{m0}_{δ0}(Enc^{m0}V, W1)`, else `none` |
| `decCol` (explicit decoder) | inside `E_B` | BW/Gao, then the degree check, then `NovelCoefficients` |
| `dec_2(W2)`, `dec(O_s^{(j)})` at padded `K_s = B_s+κ_s+C_s`, `dec(G_a+γF_{S−1})`, `dec(G2+γW2)` | **only inside claims** | analysis decoders of other strings; `E_B` never sees them |

### 3.3 Agreement: Lean-checked, abstract and LAY-DP

**`evidence/G04_final/NamedExtractor.lean` Part E** (standard axioms) works with an arbitrary `wpart`:
- **`extractCore_of_anaDec_some` (AGR).** If decoder completeness holds,
  `(DC) ∀ v z, colDist enc v z ≤ e → decCol z = some v`, and `n ≤ need + e`, then
  `anaDec enc need y = some V → extractCore … y = wpart V`.
- **`extractCore_eq_anaDec`.** On every word, `extractCore decCol enc need wpart dflt y = (anaDec enc need y).elim dflt wpart`.
- **`round1_of_anaDec`.** Round 1 may be stated about the analysis decoder, and AGR transfers it to the explicit
  `E_B`.

**`evidence/G04_final/WpartDP.lean`** (new in revision 2; axioms `[propext, Quot.sound]`) checks the LAY-DP
projection itself:
- `layoutN m B κ C msg pad c i` is the LAY-DP level-0 coefficient (body / pad / carried, as in SPEC §3.3).
- `wIdx` is `wpart`'s read position: `t ↦ (t/B, t%B)` if `t < m·B`, else `((t−mB)/C, B+κ+(t−mB)%C)`.
- `wpartDP` is SPEC §7.3's `wpart` on `V : Fin m → Fin K → F`, which is exactly the type `extractCore` consumes.
- **`wpartDP_layout`.** If `K = B+κ+C`, `q ≤ m(B+C)` and `V` is the LAY-DP layout of `(msg1, pads)`, then
  `wpartDP … V t = msg1[t]` for every `t < q` and **every** pad value.
- **`wpartDP_pad_independent`.** Two messages that differ only in their pads have the same `wpart`.

**Instantiation for `B^sm`** ([PAPER] map; the formal work belongs to C07/I04):

| abstract | concrete (v3.2) |
|---|---|
| `n, m, K` | `n0, m0, K0 = B_0 + κ0 + C_0` |
| `enc v x` | `Enc_{d0,K0}(v)[x] = eval(Σ_i C(v_i)·basis(β,d0,i)) (L_0 x)`, with affine `L_0 = β_{d0} + span(β_{<d0})` (INV-7) |
| `need`, `e` | `⌈n0(1−δ0)⌉`; `e ∈ [⌊δ0n0⌋, ⌊(n0−K0)/2⌋]`, so `n0 ≤ need + e` |
| `decCol z` | `match BerlekampWelch.decoder e K0 L_0 z with some p => if p.natDegree < K0 then some (NovelCoefficients p) else none \| none => none` |
| DC | [EST] ArkLib `BerlekampWelch.decoder_eq_some` (hyps `2e < n−k+1`, `k ≤ n`, `Injective ωs`, `natDegree p < k`, `Δ₀ ≤ e`, `NeZero n`), plus [EST-local] `NovelBasis.message_natDegree_lt` and `FFT.affine_domain_injective` (O1), plus a **new** left-inverse lemma `NovelCoefficients (Σ C v_i·basis_i) = v` (from `FFT.message_polynomial_injective` + `NovelBasisRank.prefix_span_degreeLT`) |
| `wpart`, `dflt` | `G04FinalDP.wpartDP m0 B_0 κ0 C_0 K0 q`; `0` |
| `rows : Π_1 ↦ y` | `y x c := Π_1[x·m0 + c]` (row-major; I03 cell map) |

**New consistency obligation under LAY-DP** (I04/I05 with R07). The round-1 claim `C_1` uses
`w' := wpart(D1)`, and the batching vector `σ1` (SPEC §4) is "placed by LAY-DP exactly where `W1` places `msg1`".
For `Valid` and the front-end claims to talk about the same witness, both must use **one** frozen index map:
- `wIdx` for the `q` witness cells;
- its extension to all `N1` message cells for `σ1`.

G05 should publish the index map once (SPEC O11 lists `wpart` among the Lean encodings). Under v3.1 the pad-first
suffix made this trivially consistent. Under LAY-DP it is a definitional fact to state.

**Facts about the decoder:**
- **The explicit degree check is load-bearing for exact equality.** ArkLib exports no lemma
  `decoder = some p → natDegree p < k`. In the abstract form, `decCol` returns a message vector, so the degree check
  and the coefficient conversion are part of `decCol`.
- **The common-agreement check is needed for exact equality, not for AGR.** The radius window is load-bearing:
  `e < ⌊δ0n0⌋` breaks AGR ([COMP] `rs_checks` X1d).
- **Computability is not a G04 premise.** ArkLib's `decoder` is noncomputable (`linsolve` uses `Classical.choose`).
  Any decoder satisfying DC substitutes; that is the D-4 adapter question, which stays user/policy-level (SPEC
  §19.2).

### 3.4 Access lemmas: Lean-checked

`NamedExtractor.lean` Part D (axioms `{propext}`). Here `firstMessageExtractor π D hk := fun x pfs _ => D x (pfs ⟨0,hk⟩)`,
and `EB` is `firstMessageExtractor` composed with `rows` and `extractCore`.
- **`firstMessageExtractor_glue`.** For every `n`, every malicious prefix and every continuation,
  `E x (pf.glue rest) c = D x (pf ⟨0,_⟩)`.
- **`firstMessageExtractor_congr`.** Equal `Π_1` gives equal output, whatever the other strings and coins.

### 3.5 Cost (for B01; E03 optional)

The extractor is deterministic and does no search:
- `m0` column decodings, `O(n0²)` each with Gao or `O(n0³)` with BW;
- an `O(m0·n0)` agreement check;
- an `O(m0·K0 log K0)` conversion to novel-basis coefficients;
- `O(q)` for `wpart`, an index map;
- `m0·n0` input cells read.

This is paper-level (SPEC §7.3 and §12.5).

---

## 4. State, prefix states, continuations, extraction, observations and errors for `B^sm` (v3.2)

### 4.1 Review round schedule (SPEC v3.2 §6; unchanged from v3.1)

- `k = ℓ + 5 + Σ_sμ_s + S`, [LEAN-scratch] twice: `G03RS.SmallMaskSchedule.length_schedule` and the reviewer's
  `G03SMR.smallmask_rounds_eq`.
- Profile SM v3.2: `(S, k) = (2, 31)`, `(3, 40)`, `(4, 49)` at `N = 2^16`, `2^20`, `2^24`.
- Round positions:
  - fold `(s,j)` is round `ℓ+4+Σ_{s'<s}(μ_{s'}+1)+j`;
  - switch `s` is round `ℓ+4+Σ_{s'<s}(μ_{s'}+1)+μ_s+1`;
  - the blinder round is `k−1`, the terminal round is `k`.
- Outside `1..k`, `len`/`Rand` are `0`/`PUnit`.
- Challenges are uniform on finite nonempty products, with zero allowed. Queries are drawn with replacement (INV-6).

| round | string (cells) | challenge |
|---|---|---|
| 1 | `W1` (`m0n0`, LAY-DP columns) | `τ ∈ F^ℓ` |
| 2 | `µ̃` | `ε ∈ F` |
| `2+j` | `(c_{j,0},c_{j,2},c_{j,3})` | `α_j ∈ F` |
| `ℓ+3` | `W2` (`n2`; pad-first; aux plus every fold-mask coin) | `λ ∈ F` |
| `ℓ+4` | `(T,U)` | `η ∈ F` |
| fold `(s,j)` | `(c0,c2)` | `θ_{s,j} ∈ F` |
| switch `s<S−1` | `O_{s+1}` (`m_{s+1}n_{s+1}`; LAY-DP: body ‖ pads ‖ carried) | `(Q_s ∈ (Fin n_s)^{t_s}, ζ_s ∈ F^{t_s})` |
| `k−1` | `G_a ‖ G2 ‖ µ'` | `γ ∈ F` |
| `k` | `u_a ‖ u2` (`N_S + K2`) | `(Q_{S−1}, S2)` |

### 4.2 Claim chain `C_r` (SPEC v3.2 §8.2)

`C_r` is a total Boolean function of `(x, Π_1..Π_r, ρ_1..ρ_r)` on arbitrary strings. Throughout,
`D1 := dec^{m0}_{δ0}(W1)` and `D2 := dec_2(W2)`; `D2` includes the decoded mask coins `M'_s`. `w' := wpart(D1)` uses
the LAY-DP `wpart`.

| `r` | claim `C_r` |
|---|---|
| 1 | `D1 ≠ none ∧ res̃_{x,w'}(τ) = 0` |
| 2 | `D1 ≠ none ∧ Σ_b Q'(b) = µ̃` |
| `2+j` | `D1 ≠ none ∧ Σ_b Q'(α_{≤j},b) = run_j` |
| `ℓ+3` | `D1,D2 ≠ none ∧ Φ'(λ) = 0` |
| `ℓ+4` | `C_η :≡ D1,D2 ≠ none ∧ ⟨D1,σ1⟩+⟨D2,σ2⟩ = µ`, which is `D_{0,0}` (stage start; INV-1, SM1, uniqueness) |
| fold `(s,j)` | `D_{s,j} :≡ D2 ≠ none ∧ ∃v Close^{m_s/2^j}_{δ_s}(Enc v, O_s^{(j)}) ∧ PS_{s,j}(v) = run_{s,j}` |
| switch `s` | **padded switch claim** (SMR-C5): `D_{s+1,0} :≡ D2 ≠ none ∧ ∃V Close^{m_{s+1}}_{δ_{s+1}}(Enc V, O_{s+1}) ∧ ⟨V, LAY-DP(k'+Σ_qζ_qBas_s(Q_q), zero pads)⟩ + c'_{s+1} = run + Σ_qζ_qz_q`. Pad cells of `V` are unconstrained (INV-4). |
| `k−1` | `C_γ :≡ ∃v_a v2, Close_{δ_{S−1}}(Enc v_a, G_a+γF_{S−1}) ∧ Close_{δ2}(Enc_2 v2, G2+γW2) ∧ ⟨v_a,k'⟩+⟨v2,σ2⟩ = µ'+γ·run`. Here `F_{S−1} := Σ_c eqw(θ_{S−1})_c·col_c(O_{S−1})`, single-column by INV-5. |
| `k` | `C_k :≡ π.decision x Π ρ` |

Notes on the chain:
- **Stage start.** `D_{s,0}` is the unmasked claim `⟨v,k^{(s,0)}⟩ + c'_s = run` for every decoded mask, by SM1. This
  is [LEAN-scratch] `stage_sum` and, independently, the reviewer's `G03SMR.stage_start_mask_plus_constant`.
- **Stages with `μ_s = 0`** have no mask and no tail coin. Their `D_{s,0}` is also the stage's last claim.
- **Bad events.** `bad_0 := C_1` and `bad_j := ¬C_j ∧ C_{j+1}` ([LEAN-scratch] `chainBad`).
- **Far or malformed objects.**
  - A far `W1` is first charged at the first stage-0 fold (interleaved CA).
  - A far `W2` is first charged at `γ`.
  - A far `O_{s+1}` makes the switch's bad event empty.
  - Arbitrary pads, carried tails and decoded mask cells are absorbed by INV-2, INV-4 and SM1.

### 4.3 Prefix states

The state is `nativeState π R D (chainBad C) hk (terminalLaw_of_chain π R D hk C hlast)`, with
`D := fun _ p => extractCore … (rows p)`. It is fully defined: `hlast` holds by `rfl`, since `C_k :≡ decision`.

- `afterVerifier x i Π ρ = [0<i] ∧ (Sat(x, E_B Π_1) ∨ ∃ j<i, bad_j)`.
- `afterProver x i` is the same expression on the `(i+1)`-string prefix.
- **empty** and the first-round law hold for every statement (consistent with `afterProver_zero_eq_false`).
- **proverMoves** is proved generically inside `nativeState`.
- **full** follows from `terminalLaw_of_chain` plus HYP-RP (the actual `Query` verifier's bit equals the §7.2
  decision).

### 4.4 Continuations

`P₂` writes `Π_{n+2..k}` from `(aux, ρ_{n+1})`. Those strings enter the event only through `E_B`, and
`firstMessageExtractor_glue` removes them. Claims take only the `r`-prefix, by type.

### 4.5 Extraction

Round 1 is the only place `R` enters:
- `D1 = none` makes `C_1` false.
- Otherwise `E_B = wpart(D1) = w'` by AGR. Then `¬Sat(x,w')` gives a nonzero residual ([EST] F03
  `sat_iff_residualMLE_eq_zero`; F07), and the claim holds with probability at most `ℓ/|F|` ([EST] Mathlib
  `MvPolynomial.schwartz_zippel_totalDegree`, with R02 for MLE-nonzero).

Every round `r ≥ 2` is local: `C_{r−1} = false → Pr[C_r] ≤ κ_r` ([LEAN-scratch] `hbound_of_chain`).

### 4.6 Oracle observations

- Claims and `E_B` read full strings. These are analysis objects, which the contract allows.
- The verifier is the §7.2 read list through `Query.run`.
  - HYP-RP: its decision is the §7.2 decision on arbitrary strings.
  - HYP-EQW: each `z_q` equals `F_s[Q_q]`.
  - Both are consumed by SW and TERM.
- Per-level budgets (`|set Q_s| ≤ κ_s`) and INV-7 (affine offset) are **privacy** hypotheses. Soundness and
  extraction do not use INV-7 beyond A-domain, which DC needs through `affine_domain_injective`.

### 4.7 Errors (SPEC v3.2 §8.3; formulas unchanged from v3.1)

`κ_r ∈ ℚ_{≥0}`, independent of `x`. The profile column faces the contract; Lean may prove the case-split column and
weaken it. `A := ⌈(1−δ)n⌉ − 1`, computed with the padded `K_s = B_s+κ_s+C_s` (INV-4).

| round | proved (case-split) | contract-facing (profile) | statement | library input |
|---|---|---|---|---|
| τ | `ℓ/|F|` | same | Schwartz–Zippel + extraction | Mathlib `schwartz_zippel_totalDegree`; F03 |
| ε | `1/|F|` | same | degree 1 | I01 `card_fiber_le_natDegree` |
| α_j | `3/|F|` | same | compressed cubic (R05) | I01 `rbr_round_condProb_le_of_fresh_polynomial` / `card_fiber_le_natDegree` |
| λ, η | `2/|F|` each | same | I5, I4 (R07/R08) | I01 `card_fiber_le_natDegree` |
| fold `(s,j)` | `max(e_s(m_s/2^j),2)/|F|` | `(n_s+2)/|F|` | Theorem F^sm | HYP-CA (`rs_mcaError_le_of_le_relUDR` + `mcaError_interleaved_eq`, T2 bridges); I01 `card_fiber_le_natDegree` |
| switch `s` | `(A_s/n_s)^{t_s}(1−1/|F|)+1/|F|` | `(1−δ_s)^{t_s}+1/|F|` | Theorem SW with pads (`v'` = the level-`s` vector LAY-DP places in `V`'s body and carried cells) | I01 `card_queries_le` + a new `ζ` counting lemma |
| γ | `max(e_{S−1}(1),e_2(1),1)/|F|` | `(n_{S−1}+n2+1)/|F|` | Lemma N6′ (width-1 CA) | `rs_mcaError_le_of_le_relUDR` at width 1 |
| terminal | `max((A_{S−1}/n_{S−1})^{t_{S−1}},(A_2/n_2)^{t_2})` | `max((1−δ_{S−1})^{t_{S−1}},(1−δ2)^{t2})` | TERM | I01 `card_queries_le` on one coordinate |

Profile values ([COMP] exact rationals, SPEC §13.1; V03/V04 own the proofs):

| `N` | `Σκ`, factor 1 (`λ_q`) | `Σκ`, column-factor fallback (G-4, user-level) |
|---|---|---|
| `2^16` | `2^-100.538` (101) | `2^-100.535` |
| `2^20` | `2^-100.563` (102) | `2^-100.515` |
| `2^24` | `2^-100.947` (103) | `2^-100.176` |

`W2` is `(K2, n2, t2) = (151, 1024, 127)`, `(175, 1024, 133)` and `(168, 1024, 132)` respectively. Every ArkLib error
term must become a proved rational bound: `mcaError ≤ ↑(|ι|/|F|)`, then CA ⊆ MCA gives `e_s ≤ n_s` (C03, with I00 if a
`Pr{$ᵗ}` form is consumed). `certifiedGammaError` is not used.

### 4.8 Invariants INV-1 to INV-7 and where G04 consumes them

| id | content (SPEC v3.2 §5.INV) | consumed in G04 by |
|---|---|---|
| INV-1 Z-σ2 | the initial `σ2` is zero on fold-mask cells and on `p2` | `C_η ≡ D_{0,0}` (§4.2; no transition between `η` and stage 0) |
| INV-2 mask shape | `s_1 = m_1(Y²+Y)`; `μ_s = 0` means no mask and no tail | SM1 stage start; Theorem F^sm with malicious mask coins |
| INV-3 ordering | `W2` before every `θ`; `O_{s+1}` before `(Q_s,ζ_s)`; blinders after the folds and before `γ`; `u_a,u2` before the queries | prefix-fixedness in F^sm, SW, N6′ and TERM; [LEAN-scratch] `SmallMaskSchedule.{lam_index, fold_index_ge, fold_index_lt_blind}` |
| INV-4 PAD-K | A-radius with padded `K_s = B_s+κ_s+C_s` and enlarged `K2`; kernel zero on pads | uniqueness of every analysis decoder, including **`D1` and `E_B`'s DC at `K0`**; the `A_s` counts; pad-free switch claims |
| INV-5 LAST-1 | each stage binds all its column bits | `F_{S−1}`, `G_a` single-column, so N6′ at width 1 |
| INV-6 with replacement | `Q_s`, `S2` with replacement; repeats and zeros counted | I01 `card_queries_le` in SW and TERM |
| INV-7 affine offset | every level uses `β_{d_s} + span(β_{<d_s})`, `d_s ≤ e−1`, O1 | privacy (PAD(s)). In G04 only as A-domain, which feeds DC (`affine_domain_injective`). No soundness step depends on the offset being nonzero. |

---

## 5. Mismatch ledger: ArkLib / z-lean extractor notions vs Review, mapped to tasks

Prefixes: `[G04P]` = `evidence/G04_prep` (`G04Prep`), `[RS]` = `evidence/G03_recursive_soundness` (`G03RS`),
`[G04F]` = this directory (`G04Final`, `G04FinalDP`, `G04FinalTarget`). `A<n>`/`Z<n>` are G01 ledger ids.

| # | axis | ArkLib / z-lean notion (exact name) | Review side | R2 handling for `B^sm` (exact lemma) | task |
|---|---|---|---|---|---|
| X1 | one extractor for all rounds | `Extractor.RoundByRound` (`extractIn`/`extractMid m`/`extractOut`); `foldExtractor` | `∃ C E S, ∀ x n …`; `E` not told `n` | `E_B := EB …` (`firstMessageExtractor`) | **I04** |
| X2 | probability and conditioning | `rbrKnowledgeSoundnessWith`: fixed transcript, `Pr{$ᵗ}`, `ℝ≥0` | `condProb` on `T × Rand(n+1) × C`; 0 on zero mass | I01 `knowledgeSound_of_fiber`, `rbr_round_condProb_le_of_fiber`; `[G04F] knowledgeSoundWith_of_fiber`; I00 `prEvent_le_coe_iff_prob_le` only if a `Pr` lemma is consumed | **I07** |
| X3 | prefix law | `∀ transcript : Transcript i.castSucc` | `P₁` picks `Π_{≤n+1}` and `ρ_{≤n}` under any finite law | worst case over earlier challenges; I01 | **I07** |
| X4 | round indexing | `pSpec.dir`, `ChallengeIdx`, `seqComposeChallengeIdxToSigma` | strict `(Π_j, ρ_j)` alternation | `[RS] SmallMaskSchedule.{length_schedule, lam_index, fold_index_ge, fold_index_lt_blind, blind_index}`; `Seq` lemmas `glue_apply_lt`, `snoc_apply_lt`, `take_snoc_of_le`, `take_self`, `take_take`; §4.1 formulas | **I02** |
| X5 | state polarity and witness index | `KnowledgeStateFunction.toFun : … → WitMid m → Prop` | `Bool`, no witness | `nativeState` | **I05** |
| X6 | empty law | `toFun_empty` (true at 0 allowed) | `afterVerifier x 0 = false` for all `x` | `[G04P] afterProver_zero_eq_false`; `[0<i]` guard | **I05**, I04 |
| X7 | prover-move law | `toFun_next` (through `extractMid`) | Boolean preservation | `nativeState.proverMoves` | **I05** |
| X8 | terminal law | `toFun_full` (`relOut`, `witOut`); `GuardedForm.check_and_of_prEvent_pos` | `full` | `[RS] terminalLaw_of_chain` + HYP-RP | **S05** (+ I03/P01) |
| X9 | continuations | none; `∃ witMid` | `P₂` strings reach the event only through `E` | `[G04F] firstMessageExtractor_glue` | **I04**, I07 |
| X10 | extractor inputs | `extractMid` sees the fresh challenge; `Extractor.Straightline` sees full transcript, `witOut`, logs, `OptionT`, `oSpec` | `(x, strings, c)`, total | `E_B` reads `Π_1`, `C = Unit`; `[G04F] firstMessageExtractor_congr` | **I04** |
| X11 | Spartan factorization | `Spartan.straightlineExtractor` reads `tr 0`; `Spartan.foldExtractor_eq_straightlineExtractor`; `foldPrefix_eq_pullbackWitness` is private | – | pattern only: `wpartDP ∘ dec` replaces `pullbackWitness`; no Spartan certificate reused | **I04** |
| X12 | challenge-reading extractors | ToyProblem `IRS.straightlineExtractor` / `transitionExtractor` read `γ = tr 0` | inadmissible | not used | **I04** |
| X13 | relaxed-relation extraction | `chooseRelaxedWitness` inside A28 `ToyProblem.Spec.gamma_round_game_bound` | forbidden by policy; unneeded under unique decoding | GAMMA via Lemma N6′ and width-1 CA | **C05** → I06 |
| X14 | witness search | `Extractor.RoundByRound.ofRelation`, `StateFunction.toKnowledgeStateFunctionOfRel` | the type admits search (F5) | named target (§7); `[G04P] knowledgeSound_of_soundness_searchExtractor` | **G06**, **S06** |
| X15 | composition | A17 `Verifier.seqCompose_rbrKnowledgeSoundnessWith_of_guarded`, A19, A21; A12 existential only (G01 M6) | – | not used; S04 delivers the concrete event family (§4.2 + §4.7) | **S04** |
| X16 | intermediate witnesses | `WitMid m` | none | `∃v Close(…)` inside claims at padded `K_s` | **I05**, I06 |
| X17 | virtual oracles | an ArkLib stage would need `F_{S−1}` as an oracle statement (dossier V7) | – | `F_{S−1}` is a function of `O_{S−1}` and `θ` inside `C_γ` | **I05**, I06 |
| X18 | oracle observations | `OracleInterface` (one MLE query = whole table) | `Query.read` of one `F` cell | HYP-RP, HYP-EQW; `rows` for `E_B` | **I03** (+ P01, V01) |
| X19 | product challenges | A29 `spotcheck_round_game_bound` (one code); I01 `condProb_triple_queries_le` needs a pure `ι → R₀` | `(Q_s,ζ_s)`, `(Q_{S−1},S2)` | I01 `card_queries_le` / `condRatio_le_of_queries` on one coordinate + a new `ζ` lemma | **I07** (+ C06) |
| X20 | errors | `ChallengeIdx → ℝ≥0`; `mcaError` (`ENNReal`); A26 real exponent; `certifiedGammaError` (`Λ.toNat`) | `κ : ℕ → Stmt → ℚ`, `≥ 0`, `Σ < 1` | §4.7 rational ledger; `Λ` unused | **I07**, C03, V03 |
| X21 | proximity source | `rs_mcaError_le_of_le_relUDR` (`[SampleableType F]`, `0<δ`, `δ ≤ relUDR`), A27 `mcaError_interleaved_eq` (`0<t`); Z6 `LinearCodes.MCA_unique_decoding_bound` (`3δn<d`, width 1; relUDR radii violate it); Z7 `rs_MCA_list_decoding_bound` (`n²`; dead) | HYP-CA counts `e_s(w)` | folds: interleaved CA (T2); γ: width 1 only | **C01/C03** → I06 |
| X22 | decoder | `BerlekampWelch.decoder_eq_some`, `not_exists_of_decoder_eq_none`, `hammingDist_le_of_decoder_eq_some`; noncomputable `decoder`; no degree lemma | `E` arbitrary (no runtime) | `[G04F] extractCore_eq_anaDec` over any DC decoder; explicit degree check; `[G04F] wpartDP_layout` | **I04**, **C07**; **B01** (E03 optional) |
| X23 | co-import | z-lean root `Prover` vs ArkLib `Prover` (G01 §4); Z2–Z5 are ordinary soundness | – | no sumcheck library imported; ArkLib ProximityGap + z-lean LinearCodes co-import fine (Clash_A/C) | **I06**/I07 module plan (SPEC O10) |
| X24 | relation | ArkLib rectangular `R1CS.relation` (A1 `relation_embed_iff`, A3 `embed_preserves_relation`) | `cs.Sat` with fixed public input | F03 `sat_iff_residualMLE_eq_zero` at round 1, on `w' = wpartDP(D1)` | **R09**/R01 (via round 1), F02 |

Route R1 is not used. `[G04P] Transfer.knowledgeSound_of_witCert` stays an optional adapter.

---

## 6. Proposed G04 decision text (for the coordinator)

- **G04-D1 (route).** Native Review state and extraction (R2) for `B^sm[Σ]`, layout LAY-DP, SPEC v3.2 (`425ca711…`).
  ArkLib, z-lean and Mathlib are reused only as fixed-prefix counting, probability and decoder lemmas. There is no
  blanket transfer and no ArkLib certificate.
- **G04-D2 (extractor access).** `E_B = EB π hk rows decCol enc need (wpartDP m0 B_0 κ0 C_0 K0 q …) 0`, with
  `C := Unit`.
  - It reads `Π_1` only and sees no challenge.
  - It does not mention `R`/`cs` and uses no coins.
  - On every word it agrees exactly with `dec^{m0}_{δ0}` followed by `wpart` (§3.3).
- **G04-D3 (named target).** §7.
- **G04-D4 (decoding regime).** Unique decoding at every code, with the padded `K` (INV-4). A list regime reopens
  G04.
- **G04-D5 (state).** `nativeState(chainBad C)` with the §4.2 chain. `Valid :⇔ cs.Sat x (E_B Π)`. One frozen LAY-DP
  index map is shared by `wpart` and `σ1`.
- **G04-D6 (terminal discharge).** `C_k :≡ decision`, so `terminalLaw_of_chain` applies. S05 supplies HYP-RP.
- **G04-D7 (errors).** `κ_r ∈ ℚ_{≥0}` per §4.7, with the profile column facing the contract. Every library error
  term needs a proved rational bound.

---

## 7. Named-extractor target form for G06 (Lean-checked shape)

`NamedExtractor.lean` Part C and `TargetForm.lean` (exit 0, standard axioms):

```lean
def KnowledgeSoundWith (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (κ : ℕ → Stmt → ℚ)
    (C : Type) [Fintype C] (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
    (S : π.StateFunction) : Prop := <verbatim body of IOP.KnowledgeSound>
theorem knowledgeSound_iff_exists_with :
    π.KnowledgeSound R κ ↔ ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) E S, KnowledgeSoundWith π R κ C E S := Iff.rfl

def knowledgeWithFor (model : Generic.Candidate F cs) (C) [Fintype C]
    (E : (Fin p → F) → Seq (ProofString (fun _ => F) model.len) model.protocol.rounds → C → (Fin q → F))
    (S : model.protocol.StateFunction) : Prop :=
  letI := model.randomFinite; letI := model.relationDecidable
  KnowledgeSoundWith model.protocol cs.Sat model.bounds.knowledgeError C E S
theorem knowledgeFor_of_knowledgeWithFor [Nonempty C] :
    knowledgeWithFor model C E S → Generic.Targets.knowledgeFor model
```

**Proposed `B^sm` target:**

```lean
Bsm.knowledgeTarget P :=
  knowledgeWithFor (Bsm.model P) Unit (Bsm.EB P)
    (nativeState (Bsm.iop P) cs.Sat (Bsm.D P) (chainBad (Bsm.claim P)) hk
       (terminalLaw_of_chain _ _ _ hk (Bsm.claim P) (fun _ _ _ => rfl)))
-- Bsm.EB P := EB π hk Bsm.rows Bsm.decCol Bsm.enc Bsm.need (wpartDP m0 B_0 κ0 C_0 K0 q hK hq) 0
-- Bsm.D P  := fun _ p => extractCore Bsm.decCol Bsm.enc Bsm.need (wpartDP …) 0 (Bsm.rows p)
-- Bsm.claim P r := §4.2 table; Bsm.claim P k :≡ decision
```

**S06 closes the target with `G04Final.knowledgeSoundWith_EB_of_claimChain`** (Lean-checked). Its remaining
hypotheses are exactly:
1. `hDC` (C07);
2. `hrad : n0 ≤ need + e` (F04);
3. `hlast` (`rfl`);
4. `hκ` (`κ ≥ 0`);
5. `hnone`/`hsome` (round 1 about the analysis decoder: R01/R02 + F03);
6. `hstep` (local rounds: I06/I07 with the C- and R-tasks).

`knowledgeFor_of_knowledgeWithFor` then gives `Generic.Targets.knowledgeFor` unchanged.

**Citation fix for SPEC v3.2 §8.4 (for the SPEC owner or coordinator; not applied by me).** The current text reads:
"G06's `KnowledgeSoundWith π R κ Unit E_B nativeState`. S06 proves it via `knowledgeSound_of_claimChain`
([LEAN-scratch]) and I01". That lemma concludes the existential `KnowledgeSound`, and no specific `E` can be
recovered from an existential. Proposed replacement:

> G06's `KnowledgeSoundWith π R κ Unit E_B (nativeState(chainBad C))`
> (`evidence/G04_final/NamedExtractor.lean`; `Iff.rfl` with `IOP.KnowledgeSound`; on the capstone type
> `knowledgeWithFor`, `TargetForm.lean`). S06 proves it via `G04Final.knowledgeSoundWith_EB_of_claimChain`, the
> named form of `G03RS.knowledgeSound_of_claimChain` routed through I01 `rbr_round_condProb_le_of_fiber`, together
> with `round1_of_anaDec` and `extractCore_eq_anaDec`. `wpart` is `G04FinalDP.wpartDP`. `Targets.knowledgeFor`
> follows by `knowledgeFor_of_knowledgeWithFor` ([LEAN-scratch]).

---

## 8. Lean-checked versus paper-only

### 8.1 Lean-checked

All files below were run with `lake env lean`: exit 0, axioms ⊆ `{propext, Classical.choice, Quot.sound}`,
0 `sorryAx`. Re-runs of the upstream files gave byte-identical outputs (COMMANDS.txt).

| file | declarations | G04 role |
|---|---|---|
| I01 (integrated, [EST]) | `knowledgeSound_of_fiber`, `rbr_round_condProb_le_of_fiber`, `rbr_round_condProb_le_of_fresh_polynomial`, `condProb_triple_*`, `FiberConditioning.{card_fiber_le_natDegree, card_queries_le, condRatio_le_of_queries}` | lift and counting cores |
| `G04_prep/NativeRoute.lean` | `afterProver_zero_eq_false`, `glue_apply_lt`, `knowledgeSound_of_firstMessage_badEvents` (`nativeState`, `TerminalLaw`, `badBefore`, `firstValid`), `searchExtractor_fail_iff`, `knowledgeSound_of_soundness_searchExtractor` | R2 skeleton; empty law; the policy hole |
| `G04_prep/FactorizationTransfer.lean` | `Transfer.knowledgeSound_of_witCert` | R1, optional, unused |
| `G03_recursive_soundness/ChainLaw.lean` | `chainBad`, `terminalLaw_of_chain`, `hbound_of_chain`, `knowledgeSound_of_claimChain` | `full` automatic; local rounds |
| `…/SmallMask.lean` | `sum_mask_eq_zero`, `sum_cube_prod_bit`, `stage_sum`, `sel_unfold`, `sum_mask_general_ne` | SM1 stage start (INV-1, INV-2) |
| `…/SmallMaskSchedule.lean` | `length_schedule`, `lam_index`, `fold_index_ge`, `fold_index_lt_blind`, `blind_index` | round count; INV-3 |
| `…/SourceAudit.lean` (`#check` only) | ArkLib `BerlekampWelch.*`, `rs_mcaError_le_of_le_relUDR`, `mcaError_interleaved_eq`; novel-basis lemmas | exact types for DC and HYP-CA |
| reviewer `G03_smallmask_review/lean/` (independent; coordinator re-ran per SPEC §9.R) | `G03SMR.{foldMask_cube_sum, stage_start_mask_plus_constant, cube_sum_constant, unconstrained_cube_sum, prod_factor_eq, smallmask_rounds_eq}`; `G03SMRChain.*` (verbatim ChainLaw) | second proof of SM1 and the round count |
| **`G04_final/NamedExtractor.lean`** | C: `KnowledgeSoundWith`, `knowledgeSound_iff_exists_with`, `KnowledgeSoundWith.toKnowledgeSound`, `knowledgeSoundWith_of_fiber`, `firstMessageExtractor`, `knowledgeSoundWith_of_firstMessage_badEvents`, `knowledgeSoundWith_of_claimChain`; D: `firstMessageExtractor_glue`, `firstMessageExtractor_congr`; E: `agreeSet`, `Close`, `anaDec`, `colDist`, `decAll`, `extractCore`, `colDist_le_of_close`, `anaDec_some_close`, `anaDec_none`, `extractCore_of_anaDec_some`, `extractCore_eq_anaDec`; F: `EB`, `round1_of_anaDec`, `knowledgeSoundWith_EB_of_claimChain` | named target; access; abstract AGR and exact agreement; end-to-end named theorem |
| **`G04_final/TargetForm.lean`** | `knowledgeWithFor`, `knowledgeFor_of_knowledgeWithFor` on `Generic.Candidate` | G06 form on the real target |
| **`G04_final/WpartDP.lean`** (new in revision 2) | `layoutN`, `wIdx`, `layout_wIdx`, `wIdx_lt`, `wpartDP`, `wpartDP_layout`, `wpartDP_pad_independent` (axioms `[propext, Quot.sound]`) | LAY-DP `wpart` is the left inverse of the placement on the witness cells; it never reads pads |

### 8.2 Paper only

- The §4.2 claims as `B^sm` definitions: the LAY-DP switch kernel image, `C_γ`, and `C_η ≡ D_{0,0}`.
- The DC instantiation (BW + degree check + `NovelCoefficients` left inverse, which is a new lemma) and the I03
  `rows` map.
- That `wpartDP` and the `σ1` placement use one index map (§3.3).
- Every per-round inequality:
  - the front-end rows (HYP-FE: R02/R03/R05/R07/R08);
  - Theorem F^sm (F1, F2, SM2);
  - Theorem SW with LAY-DP pads, including the `ζ` lemma;
  - Lemma N6′;
  - TERM.
- HYP-CA (CA ⊆ MCA, T2), HYP-RP, HYP-EQW, O1.
- Rational domination of the case-split ledger by the profile ledger; profile numbers (V03/V04).
- The cost of `E_B` (B01).

These carry [REV-sm] where SPEC v3.2 §8.3 says so, plus [COMP] (`rs_smallmask` SM-C…G, `rs_checks`, SPEC SM1–SM11).
None of that is proof.

---

## 9. Open obligations and producers

| obligation | content | producer |
|---|---|---|
| Schedule encoding | `len`, `Rand`, §4.1 formulas, INV-3 as `Seq` facts | **I02** (G05 data) |
| Cell maps | `rows` (`Π_1` cell `x·m0+c`), flattening; HYP-RP; HYP-EQW | **I03**, P01 (R05) |
| Extractor | `Bsm.EB` with `wpartDP`; DC from `decoder_eq_some` + `message_natDegree_lt` + `affine_domain_injective` + the new `NovelCoefficients` left inverse; `NeZero n0`; `rfl` lemmas "reads only `Π_1`" and "no `R`" | **I04**, **C07** (C00 code; F04 for `hrad`, `hq : q ≤ m0(B_0+C_0)`, `hK`; O1) |
| Index map | one frozen LAY-DP index map for `wpart` (witness cells) and `σ1` (all `msg1` cells) | **G05** (O11), consumed by I04/I05/R07 |
| State | `Bsm.claim` (§4.2) as total functions; the `nativeState(chainBad …)` instance | **I05** |
| Event inclusions | round 1 (`hnone`/`hsome`: R01/R02/F03); front rows (R03/R05/R07/R08); F^sm/SW/N6′/TERM | **I06** with R02–R08, C05 |
| Proximity | HYP-CA at widths `m_s/2^j ≥ 2` (fold) and 1 (γ); T2(i)–(iv); C01 | **C01**, **C03** (O2) |
| Per-round bounds | `hstep` in `ℚ`; product-coordinate and `ζ` adapters | **I07**, C06 |
| Component family | §4.2 + §4.7 as one indexed family | **S04** |
| Terminal discharge | `hlast` by `rfl` + HYP-RP; relation recovery through round 1 | **S05** (R09 scope note below) |
| Closure | `knowledgeSoundWith_EB_of_claimChain` → `knowledgeFor_of_knowledgeWithFor` | **S06** |
| Named target | publish `KnowledgeSoundWith` / `knowledgeWithFor` / `Bsm.knowledgeTarget` (Bizook side) | **G06** |
| SPEC §8.4 citation | replace with the text in §7 | G03 owner / coordinator |
| Budgets | `Σκ ≤ budget < 1` per profile; G-4 margin (0.176 bits at `2^24`, user-level) | **V03/V04** |
| Efficiency | explicit `E_B` cost, matched to the security `E_B` | **B01** (E03 optional) |

**Scope notes** (observations only; I made no ledger change):
- **R09 and S05 in R2.** S05's rejection law is `terminalLaw_of_chain` + HYP-RP. R09's relation recovery becomes
  round 1's contrapositive (F03 + R01/R02) on `w' = wpartDP(D1)`. Their dependency lists over-approximate.
- **D-4 is recorded inconsistently.** `tasks.json` G04 `result.prep` says "noncomputable decoder OK for analysis",
  while SPEC v3.2 §19.2 keeps the D-4 adapter scope open. G04 does not depend on the answer; the two records should
  be reconciled.
- **Admissible `N`.** For `N ≥ 2^25`, LAY-DP at `m = 16` violates `κ_s ≤ B_s` (SPEC §19.2). `wpartDP` is stated for
  any `B, κ, C`, so an alignment change would only change parameters here, not this G04 text.

---

## 10. Completion template

**Task ID and status:** G04. Revision 2 of this draft, against SPEC v3.2 `425ca711…`. It is ready for the
coordinator's integration. The gate status itself is the coordinator's to set.

**Files (only under `evidence/G04_final/`):** `G04_FINAL.md`, `NamedExtractor.lean`/`.out`,
`TargetForm.lean`/`.out`, `WpartDP.lean`/`.out` (new), `COMMANDS.txt`, `SHA256SUMS`.

**Theorems:** §8.1, rows marked G04_final. All use standard axioms only.

**Reused:**
- I01;
- G04_prep and G03_recursive_soundness scratch, copied verbatim and checked with `diff`;
- [EST] ArkLib BW and proximity lemmas, cited by type;
- F03.

**Remaining assumptions:** §9.

**User/policy items left open:** D-4 adapter scope, G-4 margin, Q4 terminal accounting, admissible `N > 2^24`.

---

## 11. Changes against revision 1 (the v3.1 draft)

1. **SPEC pin.** v3.1 (`9e92a2cd`) → **v3.2** (`425ca711`). G03 is integrated per the coordinator. The small-mask
   review is now SPEC §9.R evidence, no longer "not integrated".
2. **`wpart` under LAY-DP (§3.1, §3.3, §6 G04-D2, §7).** Revision 1 used the pad-first projection
   `concat_c V_c[κ0..K0)`, then `[0..q)`. It is now `concat_c V_c[0,B_0) ‖ concat_c V_c[B_0+κ0,K0)`, then `[0..q)`.
   - `K0` is now `B_0 + κ0 + C_0` (it was `κ0 + L0`).
   - The level-0 profile values are given.
   - **New scratch Lean `WpartDP.lean`:** `wpartDP_layout` and `wpartDP_pad_independent`.
   - The abstract AGR/exact-agreement results of `NamedExtractor.lean` take `wpart` as a parameter. They are unchanged
     and still apply.
3. **New consistency obligation (§3.3, §6 G04-D5, §9).** `wpart` and the `σ1` placement must share one frozen LAY-DP
   index map (producer G05/O11). Under pad-first this was implicit.
4. **Code instantiation (§3.3).** `enc` uses the affine level-0 domain (INV-7). The DC hypothesis
   `affine_domain_injective` is unchanged.
5. **Round table (§4.1).** The formula and kinds are unchanged. The `O_{s+1}` strings are LAY-DP. Profile `(S, k)`
   values are now `(2,31)`, `(3,40)`, `(4,49)` (v3 layout: 34/44/54).
6. **Claims (§4.2).**
   - The padded switch claim is now explicit with the LAY-DP kernel image (SMR-C5).
   - The `μ_s = 0` convention (no mask, no tail coin) is added.
   - The stage-start identity is stated as SPEC v3.2 states it, citing the reviewer's
     `stage_start_mask_plus_constant` as well.
   - A far `W1` is charged at the first stage-0 fold.
   - The switch's `v'` is "the level-`s` vector LAY-DP places in `V`'s body and carried cells".
7. **Invariants (§4.8, new table).** INV-1 to INV-7 with their G04 consumers. INV-7 (affine offset) is new and enters
   G04 only through A-domain/DC. INV-4 now names the padded `K_s = B_s+κ_s+C_s`.
8. **Ledger (§4.7).** The per-round formulas are unchanged. The profile values are new:
   - `Σκ` = `2^-100.538` / `2^-100.563` / `2^-100.947`;
   - the fallback is `2^-100.535` / `2^-100.515` / `2^-100.176`;
   - `W2` `(K2,n2,t2)` is updated.
9. **Named-target citation (§0, §7).** Revision 1 flagged the problem. Revision 2 gives the exact replacement text for
   SPEC v3.2 §8.4, which still has the old citation.
10. **Mismatch ledger (§5).** Same 24 rows. X11, X22 and X24 now name `wpartDP`. X16 names the padded `K_s`.
11. **Lean summary (§8.1).** Adds `WpartDP.lean` and the reviewer's independent Lean, which the coordinator re-ran per
    SPEC §9.R.
12. **Removed.** The revision-1 text about SPEC "v3 → v3.1 moving during the work" and "privacy review pending" no
    longer applies.
