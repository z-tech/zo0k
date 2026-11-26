# L3 gap list: what the composed protocol needs beyond proximity bounds

Configuration **L3** (BRIEF §3): unique decoding at level 0, list decoding with out-of-domain (OOD) samples at the
later levels, GF(2^128), same statement as **U** (field-valued R1CS over GF(2^128)). This file lists the proof work the
**composed** zero-knowledge protocol still needs once proximity bounds (MCA error at the chosen radius) are granted.
It proposes no SPEC text and changes no Lean file.

## Sources (sha256 prefix at reading, 2026-11-21)

| tag | file | sha256 |
|---|---|---|
| BRIEF | `evidence/LD_STUDY/BRIEF.md` | `2e4b8434d1ab921f` |
| SPEC | `evidence/G03/SPEC.md` (v3.4) | `35819ee03e4ddddb` |
| ZOOK | `evidence/G01/zook-paper/zook-2026-391-v20260225-extract.txt` (Feb 25 text; `L` = line of this extract; `p.` = printed page) | `eec847675dba3890` |
| PROX | `evidence/G03_proximity/PROXIMITY.md` | (not hashed; §2.2 only) |
| G02 | `evidence/G02/PLAN.md` | (not hashed; §2.2, §2.5, G04 interplay) |
| IF2 | `Bizook/Capstone/InterfacesRev2.lean` | `507838dd9d5c3faf` |
| T2 | `Bizook/Capstone/TargetsRev2.lean` | `f892871de944fa63` |
| — | `Bizook/Capstone/{Targets,GenericTargets}.lean`, `Bizook/Capstone/Work/P02.lean`, `Bizook/Scaffold/tasks.json`, `evidence/LD_STUDY/{SOURCES.md,axiom_audit.out}` | — |

Not read, as instructed: `evidence/LD_STUDY/RESULT*.md`. Not obtained: Zook's Nov 16 2026 revision (SOURCES.md, "Not
obtained"); every Zook citation is to the Feb 25 text.

**Marks.** Status: **EXISTING** (in Zook, or already proved in Bizook, as named), **ADAPTABLE** (what changes is
stated), **OPEN**. Evidence: **[V]** I read the cited text in this session and the quote is exact (modulo `pdftotext`
garbling of formulas, which I re-typeset); **[U]** unverified: my own derivation or reading, not checked against a
source or by a second worker.

## 0. The L3 protocol assumed here

All fixed by SPEC v3.4 except:

- **Oracles.** `W1 = O_0`: unique radius (relUDR) as now. `O_1 … O_{S−1}`: radius `δ_s` strictly below the Johnson
  radius of the **padded** rate `K_s/n_s`. `W2`: unique radius as now (needed, see D2). `G_a` (level `S−1`'s code):
  list radius (option E1), or unique radius (E3).
- **OOD step at every switch `s → s+1`, `s = 0..S−2`** (each `O_{s+1}` is list-decoded): `O_{s+1}`, then challenge
  `z_s`, then answer `y_s`, then `(Q_s, ζ_s, ζ^ood_s)`. That is `S−1` OOD steps: 1 at 2^16, 2 at 2^17–2^20, 3 at
  2^21–2^24 (S column of SPEC §0 table, L171–181). No OOD for `W1` (unique) and none for `G_a` (E1).
- **OOD form** acts on `v'(V)`, the level-`s` vector that LAY-DP places in `V`'s body and carried cells (SPEC §8.3
  Theorem SW, L779–780), **plus** fresh private cells `r^ood_{s+1}`. It is zero on the fresh pads `p_{s+1}` (INV-4).
- **Rounds** become `ℓ + 5 + Σ_s μ_s + S + 2(S−1)` if the OOD answer is its own prover message (as in Zook Constr.
  9.7 steps 2–3, L3201–3207) [U].

## Summary

| # | item | status | main source |
|---|---|---|---|
| A1 | existing claim forms already list-compatible | EXISTING (Bizook Lean) | T2 L583–631 [V] |
| A2 | OOD claim + collision bound | EXISTING in Zook (Lemma 9.1, KState 1b); ADAPTABLE (projection to `v'`) | ZOOK L2903–2922, L3381–3386 [V] |
| A3 | switch with OOD (SW-OOD) | ADAPTABLE (Zook Lemma 9.9 items 2–3 + SPEC SW) | ZOOK L3461–3510; SPEC L778–784 [V]; bound [U] |
| A4 | fold rounds at list levels (F^sm-list) | ADAPTABLE (Zook Thm 9.10 fold term) | ZOOK L3579–3583; SPEC L762–776 [V]; bound [U] |
| A5 | stage-start SM1 | EXISTING (Bizook) unchanged | SPEC L515–519 [V] |
| A6 | structural state laws, terminal law | EXISTING (Bizook Lean, integrated) | T2 L112–147 [V] |
| A7 | composition across levels | EXISTING (Bizook single claim chain, I07) | T2 L1848–1867 [V] |
| A8 | list sizes of interleaved padded codes | ADAPTABLE (ArkLib alphabet-generic Johnson + bridge) | axiom_audit.out L69–73 [V]; bridge [U] |
| A9 | Zook's 2-round / 3-error mismatch vs per-round contract | ADAPTABLE (merge or split rounds) | ZOOK L3150, L3164–3174 [V] |
| B1 | extractor: `E_B` unchanged | EXISTING (Bizook, integrated I04/C07) | SPEC L653–671; T2 L1779–1795 [V] |
| B2 | Zook's challenge-using RBR extractors not needed | — (difference noted) | ZOOK L3320–3340; G02 L395 [V] |
| C1 | Zook §9 lemmas: no odd-characteristic hypothesis | EXISTING in Zook, usable in char 2 | ZOOK L2903–3297, L3590, L2237 [V] |
| C2 | OOD values are a listed leak in SPEC §9 today | ADAPTABLE (new `Y` block + coin block) | SPEC L872–880 [V] |
| C3 | where the private zero-evader cells live; cell count | ADAPTABLE (option a); OPEN (option c) | ZOOK L2941–2999, L1043–1046 [V]; W2 shortcut [U] |
| C4 | triangular order with the OOD block | ADAPTABLE | SPEC L839–851 [V]; argument [U] |
| C5 | simulator and `µ'` identity | ADAPTABLE | ZOOK L2949–2958; SPEC L673–681, L857 [V] |
| D1–D8 | small masks, sum-zero fold masks, pads, INV-4, A-radius | mostly unchanged; INV-4/A-radius ADAPTABLE; W2 must stay unique | SPEC §2.2, §5, §5.INV [V] |
| E1 | terminal blinder `γ` step at list radius | EXISTING in Zook (Thm 7.1 / Lemma 7.4); ADAPTABLE (N6′-list) | ZOOK L2467–2545, L2619–2625; SPEC L786–799 [V] |
| E2 | TERM spot checks | EXISTING (Bizook) unchanged | SPEC L801–805; T2 L891 [V] |
| F | Lean statements | many integrated cards change; top-level capstone unchanged | §F below |
| G1 | verifier kernel factorization (FC-7) with the OOD term | OPEN (efficiency, not security) | SPEC §12.4 [U] |

**Bottom line [U, my assessment].** With option C3(a) (private cells in `W2`), every soundness and zero-knowledge
argument L3 needs is EXISTING or ADAPTABLE; none is OPEN. The only OPEN items are option C3(c) (reusing level pads for
OOD privacy) and the verifier-efficiency item G1. The adaptations are real proofs. Nine integrated Lean leaf
statements change their premises or bounds, and the schedule, coin, ledger, observation and profile layers are
restated (§F).

---

## A. Round-by-round state function, with lists at the later (and last) levels

Bizook's knowledge state is not Zook's witness-carrying `KState`. It is the Review native state built from a claim
chain, `nativeState(chainBad C)` with `Valid :⇔ Sat(x, E_B Π)` (SPEC §8.2 L730; T2 L112–157). So "the state function"
here means the claim family `C` (the R00 slot) and the per-round leaf bounds.

**A1. The claim forms are already existential. EXISTING [V].** The back-end claims in T2 are existential over close
messages and never call the decoder:
- `DClaim … := ∃ v, Close b l.n l.K (2 ^ r) l.rad v O ∧ PS … = run` (T2 L583–585);
- `StageEnd` (L603–606), `SwitchAfter` (L609–613), `GammaPre` (L616–621) and `CGamma` (L623–629) have the same form.

Uniqueness enters only through the leaf premises (`(levelCode b l).U` in C05/C06) and the decoded `D1`, `D2` (R00,
via `decSpec`, IF2 L222). Under L3 the claim *definitions* for folds and `γ` stay as they are, and only the leaf bounds
change. The switch claim gains an OOD term (A3).

**A2. OOD claim and collision bound. Bound EXISTING in Zook; instantiation ADAPTABLE.**
- Zook Lemma 9.1 (§9.1, p.51, L2903–2922) [V] bounds the probability that two list elements with distinct
  **message parts** agree under the zero-evader by `|Λ(C,δ)|²/2 · ε_zero`. The section opens: "in this paper we need to
  ensure that the “disagreement” is on the message part of the zero-knowledge code and not (only) the randomness part"
  (L2900–2902) [V]. The proof is a union bound plus Def 3.3 (L1462–1465) [V].
- Zook's state after the OOD challenge is a disjunction (Lemma 9.9, item 1, L3365–3386) [V]: (a) the old claim, or
  (b) "there exist distinct `(g0,s0) ≠ (g1,s1)` … `ze_ood(ρ_ood)·(g0;s0) = ze_ood(ρ_ood)·(g1;s1)`".
- **Bizook form [U].** Claim after `z_s`: `C^ood_s :≡ D_{s,μ_s} ∨ Coll_{s+1}(z_s)`, where `Coll` says that two
  `V0, V1 ∈ Λ(O_{s+1}, δ_{s+1})` with `v'(V0) ≠ v'(V1)` agree under the OOD form. Its bad event `¬D_{s,μ_s} ∧ Coll` has
  probability `≤ C(L_{s+1}, 2)·ε_ood`. The claim does not depend on `y_s`, so the prover-move law holds.
- **What changes against Zook [U].** The collision is measured on `v'` (body and carried cells), not on the full
  `O_{s+1}` message, because two list elements that differ only in the fresh pads `p_{s+1}` give the same switch claim:
  "The pad cells of `V` are unconstrained, because the kernel is zero there (INV-4)" (SPEC L719) [V]. This is the
  Bizook reading of Zook's "message part, not the randomness part".

**A3. Switch with OOD (SW-OOD). ADAPTABLE.**
- Today's SW needs a unique `V`: "If `dec(O_{s+1}) = V` (unique at the padded `K_{s+1}`) …" (SPEC L779) [V]. PROX §2.2
  states the consequence: "With list decoding, a union over the list multiplies the term" (L149–150) [V], i.e.
  `L_{s+1}·((1−δ_s)^{t_s} + 1/|F|)`, which would erase the query saving.
- Zook Lemma 9.9 (§9.6, pp.57–59) [V] handles the step after OOD in two parts. Item 2 (L3461–3485): once there is "a
  unique choice of (g, s)" consistent with the OOD answers, the in-domain queries cost `(1 − δ)^t`. Item 3 (L3487–3510):
  the combination randomness costs `|Λ(C′,δ′)|·|Λ(C_zk^{≡n+1},δ_zk)|·ε_zero`.
- **Bizook bound [U, my derivation].** With the OOD constraint batched by `ζ^ood_s`:
  `Pr ≤ (A_s/n_s)^{t_s}(1 − 1/|F|) + 1/|F| + (L_{s+1} − 1)/|F|`.
  - The one OOD-consistent `v'` class gets SW's exact count (SPEC L781–784; PROX L137–147).
  - Every inconsistent class leaves a nonzero coefficient on `ζ^ood_s`, so `≤ 1/|F|` each.
- **No uniqueness at level `s` is needed [U].** PROX §2.2 argues the close case by "`w = dec(F_s)` by uniqueness"
  (L141). With list decoding at level `s ≥ 1`, `¬D_{s,μ_s}` (an existential claim, `StageEnd`, T2 L603) already says
  that *every* close `v` fails the claim, so `a ≠ 0` for any close `v'`. PROX itself notes "No MCA and no code-distance
  property of `C_s` is used" (L151–152) [V].
- **Lean.** Replaces `C05.switchIff`, `C05.switchNone` (premise `(levelCode b l').U`, T2 L814–829) and `C06.switch`
  (L872–880). `SwitchAfter`/`switchKernel` (L598–613) gain the OOD term. `C04.zetaLaw` (L774–778) needs a version with
  the extra coin.

**A4. Fold rounds at levels `s ≥ 1` (F^sm-list). ADAPTABLE.**
- Today's close case uses uniqueness: "*Proof, `O` close to `v`:* then `dec(fold_θ O) = fold_θ v`" (SPEC L772) [V].
- Zook's fold-round error carries MCA plus a list term (Thm 9.10, L3579–3583) [V]:
  `ϵ_mca(C^{≡2^{k−j}}, δ) + ℓ_zk·|Λ(C^{≡2^{k−(j−1)}}, δ)|·|Λ(C_zk^{≡n+k}, δ_zk)|/|F|`.
- **Bizook bound [U].** `(e^mca_s(m_s/2^j) + 2·L_s(m_s/2^{j−1}))/|F|`.
  - The round polynomial has degree 2, so `ℓ_zk` becomes the root count 2.
  - The mask coins come from the uniquely decoded `W2`, so Zook's `|Λ(C_zk)|` factor becomes 1.
  - For `θ` outside the MCA-bad set, every codeword close to `fold_θ O` is `fold_θ v` for some `v` in the list of `O`.
    Each such `v` has `h*_v ≠ h` by `¬D_{s,j−1}` and the generic partial-sum identity (SPEC L773–775), giving `≤ 2`
    roots each.
- **Definitions.** This needs **mutual** CA. The interface's `LevelCode.CA` is plain CA ("`¬ L.JointlyClose w u0 u1 →`
  #θ with `∃ v, L.Close w v (u0 + θ u1)` `≤ e`", IF2 L272–276) [V]. A new `MCA` definition is needed. C05.1/C05.2
  (`foldFar`, `foldClose`, T2 L800–811) carry no hypothesis and stay.
- **Scope.** The stage-0 folds (`W1`, unique) are unchanged.

**A5. Stage start (SM1). EXISTING, unchanged [V].** "In characteristic 2, `Σ_{b∈{0,1}^μ} M_s(b) = 0` for **every** coin
value. Hence `Σ_b [M'_s(b) + c'·∏b] = c'` for every decoded (possibly malicious) mask" (SPEC L516–517). This is
algebraic and holds per list element.

**A6. Structural laws and terminal law. EXISTING [V].** `nativeState`'s `empty`/`proverMoves`/`full` are proved
generically (T2 L112–147). The chain terminal law is "schedule-independent" (SPEC L733–735). Only the claim family
(R00 slot, with `C_rounds = decision`, T2 R00.Last L993–999) and the leaf certificates change.

**A7. Composition across levels. EXISTING [V].**
- Zook composes IORs by Thm 4.5, which concatenates the RBR error vectors (L1834–1860).
- Bizook does not compose IORs. One claim chain runs over the whole schedule and is transferred by the integrated
  generic I07 (`knowledgeSoundWith_of_claimChain` as `I07.Target`, T2 L1848–1867).
- So cross-level composition is not a new argument. The new work is the leaf bounds A2–A4 and E1, at each level.

**A8. List sizes. ADAPTABLE.**
- **What is needed.** The bounds above need `L_s(w) := max_y |Λ(C_s^{≡w}, y, δ_s)|` for the padded `K_s`, at widths
  `w ∈ {m_s/2^j}`, at `m_{s+1}` (OOD), and at joint width 2 for `γ` (E1).
- **Zook.** Zook uses `|Λ(C^{≡K},δ)|` and cites [GGR11] (Lemma 3.13, L1580–1584) [V].
- **ArkLib.** `Code.isListDecodable_pairwiseJohnson` is stated for any `alphabet` type (axiom_audit.out L69–73) [V], so
  it can be instantiated at alphabet `F^w`. Distinct interleaved RS codewords agree on `≤ K−1` rows.
- **Gap.** The bridge to the interface's `Close` is not written [U]. This sits next to the proximity bounds, but the
  state-function bounds A2–A4 and E1 consume it directly.

**A9. Round bookkeeping. ADAPTABLE.**
- Zook Thm 9.6 states "Round complexity: 2" (L3150) but three RBR errors (L3164–3174) [V]. Its last verifier message
  samples both the in-domain queries and the combination coin (Constr. 9.7 step 4, L3209–3210), and the proof treats
  them as two states (KState items 2 and 3, L3388–3444).
- Bizook's contract bounds one probability per Review round (`I06.RoundStep`, T2 L1828–1832) [V]. So either:
  - merge the two errors into one per-round bound, as SW already does for `(Q_s, ζ_s)` (`C04.zetaLaw`); or
  - put `ζ^ood_s` in a separate round.

## B. Extractor when the last level is list-decoded and level 0 is unique

**B1. `E_B` is unchanged. EXISTING [V].**
- SPEC §7.3: "`E_B(x, Π, ())`: reads ONLY Π_1 (W1); no challenges, no coins, no relation" (L655). It unique-decodes
  `W1` at `e = ⌊δ0 n0⌋` (L657).
- Its Lean agreement target `I04.agree` takes `C07.DC` at `rad0` and "`(levelCode P.code P.shape.level0).U`" as
  premises (T2 L1779–1787). Under L3 both still hold, because level 0 keeps relUDR.
- `I04.access`, `C07`, `F04.radDC` and Round 1's extraction payment ("Round 1 still pays for extraction (`≤ ℓ/|F|`)",
  SPEC L670) are unchanged.
- The named target `KnowledgeSoundWith π R κ Unit E_B (nativeState(chainBad C))` (SPEC §8.4 L815) keeps its form; only
  `π`, `κ` and `C` change.
- **Why this works [U, my reasoning].** The claims at levels `s ≥ 1` are existential (A1), so the chain never has to
  *select* a list element. The (inefficient) claim predicates are decided classically inside the state function, and
  no extractor ever runs a list decoder.

**B2. How this differs from Zook (no gap; recorded for the paper).**
- Zook's RBR extractors run per round, backwards, and re-encode (Lemma 9.9 "Extractors", L3320–3340) [V]. They are not
  the Review extractor form.
- G02 recorded the risk that L3 avoids: "If G03 picks a list-decoding radius …, the RBR selection of the list element in
  Zook/ArkLib uses verifier challenges (OOD/zero-evaders, transcript). The contract's E cannot see challenges, so a
  challenge-free selection rule is needed" (G02 L395) [V]. This applies only if level 0 is list-decoded (L1, L2), not
  to L3.

## C. HVZK of the OOD answers in characteristic two

**C1. Zook §9: no lemma needs odd characteristic. EXISTING, usable as is [V].** I read each statement and proof in the
Feb 25 text:

| Zook statement | char hypothesis | what the proof uses |
|---|---|---|
| Lemma 9.1 (L2903–2922) | none | union bound over pairs, Def 3.3 |
| Def 9.2 private zero-evader (L2927–2936) | none | — |
| Lemma 9.3 + proof (L2941–2999) | none | spanning matrices `M_{t,r}`, bijections `M ↦ MR`, `M ↦ LM`, a count `≤ |F|^{−1}`; no division by 2 |
| Thm 9.6 ZK clause (L3178–3182), Lemma 9.8 + proof (L3274–3297) | none | three hybrids `ζ_ze`, `ζ_C′`, `ζ_Czk` |
| Thm 7.1 ZK clause (L2502–2504) | none | — |
| Thm 9.10 ZK clause | "Suppose that char(F) ≠ 2, ℓzk ≥ 2" (L3590) | inherited: "Applying that theorem [6.2] …" (L3607–3612) |
| Lemma 6.4 proof (source of the above) | "Since the non-constant coefficients of ĥj are 2^{k−j} times those of sj and char(F) ≠ 2" (L2237) | sum-of-univariates sumcheck mask |
| Thm 10.2 ZK clause | "Suppose that char(F) ≠ 2, ℓzk ≥ 2" (L3775) | inherited from 9.10 |

- This confirms G02 PLAN §2.2: "Lemma 9.3, private zero-evader (L2941–3020) | none | – | usable as is" and Thm 9.6 /
  Lemma 9.8 "**none**" (G02 L95–97) [V].
- The char-2 obstruction is the sumcheck mask only. Bizook already replaces that mask with the sum-zero fold masks
  (SM1–SM3, [LEAN-scratch]; M01 "characteristic-two mask observation rank", integrated).
- Lemma 9.5's RS ZK encoding `(f̂ + X^ℓ r̂)(L)` needs `0 ∉ L` (G02 §2.5(b)). It is not used by the OOD step.

**C2. Today's SPEC lists OOD values as a leak. ADAPTABLE.** SPEC §9: "Known violations, each a leak in the review's
controls: … folded pad values; out-of-domain values." (L874–880) [V]. The read criterion is "an additional read is safe
iff, for every `ρ`, it is a function of `(x, ρ, Y)`" (L872). So `y_s` must become a **new uniform block of the core
vector `Y`**, with its own coin block, and the PRIV table (L841–849) gains a row.

**C3. Private zero-evader cells: where and how many.**
- Zook Lemma 9.3 [V]: for `r ≥ t` extra random cells, `ze′(ρ, M) := [ze(ρ), M]` with `M` uniform among `t × r`
  matrices whose columns span `F^t`. The result has error `max{ε_zero, 1/(|F|^t − 1)}` and is `(r, 0)`-private, i.e.
  perfect.
- Zook deliberately keeps these cells **out of** the new code's message: "Including r in the message encoded with C′
  involves the same padding complication … Instead, we … perform a joint OOD sample of both g and s" (L1043–1046) [V].
  Here `s` is the separate mask oracle.

Options for Bizook:
- **(a) Cells in `W2`. ADAPTABLE (recommended) [U].**
  - Bizook already moved the fold-mask coins into `W2` (SPEC §3.2 L397).
  - Cost: `K2` grows by `Σ_s r_s`, and `σ2` gains the OOD coefficients. INV-1 ("`σ2` initially zero on … mask cells",
    SPEC L568; `S00.inv1`, T2 L1929–1931) must cover the new cells.
  - Hiding: the `W2` rows at `S2` are hidden by `p2`, and `u2 = g2 + γ f2` by `g2`, as now.
  - **Shortcut [U, my derivation, not in Zook].** `W2` is uniquely decoded, so two `O_{s+1}` list elements share the
    same `r`-part. The collision event is then Lemma 9.3's case "`r = 0`" (L2962–2963), with error `ε_ood`, and `M` may
    be a fixed full-rank matrix such as `[I_t | 0]`.
  - Privacy stays perfect (`ζ_ze = 0`), so `budget.privacy := 0` (SPEC L301; IF2 L301 `privacyBudget : ℚ := 0`) holds.
- **(b) A fresh mask oracle per switch (Zook-faithful). ADAPTABLE.** Costs an extra oracle per switch, with its own
  pads, reads and `γ`-pairing.
- **(c) Reuse the fresh pads `p_{s+1}` by evaluating `O_{s+1}`'s polynomial at an off-domain point. OPEN; not
  recommended [U].**
  - The OOD form becomes nonzero on fresh pads, which breaks INV-4 as consumed by SW and PRIV (SPEC L571, L846).
  - It needs a joint surjectivity lemma `p_{s+1} ↦ (rows at Q_{s+1}, OOD values)`. `affine_highPad_uniform` covers
    distinct query rows **of `L_s`** only (SPEC L426–434).
  - It needs `κ_{s+1} ≥ t_{s+1} + t_ood`.
  - It is likely statistical rather than perfect (the rank can fail at bad `z`).

**Cell count (option a) [U].**
- One combined zero-evader answer per sample on the whole interleaved message needs `r_s ≥ t_ood,s` cells per switch.
- Per-column answers would need `m_{s+1}·t_ood,s` cells.
- Total with combined answers: `(S−1)·t_ood`, i.e. 1–3 cells at `t_ood = 1`. Compare "*ZK-only oracles* (`W2`, `G2`,
  `G_a`): `2n2 + n_{S−1}` = 4,096 cells at every size" (SPEC L212) [V].
- Pad cells at the list levels **shrink**, because `κ_s := t_s` (SPEC L332) and list radii lower `t_s`.

**C4. Triangular order. ADAPTABLE [U].**
- Today's order: "`front masks, (ρ1,ρ2), p_0, M_0, p_1, M_1, …, p_{S−1}, M_{S−1}, p2, g_a, g2`" (SPEC L839) [V].
- Insert `r^ood_{s+1}` after `M_s` and before `p_{s+1}`.
  - `y_s`'s shift is `ze(z_s)·v'`, a function of `w`, the front masks, `p_{≤s}` and `M_{≤s}`. Its coin enters as a
    translation (option a) or through the surjective `M` (Lemma 9.3).
  - Later blocks keep their own fresh coins. The `(c0,c2)` shift may now depend on `r^ood`, but the hidden constant
    touches only the unsent `c1` (SPEC L536, SMR-C6).
- **Caution.** If the private cells were encoded inside `O_{s+1}` and the OOD form also touched `p_{s+1}`, the joint
  map `(p, r) ↦ (A p + B r, Z p + M r)` would need not be surjective. Option (a) with the form zero on `p_{s+1}` keeps
  `Z = 0`.

**C5. Simulator. ADAPTABLE.** The simulator samples `y_s` uniformly (Lemma 9.3's simulator, L2949–2958) [V]. `µ'`
stays "`⟨u_a,k'⟩ + ⟨u2,σ2⟩ + γ·run`, by the final-claim identity for satisfying `w`" (SPEC L857) [V]. `run` now contains
the `ζ^ood_s·y_s` terms. The honest identity holds because `y_s = ze·v' + M r` [U].

## D. Interaction with the small masks and sum-zero fold masks (SPEC v3.4)

- **D1. SM1, SM2, SM3. Unchanged [V].**
  - SM1 is algebraic (A5).
  - SM3 is "a linear bijection `F^{2μ} → F^{2μ}`, independent of the challenges" (SPEC L535).
  - Fold-message privacy does not depend on the decoding regime.
- **D2. `W2` must stay unique-decoded [U].** Fold bounds use the decoded coins `M'_s` (SPEC L766). If `W2` were
  list-decoded, every fold, switch and `γ` bound would gain a `|Λ(W2)|` factor (Zook's `|Λ(C_zk, δ_zk)|`, Thm 9.10
  L3579–3585). `W2`'s reads (`t2 ≈ 127–133`) are a small share of the totals.
- **D3. INV-4 PAD-K. ADAPTABLE.** Its "consumed by" column reads "uniqueness of `dec(O_{s+1})` and `dec(W2)`; the
  agreement counts `A_s` in SWITCH and TERM" (SPEC L571) [V].
  - Under L3 the first use moves to OOD (A2–A3) for `s ≥ 1`.
  - "The kernel is zero on fresh pads" stays, and becomes load-bearing for measuring collisions on `v'` only (A2).
- **D4. A-radius. ADAPTABLE.** "`0 < δ` and `2δn ≤ n − K` for every code, with `K` the **padded** dimension" (SPEC
  L307) [V].
  - Keep it for `W1` and `W2`.
  - Replace it at levels `s ≥ 1`, and for `G_a` under E1, by a Johnson-range condition on the padded rate.
  - The `κ_s` fixed point (SPEC L332) is re-solved with the new `t_s`.
- **D5. PAD(s).** "`|set Q_s| ≤ κ_s` for every `s`" (SPEC L869) is unchanged in form [V].
- **D6. Fold degree.** The masked round polynomial has `deg ≤ 2` (SPEC L509), so the list-root term is `2·L_s` (A4).
- **D7. `µ̃`/`ε` removal.** "It removes only a per-stage `µ̃`/`ε` pair" (SPEC L164). Unaffected.
- **D8. Order (INV-3) gains rules [U].**
  - `O_{s+1}` comes before `z_s`.
  - The private cells are fixed before `z_s` (automatic under option a: `W2` is committed in round `ℓ+3`).
  - `y_s` comes before `(Q_s, ζ_s, ζ^ood_s)`.

## E. Terminal blinder

**E1. `γ` step at list radius. EXISTING in Zook; ADAPTABLE.**
- Zook Construction 7.2 has Bizook's blinder shape [V]: "New masks. The prover sends g …", then "Combination randomness.
  The verifier samples and sends γ", then "Answer … f* := g + γ·f", then spot checks `f*(x_j) = g(x_j) + γ·f(x_j)`
  (L2523–2545).
- Its RBR errors are (Thm 7.1, L2489–2497; Lemma 7.4, L2619–2625) [V]:
  - for `γ`: `ϵ_mca(C, δ) + ϵ_mca(C_zk^{≡n}, δ_zk) + |Λ(C^{≡2},δ)|·|Λ(C_zk^{≡2n},δ_zk)|/|F|`;
  - for the spot checks: `max{(1−δ)^t, (1−δ_zk)^{t_zk}}`.
- Its ZK clause has no characteristic hypothesis (L2502–2504) [V].
- Bizook's N6′ today requires "unique decoding `2⌊δn⌋ < n − K + 1` at the padded `K_{S−1}` and the enlarged `K2`"
  (SPEC L788). Its Lean leaf `C05.gammaRoot` bounds the both-close case by `≤ 1` under `U` of both codes (T2 L831–838).
- **N6′-list [U].**
  - MCA at width 1 for the line `(G_a, F_{S−1})`. For each jointly close pair, the identity is affine in `γ` with a
    nonzero slope by `¬D_{S−1,μ}`.
  - Bound: `(e^mca_{S−1}(1) + L_{S−1}(2))/|F|` on the `G_a` side. The `W2` side is unchanged (unique).
- **No OOD is needed for `G_a`.** Zook's base case has none.

**E2. TERM. EXISTING, unchanged [V].** "I01 `card_queries_le` on that coordinate gives the row bound. No uniqueness is
needed" (SPEC L805). `C06.term` has no code hypothesis (T2 L891–899). At list radius the bound is simply
`(1−δ_{S−1})^{t_{S−1}}`.

**E3. Alternative [U].** Keep `γ`/TERM at unique radius while the folds of level `S−1` use list radius. This is sound,
because closeness at the smaller radius implies closeness at the larger one. But `Q_{S−1}` is read only at TERM, so the
last level's query saving is lost.

**E4. Blinder privacy. Unchanged [V].** "`u_a` | `g_a` | translation | `v^{(S)}`" (SPEC L848). `G_a[q]` is a function
of `Y` (L856). `N_S = K_{S−1}`.

## F. Changes to Lean statements

Every card named below is `integrated` in `Bizook/Scaffold/tasks.json` [V], and each has an
`evidence/<ID>/FrozenCheck.lean` [V]. A changed target therefore reopens an integrated card and its frozen check.

**Unchanged.**
- The top-level capstone propositions `completenessFor`, `knowledgeFor`, `privacyFor`, `queriesFor`, `budgetsFor` and
  `capstoneFor` (`Bizook/Capstone/Targets.lean`, `GenericTargets.lean`). The statement is the same as U: the same
  `Zook.R1CS F`, `[CharP F 2]`, GF(2^128) specialisation.
- `I04` (agree/access), `C07` (DC), `F04.radDC`, `I05`, `I07`, `S05`'s form, `C05.foldFar`/`foldClose`/`termIncl`,
  `C06.term`, `C08` for the level pads, `C09`'s existing identities, `R01–R07` (front end and fold algebra), M01, and
  `privacyBudget = 0` (with option C3a).

**Interface (IF2 / installed `Interfaces.lean`).**
- `RoundKind` and `Chal` (IF2 L305–351): new kinds (OOD challenge, OOD answer). The switch challenge gains
  `ζ^ood` (and `M` if Lemma 9.3 is used unshortened).
- `backRounds`, `schedule` (L359–368) and `length_schedule` (L395, "FC-4: `rounds = ℓ + 5 + Σ_s μ_s + S`") change.
- `Coins` (L417–422): new private cells (in the `W2` block under option a), so `Shape.K2` (L117) and `maskOffset`
  (L121) change.
- `LevelShape` (L79–89): a per-level regime flag and `t_ood`.
- The RS clause `2rad + K ≤ n` (in `RSLevel`, IF2 L646) becomes level-dependent.
- New code-hypothesis definitions `MCA w e` and `ListSize w L`. `LevelCode.U` (L266) stays but applies only to level 0
  and `W2`.

**Targets (T2).**
- `CodeHyps` (L406–410) requires `U` at every level. Restate it as `U` for level 0 and aux, plus MCA and list sizes at
  levels `s ≥ 1` and for `γ`. Its consumers S03, S04, S06, V02.just, H00 and I06 change their premise only.
- `UHyps` (L417–418), as used by P02 and P03, rests on `D1_H` and `D2_H` (`Work/P02.lean` L449, L558), which decode
  level 0 and `W2` only [V]. A weaker premise suffices there. Whether P03 uses `U` at higher levels is not checked [U].
- `C05.switchIff`, `switchNone` and `gammaRoot` (L814–838) are replaced (A3, E1).
- `C06.fold`, `switch` and `gamma` (L861–889) are restated with MCA and list counts. The bounds change from
  `max e 2` / SW / `max (max ea eb) 1`.
- `SwitchAfter` and `switchKernel` (L598–613) gain the OOD term. `S00.inv4` (L1933–1935, kernel zero on fresh pads) must
  still hold by design. `S00.inv1` (L1929) covers the new cells.
- New cards:
  - the OOD collision (Lemma 9.1 instance on `v'`);
  - SW-OOD;
  - the private zero-evader (or the `W2` shortcut, C3a);
  - interleaved list size (A8);
  - the RS MCA producer at Johnson range (ArkLib `rs_mcaError_le_in_johnson_range`, axiom_audit.out L14–25; a proximity
    item).
- `R00` claim family slot, `LeafCert` (L1874–1925, new kinds), and `I02`/`I03` (round indices, flattening) are restated
  for the new schedule.
- Observation and simulator: `M02` (`ObsFn`/`PsiFn`/`CanonFn` types), `M03.simOf`, `M04` (`AgreeBeforePad` order),
  `M05.rows`/`w2`/`responses`/`unif` (L1449–1484), `M07` and `M08` gain the `y_s` block and the coin block.
- Model and bounds: `P00`, `P01` (read list), `P04`, `P05`; `V00`/`V01` (`queriesOf`); `V02` (`kappaProfile`,
  `kappaCaseSplit`, `declaredLedger`, L660–693); `V03.closedForm` (L2033–2038; new OOD, list and combination terms);
  `V04` and `TargetsProfiles.lean` (every exhibited `Shape`); `RS.C02` (L2111, `U` everywhere → level 0 and aux),
  `RS.C03` (L2117, CA at relUDR → MCA at Johnson range); `RS.discharge` (L2133); `H04.Target` (L2211).

## G. Other

- **G1. Verifier kernel factorization with the OOD term. OPEN (efficiency only) [U].** SPEC §12.4 (FC-7) factors the
  kernel built from query rows `Bas_s(Q_q)` on `L_s`. I have not checked whether an OOD row fits the same factored form.
  Two candidate OOD rows: the novel-basis evaluation at an off-domain point, or an `eq`-tensor.
- **G2. Additive error terms that are not proximity terms** (for the ledger; values not computed here) [U]:
  - per switch, `C(L_{s+1},2)·ε_ood + (L_{s+1}−1)/|F|`;
  - per fold at `s ≥ 1`, `2·L_s/|F|`;
  - at `γ`, `L_{S−1}(2)/|F|`.
  - `ε_ood` depends on the zero-evader: `(K−1)/|F|` for one univariate evaluation, or about `log2 K/|F|` for a
    multilinear `eq` form, by Schwartz–Zippel (Zook Lemma 3.2, L1459) [V for Lemma 3.2 only].
- **G3. Not checked:**
  - whether Zook's Nov 16 revision changes §9 (not obtained);
  - [Hab25] (cited for list MCA by BCHKS25; not public, per SOURCES.md).
