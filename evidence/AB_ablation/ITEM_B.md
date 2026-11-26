# ITEM B: can the back end of B^sm be stated as a standalone zero-knowledge OPENING theorem?

Study only, 2026-11-22. Written only under `evidence/AB_ablation/`. No edit to the SPEC, Lean, `Bizook/Capstone/*`,
`tasks.json`, `rust/`, or sibling repos. Every claim below was read from the cited source in this session unless marked
**[E]** (estimate from source figures, my arithmetic, not a measurement) or **[U]** (unverified / open).
"bizook" is the protocol; `bizook3` is only the old crate in `rust/bizook`.

## Summary (under 400 words)

**Answer.** Partly already factored, but not stated as an opening theorem; a standalone statement is a medium Lean
project, not a re-labelling.

1. **What exists.** The back-end *round* certificates are relation-free and quantify over arbitrary kernel, claim and
   oracle words: fold, switch, gamma, terminal (`S03.cert_fold/_switch/_gamma/_term`, `C05`, `C06`), the mask algebra
   (`M01`, `R07.stageEnd/termHonest`), the code layer (`C00–C09`, `F04`) and the generic lift `I07`. The
   extractor `E_B` is statement-independent (`I04.access`). But the *composition* (`S04–S06`, `H00`) is fixed to
   `mkModel P idx` and to the R1CS front end: no theorem says "hidden claim `⟨f1,σ1⟩+⟨f2,σ2⟩=µ` with arbitrary
   `σ1,σ2,µ` ⇒ KS/HVZK". Roughly 7.7k of 30.9k Work lines are reusable as-is; the rest is instantiated for R1CS.
2. **Two ways to get an opening theorem.** (A) R1CS plus one late linear claim `⟨a,w⟩=b` (small front-end delta,
   triples become R1CS rows, keeps the zero-check cost); (B) native opening front end (Rust-style extended witness,
   per-triple gadget, Frobenius-batched squarings): cheaper, new Lean for the relation layer. Proof estimate **[E]**:
   A about 5–8 cards, B about 25–35 cards.
3. **Subfield membership** is not in the capstone and not in the SPEC. It is expressible only as 16 chained
   squarings (15 extra cells per member), i.e. through the product capability. `Bizook.Model.inGF16` is *defined* as
   `x^(2^16)=x`; that this set is the subfield GF(2^16) is asserted in a docstring, not proved.
4. **Late form.** The ideal contract quantifies a fixed statement; a form derived after the commitment needs a new
   adaptive-statement composition (leaf bounds already hold for every prefix; `E_B` is x-independent).
5. **Interface diff.** B02's IC-1…IC-14 stay valid; IC-2 and IC-13 invert in meaning for an opening, and I add
   IC-15…IC-22 (new). Rust's `commit(w,triples,members)`/`prove(form,b,ctx)` is also the zo0k `zq_*` interface.
6. **Performance [E].** At the credential shape padded to N = 2^17: binary commit+open about 14–21 ms (option B) or
   20–27 ms (option A) vs 25.3 ms today; proof about 255–268 KB vs 151,876 B (×1.7–1.8, +103–116 KB on the 314,588 B
   credential proof). Time is about 6% of the 394.6 ms phone proof; size is the real cost.
7. **Relation to RUST_ADAPT.** One implementation: put an opening front end beside the R1CS front end in
   `r1cs-zk-core`; freeze `bizook3`; later ship a new-ABI shim for the credential adapter.

**NOT proved:** prime-field backend, GKR layer, cross-domain linking, whole-protocol security, compiled/Fiat-Shamir
security (also salted Merkle hiding).

Unresolved questions are in §6.

---

## 0. Sources read

- Theorem side: `evidence/G03/SPEC.md` (v3.4; §4 :456, §5 :493, §5.INV :561, §6 :578, §7 :607, §8.2 :693, §9 :833,
  §13.4 :1137, §17 :1211), `evidence/G06/G06.md` (§4–§6), `Bizook/Capstone/InterfacesRev2.lean`,
  `TargetsRev2.lean`, `Work/{C05,C06,M01,M04,M05,M07,P00,P01,R07,R08,R09,S01,S03,S04,S05,S06,I04,I07,H00,V04}.lean`
  headers and statements.
- Older backend model (same relation as `rust/bizook`): `Bizook/Model/{Relation,Membership,Product,SumSquare,
  ChallengeSoundness,Scheme}.lean`, `Bizook/Model/OBLIGATIONS.md`.
- Costs: `evidence/B01/B01.md` §0, §4, §5.2; `evidence/B02/B02.md` §3–§6 (IC-1…IC-14 at §5); SPEC §13.1 tuples.
- Implementation: `rust/bizook/{DESIGN.md, src/protocol.rs, src/ffi.rs, include/bizook3.h}`,
  `rust/bizook/results/parallel-20261118.txt`.
- Adapter: `../anonymous_credentials/evidence/bizook-window-2026-11-19/source/patched-frontend/gordiehowe/compiler/
  {zook_binary_adapter.h, tree_zk.h}`, `../anonymous_credentials/BACKEND_SELECTION.txt`,
  `../anonymous_credentials/evidence/phone-bizook-proof-2026-11-19/REPORT.txt`.
- Plans: `evidence/RUST_ADAPT/PLAN.md` (§0, §3, §4.0), `evidence/PACKING_STUDY/STUDY.md` (§0, §4).

---

## 1. (i) What the Lean capstone already factors that way

### 1.1 The interface between front end and back end

SPEC §0 and §4 end the front end with the hidden batched claim `⟨f1,σ1⟩ + ⟨f2,σ2⟩ = µ` on the decoded `W1`
(`msg1 = w ‖ front masks ‖ tail`) and `W2` (aux `ρ1,ρ2,π,σ` plus fold-mask coins). The chain has no step between
`η` and stage 0: `D_{0,0} ≡ C_η` (SPEC §8.2, :693 ff.). In Lean the front data enter the back end only through

- `sigma1Msg`/`sigma1` (`TargetsRev2.lean:516, 527`), `sigma2Init` (:531), `muBatch` (:537), all functions of a
  `FrontPub` record and of `cs` (`TargetsRev2.lean:484, 456–470`);
- the identity `R07.I4` (`:1179`): `⟨f1,σ1⟩+⟨f2,σ2⟩+µ = eL1 + η·eL2 + η²·eL3` for arbitrary decoded `f1,f2`.

Everything after `I4` consumes only `(k, σ2, c', run)`.

### 1.2 Already stated relation-free (reusable as the back end of an opening)

| object | statement | location | why it is relation-free |
|---|---|---|---|
| fold round | `LeafCert .fold`: `¬D_{s,j-1} → #{θ : D_{s,j}} ≤ max(e,2)` | `TargetsRev2.lean:1874 ff.`; `S03.cert_fold` (`S03.lean:356`); `C05.foldFar/foldClose`, `C06.fold` | universally quantifies oracle `O`, kernel `k`, mask `M`, `c'`, `run`, message |
| switch | `LeafCert .switch`; `S03.cert_switch` (:365); `C05.switchIff/switchNone`; `C06.switch` | same | arbitrary `Onext, Fs, k', c, run` |
| blinders → γ | `S03.cert_gamma` (:373); `C05.gammaRoot`; `C06.gamma` | same | arbitrary `Ga, Fw, G2, W2, k', σ2, µ', run` |
| terminal | `S03.cert_term` (:380); `C05.termIncl`; `C06.term` | same | arbitrary `ua, u2` |
| mask algebra | `M01.sm1/stageStart/maskCoeffEq/sm23/sm3Bij` (`M01.lean:377–436`) | `TargetsRev2.lean:1299` | char-2 algebra only |
| stage end / terminal honest | `R07.stageEnd_holds` (:482), `termHonest_holds` (:519) | `TargetsRev2.lean:1171 ff.` | no `cs` |
| code layer | `C00–C09`, `F04`; `S06.codeHyps_rs` (CodeHyps for RS, both G-4 modes) | G06 §4.2–§4.3 | `CodeFam` is generic (`InterfacesRev2.lean:293` `Params`, `:231` `LevelCode`) |
| generic lift | `I07.Target` | `TargetsRev2.lean:1848`; `Work/I07.lean` header | quantified over any IOP `π`, relation `R`, claim chain `C`, ledger `κ` |
| joint-law privacy | `M04.prefix_law_of`, `M05.unif_of` | `Work/M04.lean`, `M05.lean` | stated "for EVERY obs slot satisfying front ∧ gadget ∧ fold" |
| extractor | `E_B` reads only `Π1`; `I04.access` | `TargetsRev2.lean:295`; `Work/I04.lean` | `EB x pf c = EB x' pf' c'` whenever the first strings agree |

The per-round leaf rows for the *front* kinds (`.commitW1`, `.maskSum`, `.front j`, `.commitW2`, `.gadget`) are
R1CS-specific (they mention `rowTable`, `Qfront`, `PhiLam`, `sigma1`). The two that matter for an opening are
`.commitW2` (λ, `S03.cert_lam`/`R08.lam_holds`, `R08.lean:236`) and `.gadget` (η, `R08.eta_holds`, :318). Both are
stated for every `pub` and every `f1, f2`, so they already hold for any form chosen as a function of earlier data.

### 1.3 What is NOT factored: the composition

`S04`, `S05`, `S06`, `I06`, `H00`, `M07`, `M08`, `P00–P05`, `R00` are written for `mkModel P idx prover verifier κ`
(`TargetsRev2.lean:266`) with relation `idx.denote.Sat` and round indices `ℓ`-based (`ell p q`, `InterfacesRev2.lean:55`;
`N1 p q = q + 3ℓ + 1`, :56). `S06.Target` (`TargetsRev2.lean:1985`) is the KS statement for that model.
G06/H03 say the same: `H00` is "code-generic only, not layout-generic" (quoted in `PACKING_STUDY/STUDY.md` §1(b)).
So: **no theorem of the form "arbitrary `(σ1,σ2,µ)` after the front end ⇒ KS/HVZK" exists.** The pieces exist; the
composition is instantiated once, for R1CS.

### 1.4 What exists for the opening relation itself (older model)

`Bizook.Model.Rel` (`Model/Relation.lean:48–50`) is exactly the deployed relation: `⟨a,w⟩=b ∧ triples ∧ members`,
with `Statement` (:33) holding `form, target, triples, members`. It is **not** connected to the capstone
(`Model/OBLIGATIONS.md:12–19`: "Keep the two protocols distinct", the full backend capstone "is still open").
Proved there and reusable as component algebra:

- `ChallengeSoundness.backend_product_forgery_probability` (`:342`) and `..._conditional_probability` (`:368`):
  false product `a·b≠c` with one response `z=ρ+t·a`, `z·b=π+t·c` accepted for at most `1/|F|` of `t`, arbitrary
  pre-challenge `ρ, π` and adaptive response. This is the **Rust** (one-sided) gadget, not the B^sm two-sided one.
- `Product.productLinearize`, `squareLinearize` (`Model/Product.lean`), `SumSquare.sum_sq` (Frobenius additivity,
  `Model/SumSquare.lean:16`), `Batch.batchAggregate_pointwise`, `ZKMask.mask_bijective`.
- Not proved there: any IOP composition (OBLIGATIONS "Concrete remaining construction order").

### 1.5 What a standalone opening statement needs

Proposed shape (my proposal, **not** a SPEC item):

`OPEN.Target P stmtIdx decCol … := CodeHyps … → C07.DC … → budgetHyp' … → completeness ∧ KS(E_B, ExtRel) ∧
HVZK(simOpen) ∧ queries ∧ BoundsValid`, where the statement is `(form a, target b)` chosen late, and `stmtIdx`
= `(triples, members)` fixed at commitment (the Rust layout depends on them: `Layout::new`, `protocol.rs:73–133`).

New interface pieces:
1. `ExtRel`: relation on the **extended** witness `W = w ‖ chain cells ‖ per-triple aux ‖ ρ,σ` (Rust layout,
   `DESIGN.md` "Layout") projecting to `Model.Rel` on `w`. In Lean this is `q := n_ext` with no public inputs
   (`p = 0`) and **no front masks** (`msg1 = W`, no `3ℓ+1` coins): `msg1Of` (`TargetsRev2.lean:1174`), `wpart`
   (`InterfacesRev2.lean:467`), `N1` change.
2. A new `FrontPub`-like record (`form, target, challenges`), new `sigma1/sigma2Init/muBatch`, new `I4/I5/comp`.
3. A new ledger: `declaredLedger` hard-codes front rows `(4ℓ+5)/|F|` (SPEC §8.3 table); an opening has rows for
   `t, μ_j, η_i, λ` instead. `V03.closedForm`/`budgetHyp` and the `V04` shape tables must be re-run for the new
   `N1` (they are keyed to `(p,q)=(64,2^k−64)`; `V04.not_v04general`).
4. A statement-adaptive composition (§1.7).

Proofs reusable as-is (no change): `C00–C09`, `F04`, `C05`, `C06`, `S03.cert_fold/switch/gamma/term`, `M01`,
`R07.stageEnd/termHonest`, `I07`, `R08.BatchRoots` (generic root counting, `R08.lean` layer 1), `I01`, `M00`, `M06`,
`V00`, and the older `Model.ChallengeSoundness`/`Product`/`SumSquare`. By the PACKING_STUDY card classification
(`STUDY.md` §4) this is about 7.7k of 30.9k lines **as-is** (code 4,033; generic probability 2,100; char-2 mask/
aggregation algebra 1,585), consistent with my reading above.

Proofs to re-instantiate or write new: relation layer (`F02, F03, F05, F07, R01, R09`, 2,453 lines, *dropped* in
option B because no MLE of R1CS is needed; replaced by the 52-line `Model.Relation` plus an extended-witness lemma),
front security (`R02, R03, R04.front, R06.eps/alpha, R07.I4/I5/comp, R08, S02`), protocol objects (`P00–P05`,
4,680 lines), privacy assembly (`M02–M05, M07, M08`, 3,942), soundness assembly (`R00, I02–I06, S00, S01, S03–S06`,
5,581), ledger (`V01–V04All, H00, H04*`, 3,715).

### 1.6 Two designs (both keep the back end)

**Option A: R1CS plus one late linear claim.** Keep the whole proved front end; add claim `L0: ⟨a,w⟩ = b` to the
aggregation: `σ1 += η0·a` on `w` cells, `µ += η0·b`, `η` aggregation degree 3 (`BatchRoots` covers any degree;
`.gadget` row becomes `3/|F|`). Triples and squarings are **rows of `idx`**; membership is 16 rows per member. Reuses
`P00–P05`, `S01–S06`, `M07/M08`, `H00` after a relation change (`Sat idx x w ∧ ⟨a,w⟩=b`). New: `I4'/I5'/comp'`,
`eta` row, KS statement for the conjunction, one-claim privacy (the claim's value `b` is public, so the simulator
needs no change beyond `µ`). Cost: the zero-check stays (cube of size `2^ℓ = N`), so no saving there. Estimate **[E]**:
about 5–8 cards, 3–5k Lean lines.

**Option B: native opening front end.** `ExtRel` as in §1.5, with the Rust gadgets:
- per general triple: `ρ_k, π_k=ρ_k·W[right]` committed **in `W1`** (as Rust does, `protocol.rs:351–359`), response
  `z_k=ρ_k+t·W[left]`, relations R3/R4;
- squarings and membership: one `(ρ, σ=ρ²)` pair and Frobenius additivity, response `z_sq` (R1/R2);
- all batched into one `(ā, b̄)` by independent `η_i` (`batch`, `protocol.rs:236–275`).

Reusable: `backend_product_forgery_probability` (§1.4) and `sum_sq`. New: the aggregated-claim identity for this gadget
(analogue of `I4/I5`), the `μ_j`-weighted squaring batch (error `1/|F|` in `μ`; **no theorem found**), extended-witness
extraction, a pad/OTP argument for `ρ_k` inside `W1` (reuses `NovelPadQueries` and `M04.prefix_law_of`), new rounds
schedule (`I02/I03`), new prover/verifier (`P00/P01` front parts), new ledger. Estimate **[E]**: about 25–35 cards,
12–18k Lean lines; comparable to PACKING_STUDY's "second capstone cycle" but smaller because there is no R1CS/MLE layer.

Design consequence worth fixing early: per-triple aux must live in `W1`, not in `W2`. The terminal sends `u2` (`K2`
cells in the clear, SPEC §7.1) and `W2` is read at `t2` rows; 1,144 per-squaring aux pairs in `W2` would add about
2.3k explicit cells (about 37 KB). Per-square aux in `W1` costs nothing in the terminal.

Zero-new-theorem baseline (derived here): encode the form as public inputs and a prefix-sum chain
(`s_i = s_{i-1} + a_i·w_i`, `q` product rows, `q` extra cells). It is covered by `H04` conditionally, but it doubles
the witness, needs `p ≈ N`, and leaves the profile table `p = 64`. Not competitive; listed only to show the opening
statement is reducible in principle.

### 1.7 Late-chosen form: what is and is not covered

- `E_B` reads only `Π1` and is x-independent (`I04.access`; `TargetsRev2.lean:295`). So the *extractor* is valid for
  any later statement.
- The round leaves are fixed-prefix: every earlier word, kernel and challenge is universally quantified
  (`S03` header; `LeafCert .gadget` :`∀ pub f1 f2, … prob over η`). A form chosen after `Π1` is therefore a legal prefix.
- The composition is not: `S06.Target` fixes `x` first and `Valid := Sat x (E_B Π)` is evaluated for that `x`
  (`TargetsRev2.lean:1985`), and `nativeState` is x-indexed. A form derived from the root or from frontend challenges
  is an adaptive statement. **NEW statement needed:** KS with `x := f(prefix)`, or the form modelled as a verifier input
  inside the IOP. This is a contract-level question, not only a leaf-level one **[U]**.
- B^sm's round 1 pays for extraction with `τ` (`ℓ/|F|`, `R09`). An opening has no `τ`; the first relation-binding
  challenge (`t` in Rust) must carry that bound, so the opening ledger differs from `declaredLedger`.

### 1.8 Subfield membership (explicit answer)

- **In the capstone / SPEC:** absent. A search of `Bizook/Capstone`, `Upstreaming`, `Zook`, `Review` and of the SPEC and
  G06 finds no subfield, GF(2^16) or membership statement; `Bizook/Capstone/Work/*` never mention it.
- **Expressible?** Yes, as 16 squarings `x→x²→…→x^(2^16)=x`, i.e. product triples with `left=right`. Rust does exactly
  this: 15 chain cells per member and 16 pairs `(x,s_1),…,(s_15,x)` (`protocol.rs:92–104`, `DESIGN.md` "Layout").
  Under option A each pair is an R1CS row (`a=b=s_j`, `c=s_{j+1}`); under option B it is a Frobenius-batched square.
  The **code structure does not help**: the RS code is `GF(2^128)`-linear and says nothing about a subfield.
- **Proved in Lean?** Only pieces. `Bizook.Model.inGF16 x := x^(2^16) = x` (`Model/Relation.lean:44`);
  `inGF16_iff_squareChain` (`Membership.lean:24`) is a definitional unfolding; closure under squaring, `0`, `1`
  (`Membership.lean:29`, `RelationLemmas.lean:12–16`). The statement "this set is the copy of GF(2^16) inside GF(2^128)
  because 16 | 128" appears only in the docstring (`Relation.lean:19–22`); **no cardinality, subfield or
  identification lemma exists** (searched for `Subfield`, `Frobenius`, `card`). The packing side proves
  `FrobeniusPeriod` as a *target* for exponent 128 only (`PackingTargets.lean:30`).
- **What the application needs on top:** the adapter requires `l.tree->s0 == 16` and throws otherwise
  (`zook_binary_adapter.h`, `membership_indices`), i.e. "this cell holds a 16-bit packed value" is a frontend
  semantic fact, outside any backend theorem.

---

## 2. (ii) Interface diff: what the proved back end offers vs what `rust/bizook` exposes

### 2.1 The GKR adapter interface (read from source)

- C ABI (`include/bizook3.h`): `bz3_commit(witness,n,triples,members,&handle,root)`, then
  `bz3_prove(handle, form, target, context, &buf)`, `bz3_verify(n,triples,members,root,form,target,context,proof)`.
  A handle opens once (`protocol.rs:422–425`).
- Adapter (`zook_binary_adapter.h`): `ProverCommitment::commit` is called at witness time; `bind_commitment` absorbs
  the root and the layout length "before any frontend challenge" (also `tree_zk.h:2099, 2283`); then
  `zook_bridge::weights(tsp, …)` draws random `α` from the frontend transcript and the form is
  `form[w] += α_c·k` (`tree_zk.h:2182–2190, 2207–2214`; verifier `:2356–2386`). `ctx` is a 32-byte frontend transcript
  digest (`opening_context`).
- `membership_indices` collects packed-cell indices (needs `s0==16`); `triples` are the plan's `lqc` quadratic
  constraints, fixed with the circuit layout, hence known at commit.
- The same adapter drives the native-q backend through `zq_commit/zq_prove/zq_verify` with the same argument shape.
  So `commit(w, triples, members) → prove(form, b, ctx) → verify(...)` is already a **two-backend opening interface**.

### 2.2 Diff against B02's list (reused numbering; verdicts as they apply when the target is an opening)

| IC (B02 §5) | B02 meaning (target R1CS) | status for an opening target |
|---|---|---|
| IC-1 relation and front end | replace opening interface by `(x, idx, w)` and the R1CS rounds | **Not needed in option B**: keep `(form, b, triples, members)`. Needed in option A. Replaced by IC-15/IC-17/IC-18 below. |
| IC-2 commit order | commit `W1` after `x, idx` are bound | **Inverts**: commit-before-form is *wanted*. Rust already does it. The transcript must still bind root, `idx`-like `(triples, members)` digest and layout before any challenge (Rust: `Transcript::start`, `protocol.rs:193–232`). |
| IC-3 level-0 oracle (no mask columns) | remove 8 mask columns, 16 message columns, high pads at `B0` | **Unchanged and still required** (this is the hiding change). |
| IC-4 masked folds | SM2 sum-zero masks, coins in `W2` | Unchanged. |
| IC-5 schedule/layout | exact table, `S=2/3/3/4/4`, reshape | Unchanged, but the shape for `n_ext = 81,722` is not one of the five profiles (see IC-21). |
| IC-6 blinded terminal | `G_a, G2, µ'`, `γ`, `u_a‖u2` | Unchanged. Rust sends `v2` in clear (`protocol.rs:543–562`). |
| IC-7 parameters/challenge order | table values, drop `BZ3_SEC` | Unchanged. |
| IC-8 domain offset | `β_{d_s}` per level, not `x^64` | Unchanged. |
| IC-9 factored kernel | Lemma K | Unchanged. |
| IC-10 compiled layer | one salted tree per oracle, FS binds everything | Unchanged; also binds the late form digest, `ctx`, triples and members. Unsalted leaves today (`merkle.rs`, DESIGN "Code"). |
| IC-11 reference vectors | KATs vs explicit field model | Unchanged; add opening vectors for the gadgets. |
| IC-12 randomness | record DRBG assumption | Unchanged. |
| IC-13 keep triples/membership out of theorem benchmarks | **Reverses**: they are the statement. Keep in the API and prove them. |
| IC-14 re-measure | at the five `(p,q)` shapes | Changes: measure at the credential shape; see §3. |

### 2.3 New items (labelled NEW; B02 stops at IC-14)

| id | NEW item | what changes | owner |
|---|---|---|---|
| **IC-15 (NEW)** | **Opening statement interface.** Back end exposes `commit(W, idx) → root`; `open(form, b, ctx) → proof`; `verify`. `idx = (triples, members)` digest bound at commit. No `p` public inputs, no R1CS index. | New front-end trait in the core (§4); `Layout` keyed on extended length. | Impl; Coord |
| **IC-16 (NEW)** | **Late form = adaptive statement.** The form is derived from frontend challenges after the root. Needs the contract-level statement of §1.7 and a compiled-layer note that the form digest is absorbed after the root. | Theorem side plus FS binding; Rust order is already right (`bind_commitment` before `weights`). | Lean; Coord |
| **IC-17 (NEW)** | **Extended witness in `W1`.** Chains, per-triple `(ρ_k, π_k)` and `(ρ, σ)` are ordinary committed cells; extractor returns the extended witness; `ExtRel` projects to `Rel`. LAY-DP `wpart`/`σ1` generalised to `q := n_ext`, no front-mask coins. | `P00` front part, `msg1Of`, `wpart` consumers, `R07` placement lemmas. | Lean; Impl |
| **IC-18 (NEW)** | **Gadgets differ.** Rust: one-sided `ρ_k, π_k=ρ_k·W[right]`, `z_k=ρ_k+t·W[left]`; one `(ρ, σ=ρ²)` and independent `μ_j` for all squarings (`protocol.rs:236–275`). Proved B^sm: two-sided `ρ1,ρ2,π=ρ1ρ2,σ=ρ1b+ρ2a` in `W2`, reduced to one product at the zero-check point. Pick A (re-use B^sm gadget via R1CS rows) or B (prove the Rust gadget on the new back end). | If B: new aux layout, aggregated-claim identity, `μ`-batch theorem. If A: none in Rust beyond IC-1. | Lean (B) or Impl (A) |
| **IC-19 (NEW)** | **Membership semantics.** Keep the 16-square chain; add a Lean lemma identifying `{x : x^(2^16)=x}` with a subfield of cardinality `2^16` (currently docstring only). The adapter's `s0==16` guard stays an application obligation. | Lean small card; none in Rust. | Lean |
| **IC-20 (NEW)** | **ABI v2.** New magic/version (`BZ3\x01` today), new `proof_len`, header tags in the adapter (`mdoc-bizook3-*`), regenerated phone artifacts. Keep `bz3_*` symbol names via a shim crate so `zook_binary_adapter.h` is unchanged. One-opening-per-handle stays (HVZK is single-session). | New crate; credential repo pins new hash. | Impl; credential repo |
| **IC-21 (NEW)** | **Shape admissibility.** `n_ext = 81,722` is not `2^k` and `p = 0` is outside every V04 profile. Either pad to `N = 2^17` or obtain an admissible-`N` amendment (SPEC §19.2; B02 D34) and a V04-style numeric proof at the new `N1`. | Lean numeric + SPEC. | Coord |
| **IC-22 (NEW)** | **New ledger rows.** Front rows `(4ℓ+5)/|F|` are replaced by rows for `t, μ_j, η_i, λ` (option B) or by `(4ℓ+5)+3/|F|` (option A). `declaredLedger`, `V02a`, `V03.closedForm` change. | Lean. | Lean |

Not in the diff because unchanged by the opening reading: IC-11/IC-12 content, the SHA-256 leaf format beyond salts,
and the `context` string (it is outside the IOP model; compiled-layer binding only).

---

## 3. (iii) Performance if `rust/bizook` is adapted to the proved back end

All figures in this section are **[E]** unless labelled "measured".

**Baseline (measured, descriptive only, B02 §6 B-10, B-12):** serial commit 21.053 ms, prove 4.247 ms, sum 25.300 ms,
verify 1.871 ms, 151,876 B (`results/parallel-20261118.txt`); synthetic instance of the credential shape (`n = 80,724`,
138 triples, 64 members). Six workers: 10.013 ms. Phone proof (whole credential): median 394.642 ms, 314,588 B, GKR
frontend ≈ 84% of proving time (REPORT.txt; B02 F27). The binary backend is 25.3/394.6 ≈ 6.4% of the phone time.

**Shape.** Extended witness 81,722 cells > 2^16, so the proved profile is `N = 2^17` (SPEC §13.1: levels
`(4,16,8192,152,0,8344,15,12212,152)`, `(4,16,512,130,10,652,12,1722,130)`, `(1→2,256,146,70,472,11,788,146)`,
`W2 (136,158,10,433,129)`, `S = 3`, 598,016 oracle cells, 5,911 reads, 832 salts). Padding is 1.6× the data.

**Prover work (paper multiplication counts, B01):**

| term | Rust crate (my count, same butterfly formula) | B^sm at 2^17 (B01 §5.2 / §0) |
|---|---|---|
| level-0 encode | 16 cols × (65,536/2) × 14 = 7,340,032 | `2N(log2N−3)` = 3,670,016 |
| zero-check + `eq` | none | 1,703,987 (option A only) |
| `σ1` | form copy, small | 524,206 for R1CS rows; about `N` ≈ 131k for an opening (assumption) |
| folds, kernel updates, levels ≥ 1, rest | stage-0/1, 0.36 ms kernel | 541,648 + 249,856 + 346,112 + 19,231 |
| total | about 7.5M+ | 7,055,056 (full B^sm); about 4.96M opening without zero-check and with cheap σ1 |

Ratio B^sm / crate: about 0.65 (option B), about 0.9–0.95 (option A, keeps zero-check). Hash work: leaves
43,008 (32,768 + 4,096 + 2,048 + 2,048 + 1,024 + 1,024) vs 65,536 for the crate's tree 0, plus salt bytes per leaf
(a 16–32 B salt may add one SHA-256 block to a row of about 290 B: up to +20%).

**Timing estimates (serial, same machine class):**

| quantity | today (measured) | option B **[E]** | option A **[E]** |
|---|---|---|---|
| commit + open | 25.3 ms | about 14–21 ms | about 20–27 ms |
| verify | 1.87 ms | about 1.5–2.5 ms (`V_pf` 231,077 mults at 2^17, B01) | same |
| proof | 151,876 B | see below | +about 7 KB (`3ℓ+1` masks etc.) |

So "binary commit+open about 25 ms" is **kept or improved** if the shape is padded to 2^17 and the fold/encode kernels
are as optimised as the crate's; it is not guaranteed, because the crate's SIMD butterfly and SHA paths would have to
be carried over (RUST_ADAPT P0 copies `field.rs/code.rs/merkle.rs`). Whole-credential effect: ±10 ms of 394.6 ms,
below 3%, i.e. inside the three-sample noise of the phone report.

**Proof size (BD-3 template of B02 §7.3, cap level 7, my arithmetic):**
openings `Σ t·(16w + σ + 32(d−7))` over trees `(d, w, t)` = `(15,16,152), (12,16,130), (11,2,146), (11,1,146 for G_a),
(10,1,129 for W2), (10,1,129 for G2)` = 218,496 B at σ=16 or 231,808 B at σ=32; six tree caps 24,768 B; explicit cells
703 × 16 = 11,248 B. Total **about 254,516 B (σ=16) to 267,828 B (σ=32)**, i.e. ×1.7–1.8 of 151,876 B, adding about
103–116 KB to the 314,588 B credential proof (+33–37%). The salt length σ is not fixed by any hiding proof (B02 IC-10),
so 16/32 are placeholders. The growth comes from six salted oracles and rate 1/4; the crate gets fewer queries from
rate 0.159 and a two-stage schedule but pays 8 full mask columns.

**Honest reading.** Time: no regression expected. Size: a real regression against the current backend. The
credential's **security gap shrinks** (Lean ledger `Σκ ≤ 2^-100` replaces the unreviewed "110 bits per round"), but
none of the compiled-layer proofs exist. A padding amendment (IC-21) would cut B^sm costs roughly linearly (about
0.62× at an exact fit, **[E]**).

---

## 4. How the credential backend and `r1cs-zk` (RUST_ADAPT) should relate

Facts: RUST_ADAPT v1.x plans a new workspace `rust/r1cs-zk/` (`core`, `bizook`, `zook391`), freezes `rust/bizook`
(`PLAN.md` §0 item 1, §3), and implements only an R1CS front end (`PLAN.md` §3 layout; §4.4). The credential builds
against `rust/bizook` by path/hash (`../anonymous_credentials/BACKEND_SELECTION.txt`). The `ProductClose` interface
list in §3 has no opening front end.

Recommendation **[PLAN-level, mine]**:
1. **One protocol implementation.** Put the back end (levels, pads, SM2 masks, terminal, salted Merkle, factored
   kernel) in `r1cs-zk-core` once. Add a `FrontEnd` trait with two implementations: `R1csFrontEnd` (planned) and
   `OpeningFrontEnd` (IC-15/17/18: extended witness, gadgets, late form). Both end in `(σ1, σ2, µ)`; this is the
   same cut PACKING_STUDY §0.2 uses for packing.
2. **No further work in `rust/bizook`.** It stays frozen as the pinned reference and as the "descriptive-only"
   appendix object (B02 §6).
3. **Credential delivery** = a thin crate in the workspace exporting the `bz3_*` symbols with a new wire version
   (IC-20) over `OpeningFrontEnd`; the C++ adapter is unchanged. Only then does the credential repo switch its path
   and re-pin.
4. **Zook side.** `zook391` is for the paper comparison (odd characteristic). The credential's second backend (native
   `F_q`, crate `whir`, masked WHIR-style layer) is **not** covered by either plan and keeps its unproved masking; the
   shared `zq_*` argument shape suggests a common Rust trait `LinearOpening`, but nothing proved links them.
5. **Cost.** My estimate of the extra implementation for `OpeningFrontEnd` on top of the planned P3: about 8–12
   engineer-days **[U]** (no zero-check, simpler than the 22-day R1CS front end).

This avoids two unrelated bizook implementations: after the switch there is one back end, one test suite
(RUST_ADAPT §6 tiers), and the credential is a consumer of it.

---

## 5. NOT proved (state verbatim wherever this item is cited)

- **Prime-field backend.** The capstone is `[CharP F 2]` throughout; Zook's ZK needs `char ≠ 2`. The credential's
  `F_q` backend (`whir`, `zq_*`) has no theorem. A shared opening interface does not change this.
- **GKR layer.** The frontend that turns the credential into forms `a`, targets `b`, triples and members
  (`tree_zk.h`) is outside every Lean statement here (B02 D1/D36; `BACKEND_SELECTION.txt` "composition needs
  GKR/frontend correctness").
- **Cross-domain linking.** Linking the binary-domain commitment to the native-`F_q` commitment is a frontend duty;
  nothing proved.
- **Whole-protocol security.** The credential proof is a GKR frontend plus two backends; no composition theorem.
- **Compiled/Fiat-Shamir security.** Merkle binding, salted-leaf hiding at every oracle, FS in ROM/QROM, DRBG
  (B02 §7.3, IC-10, IC-12). Also not claimed: malicious-verifier or multi-session ZK, reuse of a commitment.
- Also not proved: the opening theorem itself (this item is a plan), the `μ`-weighted squaring batch, the subfield
  identification lemma, the adaptive-form composition, any numeric profile at `n_ext = 81,722`.

---

## 6. Unresolved questions

1. **Which design:** option A (R1CS plus late linear claim, smaller Lean delta, keeps zero-check cost) or option B
   (native opening front end, cheaper in Rust, much more Lean)? The answer depends on whether the paper wants "R1CS
   as one front end" to be literally the same theorem family.
2. **Adaptive form at the contract level:** may `KnowledgeSound` be extended with a prefix-dependent statement, or must
   the form be a verifier input of the IOP? Needs the coordinator or contract owner.
3. **Admissible `N`/`p`:** pad to 2^17 or ask for a SPEC amendment (SPEC §19.2). Padding is 1.6× the data.
4. **Subfield identification:** is a Lean lemma `{x | x^(2^16)=x}` = a `2^16`-element subfield in scope, or is
   membership declared an application semantic?
5. **Salt length σ** and the hiding proof (decides the 254–268 KB estimate).
6. **Per-triple gadget placement:** `W1` (cheap terminal) assumed in §1.6; the privacy argument for `ρ_k` inside
   `W1`'s pad budget (`κ0 = t0`) is not checked here.
7. **Measurement:** all of §3 is an estimate; the first real number needs RUST_ADAPT P3/P4 plus an opening front end.
8. **Source discrepancies noticed:** B02 cites SPEC v3.3.1 while `SPEC.md` is v3.4 (RUST_ADAPT uses 3.4);
   `tree_zk.h` exists durably only as the patched copy under `anonymous_credentials/evidence/bizook-window-2026-11-19`
   (B02 used a `/private/tmp` clone). I used the evidence copy.
