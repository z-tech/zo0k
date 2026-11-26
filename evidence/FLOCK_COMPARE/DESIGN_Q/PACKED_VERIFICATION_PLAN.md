# Packed front-end (Design Q) — formal-verification plan

**Written for:** whoever scopes and drives the second Lean cycle (the user, and the Lean swarm coordinator).
**Status:** planning only. No Lean written. This turns "packed-FE verification: months, unstarted" into a
concrete backlog, mapped onto the already-certified core.

## 0. What is already done (the baseline we build on)

The **core Zook IOP is certified** (verified live 2026-11-26): `Bizook.Capstone.H04All.corollary_profileAll`
— premise-free, GF(2^128), char 2, sizes 2^16..2^24, **completeness + knowledge-soundness (named extractor)
+ HVZK error-0 (named simulator)**, `#print axioms` = `[propext, Classical.choice, Quot.sound]` only, 0 real
sorries. Plus all 41 component/algebra targets: masks M01-M06, packing K01-K08, squaring Q01-Q05/A01-A03,
joint J01-J05, sumcheck S01-S06, components P/R/V. The packed front end REUSES this core; it does not redo it.

The packed layer's novelty is exactly the 12 steps **N1-N12** of `protocol/PROTOCOL_Q.md` §5. This plan
classifies each by how much of the certified core it reuses, and what is genuinely new.

## 1. The 12 obligations, classified

Legend — **Reuse**: discharged by instantiating an existing certified target; **Adapt**: a proved lemma in a
new form (bounded extension); **New**: needs a fresh proof; **Ext**: rests on an external result we do not
prove; **Compl**: a completeness (not security) obligation.

| N | obligation | core it leans on | class | effort | fallback |
|---|---|---|---|---|---|
| N1 | packed relation + layout: witness = bit-decomp of decoded cells; `a,b := Az,Bz` | K08 `coordinate_complete` (per-cell) | **New** (the packed *capstone* + the one shared index map `wpart`/`sigma1`, SPEC 8.4) | **high** | — |
| N2 | masked skip round | mask bijection → M0x; "`Comb` non-zero" → **Flock paper App. A** | **New + Ext** | **high** | SPEC mask (+1 msg) |
| N3 | sum-zero cubic mask, hidden constant | SPEC SM1 + one monomial; M01-M06 | **Adapt** | **med** | SPEC's proved mask |
| N4 | three-cell product gadget | Schwartz-Zippel (`Model/SchwartzZippel.lean`) | **New** (variant; order `λ,(T,U),α` load-bearing) | **med** | SPEC gadget (+~35 KB) |
| N5 | masked lincheck on triples + pin | "exactly a SPEC fold stage (SM1, F^sm w/o code)" | **Adapt + small New** (pin / all-zero-triple exclusion) | **med** | — |
| N6 | trace-dual Horner link `V=Σ D_k^{2^k}` | K04 (Frobenius ring identity) | **Reuse + New** (batched form) | **low-med** | — |
| N7 | batched squaring check | **Q01-Q05 / A01-A03** (squaring identity, DONE) | **Reuse** + `μ→μ²` bijection batching | **low-med** | — |
| N8 | F2-linear kernel in back end | factored kernel SPEC 12.4 + K04 (`Frob∘eq`) | **Adapt** | **med** | — |
| N9 | pads over body `3·2^x`; level-0 **union domain** | Rule 2 = SPEC's proved pad lemma | **New + infra gap** | **high** | — |
| N10 | reshape map | Lean LAY-DP map | **Adapt** (`basis_block_factor` w/ digit `top<3`) | **med** | — |
| N11 | profile + proof-of-work soundness | — | **New / out-of-IOP-scope** | **high** | — |
| N12 | three sub-instance runs = padded instance | — | **Compl** (exactness of the `eq(τ_hi)`-weighted split) | **med** | run padded instance directly |

## 2. The real long poles (where the months go)

Most of N1-N12 is reuse or bounded adaptation of the certified core. Three items are the genuine risk:

- **N1 packed capstone** — the top-level statement that ties the packed relation, the extractor's `wpart`,
  and `sigma1` to one index map (SPEC 8.4). Everything else plugs into it. This is the analogue of the core
  `corollary_profileAll` for the packed layer, and it must be stated before the rest can discharge against it.
- **N9 level-0 union domain** — `n_0` is **not a power of two** (10 sixteenths = 10·2^17), and the current
  Lean `RSLevel` infrastructure does not cover non-power-of-two evaluation domains. Plus the two-factor pad
  argument (Rule 1) and INV-7' are unproved. This is a Lean *infrastructure* gap, not just a missing proof —
  likely the single hardest piece, and it touches the RS-code layer that may be upstream in z-lean.
- **N11 proof-of-work / profile soundness** — grinding soundness is a statement about the **compiled**
  (Fiat-Shamir + Merkle / BCS) protocol, which is *outside* the IOP capstone (the core already treats
  compilation as out of scope). Honest options: (a) keep the same boundary — verify the IOP, state PoW/FS
  soundness as the compiler's assumption (what the core already does); (b) build a compiler model (much more).
  **Recommend (a).** It keeps the packed layer at the same verification boundary as the certified core.

**One external dependency:** N2's soundness rests on Flock paper Appendix A (pinned-constant F2-independence).
Either prove it (new, moderate) or carry it as a single named assumption. Recommend: state it as an explicit
hypothesis first (so the rest of N2 closes), prove it later.

## 3. A de-risking lever, and its cost

N3 and N4 have **fallbacks to already-certified SPEC constructions** (the proved sum-zero mask; the proved
product gadget that commits `σ` in `W2` before `λ`). Swapping to the fallbacks collapses N3/N4 to *reuse* and
removes two "New" items — but the N4 fallback costs **~35 KB** of proof (choice C3). With only ~6 KB of
current margin under Flock's 436,559 B bar, taking the N4 fallback would push the proof back **over** the bar.
So the size win (changes A+B) and the easy-verification path (N4 fallback) are in tension; pick per priority.

## 4. Proposed sequencing

1. **Phase 0 — state N1 (packed capstone) + the shared index map.** Nothing discharges until this exists.
   Also fix the N11 boundary decision (recommend: IOP-level, PoW as compiler assumption).
2. **Phase 1 — the reuse/adapt cluster** (parallelizable once N1 is stated): N7, N6, N8, N5, N3, N10. Each is
   an instantiation or bounded extension of a certified target; this is where the "41 targets done" pays off.
3. **Phase 2 — the hard/new:** N9 (non-power-of-two domain infra + two-factor pads), N2 (skip-round
   soundness + the Flock App. A lemma), N4 (new gadget or fallback-with-size-cost).
4. **Phase 3 — completeness:** N12 (sub-instance split exactness) + assemble the packed capstone, `#print
   axioms`, confirm only the 3 standard axioms.

Keep it **logically separate** from the core (user's instruction): the packed development depends on the
core and on protocol-neutral RS/mask lemmas (z-lean-upstreamable, no bizook/zook names), but the packed-
specific assembly never mixes into the core or into z-lean.

## 5. Honest effort read

The reuse cluster (Phase 1, 6 items) is weeks, not months, *because* the core is done. The schedule is set by
Phase 2: N9's non-power-of-two domain is a real infrastructure build, and N1's capstone statement is exacting.
N11, if kept at the IOP boundary (recommended), is a scoping decision, not a proof. Net: a focused second
cycle, with N9 the critical path. This is the backlog the coordinator needs; starting it needs the user's
go-ahead in the coordinator session (and z-lean work stays user-authored).

*Sources: `protocol/PROTOCOL_Q.md` §5 (N1-N12), `evidence/PACKING_STUDY`, the certified core
`Bizook/Capstone/Work/H04All.lean` + component targets. This doc is planning; nothing here is proved.*
