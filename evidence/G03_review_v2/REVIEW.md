# Independent review of the G03 construction, SPEC.md version 2 (family `B[Σ]`)

Reviewer: session `bizook-6b`, 2026-11-19. Role agreed with the coordinator: review only, no second
specification. I wrote only inside `evidence/G03_review_v2/`.

## 0. Verdict

**Accept the construction `B[Σ]` as the single authoritative protocol, with the findings below.**

- I found no soundness flaw and no privacy flaw in the recursive construction.
- Handoff questions 7.1 to 7.4 are answered here with general paper derivations (§2 to §5). They are
  not left as "pending Lean": each is a short argument from stated hypotheses, and the only external
  inputs are two ArkLib theorems whose statements I read (§3).
- One decision is not mine or the swarm's to make, because it changes what the paper can claim: the
  full-size blinder `G1` gives a zero-knowledge overhead of about 2x (§6, F1). It is the user's call.
- Six smaller findings concern the document, not the mathematics (§6, §7).

What this verdict does not cover is listed in §9.

## 1. What was reviewed

| item | sha256 |
|---|---|
| `evidence/G03/SPEC.md` (reviewed revision; copy in `snapshots/SPEC_0d9f15ab.md`) | `0d9f15ab5ebec6a8…` |
| `evidence/G03/checks/g03_rcs_check.py` | `0a7772456f060bcd…` |
| `evidence/E00/E00.md` (read as input, not ratified here) | `cc0a71942b8352439…` |
| `evidence/G03_soundness/ANALYSIS.md` | `be93f8697ce0203e…` |

SPEC.md changed three times while I read it (`0e1b594a…`, `93d05350…`, `0d9f15ab…`). I diffed the last
two: the protocol sections are identical, and the changes are evidence labels and the E00 table. The
first revision lacked the power-of-two condition E-pow2 and §12.4's split of verifier work; both are in
the reviewed revision.

Reruns (outputs in `snapshots/`): `g03_spec_check.py` and `g03_params.py` reproduce their stored `.out`
files exactly. `g03_rcs_check.py` now reports 7/7 (it gained R6, the switch round). These are regression
evidence over toy fields and are not used as proofs anywhere below.

Notation follows SPEC.md. `n, K, δ` without index mean the stage in question, and `dist = n − K + 1`.
A-radius is `0 < δ` and `2δn ≤ n − K`, so `2δn < dist`.

## 2. Question 7.1: soundness of the fold, switch and terminal rounds

All four statements are for a fixed prefix (everything sent before the challenge in question) and an
arbitrary, possibly malformed prover. "Close" is SPEC §3's row-wise closeness at radius `δ`.

Two facts are used throughout.

- **U (uniqueness).** At most one codeword is `δ`-close to a given word, because two would agree on
  at least `n(1 − 2δ) > n − dist` rows.
- **CA (correlated agreement on a line).** For words `a, b` over the interleaved code `C^m`: if `(a, b)`
  are not jointly `δ`-close to `C^m × C^m` on a common row set, then `a + θ·b` is `δ`-close to `C^m` for at
  most `ε_ca·|F|` values of `θ ∈ F`. §3 gives `ε_ca ≤ n/|F|`.

Only CA is needed. No step below uses the "mutual" part of MCA.

### 2.1 Fold round `(s, j)`: bound `(n_s + 2)/|F|`

Let `O` be the current word with `m'` columns, split into halves `lo, hi` with `m'/2` columns each, so
`fold_θ(O) = lo + θ(lo + hi)`. The prover has sent `(c0, c2)`. Bad event: `¬D_{s,j−1} ∧ D_{s,j}`.

`D_{s,j}` contains `Ok2`, so assume `Ok2`. Then `¬D_{s,j−1}` splits into two cases.

1. *`O` is not `δ`-close to `C^{m'}`.* A word with `m'` columns is close to `C^{m'}` exactly when its two
   halves are jointly close to `C^{m'/2}`, and `(lo, hi)` are jointly close exactly when `(lo, lo + hi)`
   are. So `(lo, lo + hi)` are not jointly close, and by CA `fold_θ(O)` is close for at most `n_s` values
   of `θ`. For every other `θ`, `D_{s,j}` is false.
2. *`O` is `δ`-close to `Enc(v)` but `Σ_b ⟨v_b, k_b⟩ ≠ run_{j−1}`.* On the agreement rows `fold_θ(O)` equals
   `Enc(fold_θ v)`, for every `θ`, so by U the decoding of `fold_θ(O)` is `fold_θ(v)`. The true round
   polynomial `h*(θ) = Σ_{i<m'/2} ⟨fold_θ(v)_i, fold_θ(k)_i⟩` has degree at most 2, and
   `h*(0) + h*(1) = Σ_b ⟨v_b, k_b⟩`. The verifier's polynomial `ĥ` has degree at most 2 and satisfies
   `ĥ(0) + ĥ(1) = run_{j−1}` by construction (`c1 := run + c2`). So `ĥ ≠ h*`, and `D_{s,j}` needs
   `h*(θ) = ĥ(θ)`: at most 2 values of `θ`.

Total: at most `n_s + 2` bad `θ`. This matches SPEC §8.4.

### 2.2 Switch round `s < S−1`: bound `(1 − δ_s)^{t_s} + 1/|F|`

Let `F_s` be the fully folded single-column word of stage `s`, `k'` the folded kernel and `run` the
running value. The prover has sent `O_{s+1}`. The challenge is `(Q, ζ)`. Bad event:
`¬D_{s,μ_s} ∧ D_{s+1,0}`.

`D_{s+1,0}` requires `O_{s+1}` to be close to some `Enc(v')`; `v'` is unique by U and fixed before the
challenge. If no such `v'` exists the bad event is empty. Let `v'|` be the first `K_s` cells of the
flattened `v'`. Unfolding SPEC §7.2, the kernel claim of `D_{s+1,0}` is

    Σ_q ζ_q·e_q = run + ⟨v'|, k'⟩,   where  e_q := Enc_s(v'|)[Q_q] + F_s[Q_q].        (*)

Cells of `v'` beyond `K_s` do not appear, since the reshaped kernel is zero there. Assume `Ok2` and
split `¬D_{s,μ_s}`:

1. *`F_s` is not `δ`-close to `C_s`.* Then `Enc_s(v'|)` agrees with `F_s` on fewer than `(1 − δ)n` rows.
2. *`F_s` is close to `Enc_s(v)`, `⟨v, k'⟩ ≠ run`, and `v'| ≠ v`.* The rows where `Enc_s(v'|) = F_s` lie in
   `{Enc(v'|) = Enc(v)} ∪ {F_s ≠ Enc(v)}`, of size at most `(K − 1) + δn ≤ (1 − δ)n` by A-radius.
3. *`F_s` is close to `Enc_s(v)`, `⟨v, k'⟩ ≠ run`, and `v'| = v`.* Then the right side of (*) is nonzero.

In cases 1 and 2, all `e_q = 0` with probability at most `(1 − δ)^t` over `Q`. In every case, if some
`e_q ≠ 0` then (*) is a nonzero affine equation in the independent `ζ_q` and holds with probability
`1/|F|`; if all `e_q = 0` in case 3, (*) is false. Repeated positions are harmless because each query
index has its own `ζ_q`.

Total: `(1 − δ_s)^{t_s} + 1/|F|`. This matches SPEC §8.4. It needs no out-of-domain sample and no
list-decoding argument, which is why Zook's Lemma 9.10 is not the right source here.

### 2.3 Terminal round: bound `max((1 − δ_{S−1})^{t_{S−1}}, (1 − δ_2)^{t_2})`

The prover has sent `v^{(S)}` (and `u2` earlier). Under `¬D_{S−1,μ}` exactly one of these holds:

- `Ok2` fails: `Enc_2(u2)` agrees with `Y2` on fewer than `(1 − δ_2)n_2` cells, so all `t_2` checks pass
  with probability at most `(1 − δ_2)^{t_2}`.
- `Ok2` holds and `F_{S−1}` is far, or it is close to `Enc(v)` with `v^{(S)} ≠ v`: as in 2.2, agreement
  is at most `(1 − δ)n`.
- `Ok2` holds, `v^{(S)} = v`, and the kernel claim is false: the verifier's kernel check fails outright.

The cases are exclusive for a fixed prefix, so `max` is correct and E00's sum is not needed.

### 2.4 The `γ` round and the link into the recursion

I re-derived the two-code inclusion N6. With no CA event for `(G1, W1)` or `(G2, W2)`, `C_γ` forces
both pairs jointly close, so `D1, D2 ≠ none` and by U the close codewords are `dec(G_i) + γ·D_i`. The
aggregate is then an affine equation in `γ` whose `γ`-coefficient is nonzero under `¬C_η`. Bound
`(n_0 + n_2 + 1)/|F|`.

The link `¬C_γ ⇒ ¬D_{0,0}` for every `u2` is correct: if `Ok2` holds then `u2` is the unique close
message of `Y2`, so a `v1` satisfying `D_{0,0}` would satisfy `C_γ`.

### 2.5 Message order

The arguments above need exactly this order, and SPEC §5.2 has it: `G1, G2, µ'` before `γ`; `(c0, c2)`
before `θ`; `O_{s+1}` before `(Q_s, ζ_s)`; `v^{(S)}` before `(Q_{S−1}, S2)`; `u2` before the first
post-`γ` challenge. Moving any of these after its challenge breaks the corresponding case.

## 3. Question 7.2: the interleaved proximity factor

There is **no column factor**. I read the two cited statements in the pinned ArkLib
(`.lake/packages/Arklib`, commit `51a35e41`):

- `ProximityGap.rs_mcaError_le_of_le_relUDR` (`BCIKS20/EpsCa.lean:179`): for `0 < δ ≤
  relativeUniqueDecodingRadius`, `mcaError (AffineLineGenerator F) (ReedSolomon.code domain deg) δ ≤
  |ι|/|F|`.
- `ProximityGap.mcaError_interleaved_eq` (`Errors.lean:1063`): for `0 < t`,
  `mcaError (AffineLineGenerator F) (C ^⋈ (Fin t)) δ = mcaError (AffineLineGenerator F) C δ`.

Together they give `n_s/|F|` for the `m`-column interleaved code at the same `δ`, which is the term in
SPEC §8.5. Neither file contains `sorry`; transitive axioms are G01's audit, which I did not repeat.

Bridges that are still Lean work, not open mathematics (task C03):

- ArkLib's bound is in `ENNReal` and needs `SampleableType F`; the ledger is rational.
- `Close^m_δ` (a common row set of size at least `n(1 − δ)`) must be identified with ArkLib's relative
  distance on `C ^⋈ (Fin m)`, and row-major storage with its interleaving.
- The image of the novel-basis encoder must be identified with `ReedSolomon.code` (C01).
- §2 uses only the correlated-agreement consequence. `mcaError ≥ epsCa` in ArkLib, so the MCA bound
  is sufficient.

The z-lean bound with its `(ℓ + 2)` radius factor is not needed for this construction.

## 4. Question 7.3: joint HVZK through the whole recursive transcript

**Claim.** For every admissible `Σ`, satisfying `(x, w)` and verifier randomness `ρ`, the honest view
equals the simulator's view in distribution exactly.

**Derivation.** Fix `ρ`. Let `Y := (T_sc, (T,U), W1 rows at set Q_0, W2 cells at set S2, u1, u2)`.

1. `Y` is uniform on its range for every `w`. Order the prover's coins as masks, `(ρ1, ρ2)`, `p1`, `p2`,
   `g1`, `g2`. Each block of `Y` is a bijective (or, for the pads, surjective linear) image of its own
   coin block, shifted by a quantity that depends only on `w`, `ρ` and earlier blocks:
   - `T_sc` is `observe(masks)` plus a `w`-dependent shift (A1/A2);
   - `(T, U) = (ρ1, ρ2) + λ(a, b)`;
   - the `W1` rows at `|set Q_0| ≤ κ_0` distinct points are, per column, a surjective image of that
     column's `κ_0` pads plus the message part (`prefix_evaluation_surjective`); likewise `W2` with `p2`;
   - `u1 = g1 + γ·f1` and `u2 = g2 + γ·f2`, where `f1, f2` contain only earlier blocks.

   A block-triangular map of this form sends the uniform distribution to the uniform distribution.
2. Every other cell the verifier reads is a function `Ψ(x, ρ, Y)` that does not mention `w`:
   - `µ' = ⟨u1, σ1⟩ + ⟨u2, σ2⟩ + γµ`, using `⟨f1, σ1⟩ + ⟨f2, σ2⟩ = µ`, which holds because `(x, w)`
     satisfies the relation;
   - `G1` rows at `Q_0` are `Enc(u1)[q] + γ·W1[q]`, and `G2` cells at `S2` likewise;
   - every fold message, every cell of every `O_s` with `s ≥ 1`, and `v^{(S)}` are computed by the honest
     post-`γ` algorithm from `(u1, ρ)` alone, since that algorithm uses no further coins.
3. The simulator samples `Y` uniformly and outputs `Ψ`. Averaging over `ρ` finishes the proof.

**Accumulated openings.** This is the point the handoff asks about. Openings across levels are
correlated, but all of them are functions of the single uniform vector `u1`. So intermediate oracles
need no pads and no read budget, and the only budgets are `|set Q_0| ≤ κ_0` and `|set S2| ≤ κ_2`,
where `W1`/`G1` and `W2`/`G2` are read at the same positions. There is no per-stage hybrid and no
accumulated error; `ζ = 0`.

I checked the edge cases `γ = 0` and `λ = 0` by hand; the argument does not use invertibility of any
challenge.

Still required in Lean (not open mathematics): A1/A2 (mask link), A4 (pad surjectivity jointly for the
two words), and the statement that the post-`γ` algorithm is a function of `(u1, u2, ρ)`.

## 5. Question 7.4: extractor access through recursion

`E_B` reads only `Π_1`, takes no challenge, and is the same for every `Σ`. Recursion does not change
it: every later claim refers to decodings of strings fixed before their challenges, and §2's bounds are
about those claims. With `Valid := cs.Sat x (E_B x Π ())`, the first bad event is `C_1`, which is false
whenever `D1 = none`, so the state after the first prover message is false for every `Π_1`, as the
contract's empty-state law requires.

Open, and correctly labeled as such in the SPEC: agreement of the explicit decoder (per-column
Berlekamp–Welch or Gao plus the common-agreement check) with the analysis definition `dec` (C07/B01).
The argument is standard, since per-column radius `⌊δ_0 n_0⌋ < dist/2`.

## 6. Findings on efficiency and scope

**F1 (decision for the user; affects the paper's claim).** `B[Σ]` commits a full-length blinder `G1`
beside `W1`. Consequences at every size:

- oracle length and commitment work are about 2x the non-private protocol (`|Π| ≈ 2·m0·n0`);
- level-0 reads are `2·m0·t0` cells, which is 3,936 of 9,760 at `N = 2^20` in Profile E′.

Zook's stated contribution is a zero-knowledge overhead of `1 + o(1)`, and it describes `≥ 2x`
overhead as the problem it solves. So `B[Σ]` extends Zook to characteristic two with perfect HVZK and
code switching, but it does not reproduce Zook's overhead. This is E00's open decision D-2; E00
recommends the full mask and records the small-mask route as U-E2.

The small-mask alternative is a different privacy proof, not a parameter change. It needs pads
`κ_s ≥ t_s` at every level, degree-2 suffix masks for every fold sumcheck (G02 A9/A10), a masked
terminal, and a joint argument across levels that is no longer one triangular map. None of that
exists yet. Its soundness side would reuse §2 unchanged.

My recommendation: freeze `B[Σ]` with the full mask so G04 to G06 can proceed, state the 2x overhead
plainly, and track the small-mask route as a separate, non-blocking research item. I flag it because
it should be decided knowingly, not by default.

**F2 (limitation to state).** The construction is unique-decoding only, which is why `t ≈ 123` to `151`
per level. Zook works in the list-decoding regime. Over GF(2^128) this is a justified choice, since
the list-regime proximity errors do not fit a `2^-100` budget at these lengths, but the paper must not
suggest Zook's query counts.

**F3 (limitation, correctly stated in the SPEC).** Verifier time is `Θ(nnz + N)`; only reads and the
proof-dependent work shrink. No sublinear-verifier claim is available.

**F4 (profile inconsistency).** §13's table is Profile E (`K_s` = 4104, 257, not powers of two), which
does not satisfy E-pow2, while §12.5 cites Profile E′ (8192, 512; reads 9,760 at `2^20`) for FC-7 and
FC-11. §0 still quotes 8,625 reads. The proposed final profile should be E′ everywhere, or the SPEC
should say that E does not get the tensor shortcut.

**F5 (untested shortcut).** The factored-kernel evaluation of §12.4 is not exercised by any check;
the scripts compute kernels densely. It is an identity (`basis_block_factor`), so the risk is in the
bit-order convention, not the mathematics. A regression "factored kernel = dense kernel" on a toy
schedule would close it.

**F6 (admissible range).** §12.5(e) notes that the `2^-100` budget was exhibited only for `N ≤ 2^24`
with `m0 = 16`, because of the `n_0/|F|` terms. That range belongs in the theorem's GF(2^128)
corollary statement, not only in a reconciliation note.

## 7. Findings on the document

- **F7 (revisions).** The SPEC changed three times in 25 minutes and the v1 text survives only in a
  session scratchpad. Before G03 closes, one revision should be pinned by hash in the ledger and v1
  kept in `evidence/`.
- **F8 (dangling references).** §0.1 cites "§19.1 T1, T2, T3" and the header cites §21; neither exists
  in the reviewed revision.
- **F9 (two delta lists).** SPEC §17 has 17 items and E00 §8 has 23, with clashing `D`-numbers. E00's
  list has items the SPEC's lacks: Rust commits before the statement is known (E00 D2), the form is
  bound only by its hash (D17), unsalted leaves (D16), and the DRBG and one-opening flag (D19). I
  checked both against `rust/bizook/DESIGN.md` and found no wrong entry. B00 should start from E00's
  list.

## 8. Classification of what remains

| item | class |
|---|---|
| Fold, switch, terminal, `γ` inclusions (SPEC O3; handoff 7.1) | **Resolved on paper** (§2). Lean pending: C05/C06. |
| Interleaved factor (handoff 7.2; E00 U-E4) | **Resolved**: library statement, no factor (§3). Lean bridges pending: C01/C03. |
| Joint HVZK (handoff 7.3) | **Resolved on paper** (§4). Lean pending: M01, M04, M05, C08. |
| Extractor access (handoff 7.4) | **Resolved on paper** (§5). Decoder agreement pending: C07/B01. |
| Front-end rows `τ, ε, α, λ, η` | Reviewed in G02 for B0 and unchanged here; not re-derived by me. |
| Full mask versus small mask (E00 D-2) | **Open decision**, user-level (F1). |
| E00 thresholds D-3, decoder exponent D-4, index D-5 | Open decisions; not assessed here. |
| Small-mask code switching in characteristic two (E00 U-E2) | **Unresolved mathematics**; not needed for `B[Σ]`. |
| Zook Nov-16 revision | External; `B[Σ]` imports no Zook theorem. |
| Merkle, Fiat–Shamir, leaf hiding | Out of scope by design. |

I found no obstruction.

## 9. Not covered

- No Lean was written or built, and I did not repeat G01's axiom audit.
- I did not re-derive the front-end algebra (I4, I5, the mask identity A1); I relied on the G02 review.
- I did not check the `norm_num`-level arithmetic of the profiles beyond rerunning `g03_params.py`.
- I did not assess E00's criteria as criteria; where I cite FC rows it is as input, not ratification.
- I did not read the outputs of the parallel workers (`G03_privacy`, `G03_recursive_soundness`,
  `G03_proximity`, `E00_review`); they were empty or absent when I finished. Agreement or disagreement
  with them should be reconciled by the lead.
