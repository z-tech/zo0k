# T8: trace-based bit packing vs the current front-end link (Round 5, worker D, 2026-11-30)

Labels: **[M]** measured on the benchmark host; **[C]** counted from the zx6-comb source; **[E]** estimate;
**[P]** published statement (abstract only, see §1); **[ours]** our own derivation, unreviewed.

## 0. Outcome first

**Closed as a small, bounded opportunity. Nothing to build.** A trace-based link would remove the 127-step squaring chain,
its 129 auxiliary W2 cells and the batched squaring check. It would not remove a pass over the witness, a claim the
opening must prove, or any geometry constraint.

- **What it can remove [M, stand-in]: at most about 0.57 ms of prover time.** That is the whole link op mix, measured
  single-threaded on the benchmark host. Almost all of it (0.52 ms) is the four `frob_sum` calls and their orbits. The
  127-squaring chain itself takes **3 µs**.
- **About 0.45 ms of that is reachable without any protocol change [E].** Interleaving the 128 independent orbit chains
  and running the four `frob_sum` calls on separate threads keeps the proof bytes identical. §5 hands this to the
  coordinator for the T9 list.
- **Proof bytes: about −2 to −4 KB gross [C/Mod].** This comes from u2 (129 fewer cells in the terminal) and about 9 fewer
  W2 queries. A trace-based ZK link would add its own masked values, probably about 128 cells (≈2 KB), so the net change
  is about 0 to −2 KB.
- **Verifier: up to about 0.26 ms of its 1.5 ms front end [E].** This is the two `frob_sum` calls inside `lam_coefs`.
- **The paper's full text could not be obtained** (§1). Its exact ZK construction and soundness theorem are therefore not
  checked here. This conclusion does not depend on them. The removable set below is bounded by the current code, and the
  replacement's kernel has the same form as today's (§3, item K).

## 1. Sources and the access blocker

- **Abstract page, read in full:** https://eprint.iacr.org/2026/2770, "Sumcheck bit packing", Frigo and shelat (Google).
  Received 2026-11-04, approved 2026-11-06, CC BY.
- **Full text: blocked.** Every route below was tried on 2026-11-30.
  - `https://eprint.iacr.org/2026/2770.pdf`, `/archive/2026/2770-20261104.pdf`, `/archive/2026/2770-20261106.pdf` and
    `/archive/versions/2026/2770` all return HTTP 403 with a Cloudflare JavaScript challenge ("Just a moment... Enable
    JavaScript and cookies"). WebFetch also gets 403.
  - The Wayback Machine returns 404.
  - Web searches found no author or arXiv copy. The Longfellow IETF drafts are related work by the same authors, not
    this paper.
  - No copy exists on this machine (Spotlight search for 2770, "bit packing" and Frigo).

  The challenge was not bypassed. **To unblock, the user can save the PDF to `~/Desktop/2026-2770.pdf`, as was done for
  2026/391.**
- **What the abstract states [P]:**
  - m bits are packed per GF(2^m) element, and linear claims about the individual bits are verified.
  - Prior work falls into three groups: (a) packing only 4 bits [Fs24]; (b) tensor-structured claims plus extra sumcheck
    rounds [DP23, DP25]; (c) Frobenius automorphisms [Koc26].
  - The new reduction uses only the GF(2)-linearity of the trace and has soundness error 2^-m for arbitrary bit-linear
    claims.
  - Zero knowledge comes from a characterization of trace-zero elements and works over any hiding linear commitment.
    It needs only linear constraints, whereas prior work verifies O(m²) or O(m) quadratic constraints.
- **Where zx6-comb sits:** it is a category-(c) design with **O(m) quadratic constraints**: 127 committed squares
  q_k = h_k². DESIGN_Q/protocol/PROTOCOL_Q.md describes it in Step 7 (N6, the trace-dual Horner link) and Step 8 (N7,
  the batched squaring check). The historical PACKING_STUDY (git `46ef064`, `evidence/PACKING_STUDY/STUDY.md` §2) already
  compared categories (b) (DP ring switching) and (c), and chose (c) for its ZK cost.

## 2. The current link, obligation by obligation [C]

Source: `src/zx6-comb/qe2e_fe_x86.rs`. Line numbers refer to that copy.

| # | Obligation / object | Where | Size / work |
|---|---|---|---|
| L1 | Bit-level target V_tot = c_C·vc + c_AB·vab, with vc and vab hidden (masked zero-check and lincheck outputs) | step 7, fe:561-571 | 2 hidden claims |
| L2 | ω_k = Σ_v δ_v Frob^-k(w_v) for the C and AB weights; ts_k = Σ_v β_v Frob^-k(s_v) on the statistics | `frob_sum` ×4, fe:566 | 4 × (128 orbits × 128 squarings + 128² products) |
| L3 | D_k = orbit(c)_k · ω_k · ts_k, for k < 128: the 128 K-linear hidden functionals D_k = ⟨κ_k, Z⟩ | fe:568 | 512 products |
| L4 | **Horner chain** h_k = q_{k+1} + D_k, q_k = h_k², with V_tot = q_1 + D_0 (N6) | fe:569-571 | 127 squarings |
| L5 | **W2 auxiliary cells** (rho_sq, s_sq, q_1..q_127), committed in W2 with 102 pads and the 34 fold-mask coins | fe:573-575, `QOpenProver::new` | 129 of K2 = 265 cells |
| L6 | Message z_sq = rho_sq + Σ μ^k h_k, with challenges μ and η′ (N7) | fe:577-583 | 1 cell (16 B) |
| L7 | Relations BL and BS (squaring check) batched into the hidden linear claim: σ2 on the aux cells = (η′, η′², η′²μ^{2k} + η′μ^{k−1}), and μ_hlc gets η′·z_sq + η′²·z_sq² | `coin_side`, fe:350-355 | 129 σ2 entries |
| L8 | **L0 kernel**: λ_k = χ_k·orbit(c)_k·ω_k (χ_0 = 1, χ_k = η′μ^k), giving the F2-linear map Λ(X) = Σ_k λ_k Frob^-k(X), handed to the opening as 128 images Λ(β_b) per claim (`LinkConst::images`) → `LinMap` byte tables → L0 Gram/statistics and folded kernel (`qopen_fold::stage0`) | fe:587-599 | 2 × 128² products; the L0 pass itself is not link work |
| L9 | Verifier: `lam_coefs` (2 × `frob_sum` + 2 orbits), `coin_side`; factored engine with 256 Frobenius-twisted tensor terms (PQ N8) | fe:437-447, 681 | about half of the L2 work |
| L10 | Soundness terms: N7 about 127/\|K\|, plus batching 2/\|K\|, inside the FRONT numerator (PQ §7) | ledger | ≈2^-120, not ledger-relevant |
| L11 | ZK: D_k and q_k are never revealed; z_sq is a translation of rho_sq (rho_sq is used nowhere else); W2 privacy comes from its 102 pads ≥ 102 queries | PQ N6/N7, SEC_AG_MASK | — |

## 3. A trace-based link: what disappears, and what replaces it

Whatever the paper's exact protocol, the following holds:
- The relation is fixed: bits are packed 128 per GF(2^128) cell, and the claim's weights are W(cell, v) =
  Σ_ι c_ι w^ι_v eq(x^ι, cell).
- Any reduction from bit-linear claims to the committed oracle must end in a K-linear claim ⟨Z, κ⟩ whose kernel
  κ(cell) = Σ_v δ_v·Φ(W(cell, v)) is an F2-linear image of the eq tensor. This is PACKING_STUDY's observation that ring
  switching and trace-dual linking are "two parametrizations of one reduction".
- For the trace route, Φ(y) = Σ_j γ_j Tr(β_j y) [ours], for example via the identity Tr(a·x) = Σ_v Tr(β_v a)·bit_v(x).

| # | Today | Trace-based replacement | Change |
|---|---|---|---|
| L2 | 4 `frob_sum`s (Frobenius twist of the weights and statistics) | Φ images by a public F2 Gram matrix Tr(β_jβ_b) and XORs of the γ_j [ours] | **removed**: 0.52 ms [M stand-in] → about 0.01 ms [E] |
| L3-L4 | D_k and the 127-square Horner chain | m = 128 trace claims, or one batched claim, with soundness 2^-m [P] | **chain removed**: 3 µs [M stand-in] |
| L5 | 129 aux cells in W2 | trace-zero masks for the revealed/hidden values [P, form unknown] — PACKING_STUDY O2's analogue needed 128 masks | W2 K2 265 → 136 + masks: u2 −2,064 B, W2 queries 102 → about 93 (−1.7 KB) [C/Mod], minus the masks' bytes (about +2 KB if 128 cells) |
| L6-L7 | z_sq, rho_sq, μ, η′; BL/BS in the HLC | no squaring check; the trace relation is linear [P] | 1 cell, 2 challenges and 129 σ2 entries removed; the new relation's σ entries are added |
| L8 | Λ images → LinMap → L0 statistics/fold | Φ images → **the same** LinMap → the same L0 statistics/fold | **unchanged** (same byte-table F2-linear kernel, same passes) |
| L9 | verifier `lam_coefs` + 256 twisted tensor terms | Φ is still F2-linear, so Φ(eq(x,·)) still expands into 128 Frobenius-twisted tensors per claim (Tr = Σ Frob^k) | verifier: `frob_sum` work removed (about 0.26 ms [E]); factored engine unchanged |
| L10 | N7 ≈ 2^-120 | 2^-m [P] | no ledger effect |
| L11 | hidden D_k/q_k; z_sq a translation | trace-zero masking over a hiding linear commitment [P] | **new ZK obligation**: the paper's construction would have to be re-proved for our *hidden* target (vc, vab are themselves hidden). Revealing masked trace values must not reveal V_tot. PACKING_STUDY §2 notes that masking by pad rows inside the packed witness is at best statistical. This cannot be checked without the full text. |

**Downstream claims:**
- The opening still receives 2 claims (C and AB), each with 128 images, plus the coin and aux σ vectors.
- AG, the zero-check, the lincheck, the z-folds and the lane-bank statistics are untouched. vc and vab arrive exactly as
  today (SEC_C_EMBED.md §3 binding chain: only N6/N7 would be replaced).
- The L0 carried rows (257 coins) are unchanged, because rho_sq lives in W2.
- The W2 domain is fixed at 2,048 points, so the W2 encode and commit cost (0.3 ms [M]) does not shrink.

**Geometry:** no constraint is relaxed. The packing width stays m = 128 (category (a)'s 4-bit limit was never ours). The
L0 shape, the W2 domain and the lane layout do not depend on the link.

## 4. Measured cost of the current link

`src/affine/link_micro.rs` reproduces the link's exact op counts and data dependencies: 4 `frob_sum`, 2 orbits, d_k, the
127-squaring chain, z_sq, λ coefficients and 2 × `images`. It runs on a stand-in GF(2^128) (PCLMULQDQ, unreduced
accumulation, one reduction). It was built with `rustc -O -C target-cpu=native` inside container `bench` on the benchmark
host, under `~/bench-run`, pinned to one core, 3 runs × (10 warm-up + 50 timed iterations). Output is in
`src/affine/link_micro_output.txt` [M, stand-in arithmetic, not flock's field code].

| Part | Median, single thread |
|---|---|
| 4 × frob_sum + 2 orbits | 0.521-0.524 ms |
| d_k + 127-squaring chain + z_sq | 0.0031 ms |
| λ_C / λ_AB | 0.0019 ms |
| 2 × images | 0.040 ms |
| **Total link op mix** | **0.571-0.575 ms** |

Calibration: an unreduced multiply-accumulate costs 1.22-1.25 ns (throughput); a dependent squaring costs 4.65-4.74 ns
(latency). The orbits are serial squaring chains, so `frob_sum` is latency-bound.

Context [M, logs/final2]: the whole front-end tail is 2.8 ms (product gadget, the 9-round lincheck over 4·2^CB·128
values, lane-bank statistics, and link with claim data and images). W2 is 0.3-0.6 ms. The total is 160 ms. **So the link
is at most about 0.36% of the prover.** The opportunity is ≤ 0.57 ms prover and ≤ about 0.26 ms verifier, minus whatever
the replacement's masks cost.

## 5. Verdict and handoff

- **T8: closed.** The trace-based link removes the 127-square chain (3 µs), the 129 W2 aux cells (about −2 to −4 KB gross,
  about 0 to −2 KB net) and N7. It does not remove a substantial pass, a claim or a restrictive geometry. Its time
  opportunity is ≤ 0.57 ms [M stand-in]. It would also need a new ZK argument for a hidden target that the unread
  paper may not cover. No design is advanced.
- **Handoff to the coordinator (T9-style, implementation-only, byte-identical proofs).**
  - Today's serial `frob_sum` runs 128 independent 128-step squaring chains one after another (latency-bound,
    4.7 ns/step).
  - Interleaving 8-16 chains, or computing orbits by the linear-map/table method already used for `LinMap`, should bring
    the 0.52 ms down to about 0.1 ms on one thread [E]. Spreading the four calls over four threads would cut it further.
  - Expected saving: about 0.4-0.5 ms of prover time [E] and about 0.2 ms of verifier time [E].
  - Gate: a byte-identical `run.sh vector` proof, plus the front-end tail timer. The end-to-end effect is below the
    A/B/B/A noise floor, so judge it by the stage timer.
- **Open dependency:** the full text of ePrint 2026/2770 (Cloudflare-blocked). If it becomes available, recheck §3 rows
  L5/L11 (exact mask count and ZK argument) and whether its claims allow a *hidden* right-hand side. The removable-time
  bound in §4 does not change.
