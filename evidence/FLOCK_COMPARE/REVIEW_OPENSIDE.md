# REVIEW of OPENSIDE_DESIGN.md (independent, read-only)

Packed Bizook is UNPROVED. Labels: **[H]** hand-derived here; **[T]** checked in scratch (GF(2^8) analogue with the real bit structure, `/private/tmp/claude-502/-Users-zitek-Documents-GitHub-bizook/6cfec05f-ccfc-41f9-b7ca-bc6253fb8af3/scratchpad/review_openside.py`, `regen.py`); **[S]** read in source. Line refs are to OPENSIDE_DESIGN.md.

## Verdicts

| # | item | verdict |
|---|---|---|
| 1 | Lemma A, factored = dense (AB, link) | OK [T][H] |
| 1b | same for masked-C | **defect** (item 3) |
| 2 | masks/pads/aux/terminal enter as in the proved back end | OK in kind, but 5 unstated items (below) |
| 3 | masked-C, cell-81 boundary | **defect** (not a K-linear kernel) |
| 4 | 20 zero columns / row-major relabel | OK as relabeling; zero-column lemma unclear |
| 5 | linear-domain NTT vs affine coset | **defect, high** (exact leak, small probability) |
| 6 | C0 = 12 | OK [T]; but rate-2/3 t0 is wrong |
| 7 | cost table / C1-C3 | **defect** (C1 premise false for C; AB statistic is free) |
| 8 | proof size / 25-byte hash | sizes OK [T]; rate-2/3 off by 1 row; "2^-100 binding at 25 B" **unclear/overstated** |

## 1. Lemma A and L2 (L1/L2/L3 of section 3.1) -- OK
Tested in GF(2^8) with 8 blocks, 2x3 live cells (one absent column of 4), random F2-linear Lambda, random u_j, U_j:
- T1: dense `eq*U + Lambda(eq*u)` equals `eq*U + sum_b eps_b(eq) W[b][j]`, W[b][j]=Lambda(beta_b u_j): exact, all (blk,j).
- T2: `A[b][j]=sum_blk eps_b Z[blk][j]` equals the bit transpose of `S[j][v]=sum_blk eq z_v` bit by bit (L2 is the tensor identity E(x)Z = sum_b beta_b (x) A_b, trivial once stated; the "must be proved" at l.94 is overcautious, but one needs the same basis for eps_b and z_v).
- T3: `sum_blk Z*sigma1` per cell computed from (V, A, U, W) equals dense.
- T4: level-0 round-1 and round-2 messages (c0,c2) from statistics equal the dense stage, **including cross terms between columns of the same row-half that differ in already-bound bits** (the pairing is diagonal in the unbound bits only). Cross pairs never straddle h. So S4 must use per-(j1,j2)-pair weights, not only per-cell sums; the formula at l.69 hides this and should state it.
Soundness note [H]: all of S1-S7 only change how the honest dense messages are computed; any exact equality (T1-T4) leaves the transcript identical, so they cannot affect soundness or ZK. Risk lives only in protocol choices (items 3, 5, 7).
Gaps: `U^iota_j` (capital) is used at l.54, 69, 71 but never defined (only `u_j`, `V[j]`); define it (bridge weight, with gamma). The Lambda definition is "generic F2-linear" (l.147); the real one is `Lambda(E)=sum_b eq(r'',b) E_b` with a different `Lambda^iota` per claim: say so, because W then has 2 claims x 128 x 88 and `Lambdabar` tables (S6) must be per (iota,h).

## 2. Back-end invariants -- stated/unstated
OK: SM2 masks, hidden constant, sigma2 update (L5) are untouched; INV-1/2/3/6 unaffected by an exact-equality rewrite.
Unstated or violated:
- **INV-5/A-fold and SPEC Q4**: SPEC v3.4 fixes `mu_0 = 4` (16 columns) and level-0 rate ~1/4 (SPEC l.82-86). The design is mu_0 = 6, 44 live of 64 columns, rate 1/2, a generator-only profile (design l.108 admits it). Lean's ledger/margins are for the SPEC rows; this is a new profile needing its own G03-style check (the generator output passes only under its own settings).
- **INV-4**: carried-coin cells (C_0 = 12, 528 cells) make the kernel dense there; K_0 = 2^19+249+12 > 2^19 forces the level-0 transform to 2^20 domain with n_0/K_0 just under 2 -- fine, but the S7 and commit costs assume it; state it.
- **INV-3 order**: S5 needs all six theta before the stream; S4 must not consume W2-dependent mask values before W2 is sent. Order of S4/S5 against W2 not stated.
- **INV-7**: violated by the vendored NTT (item 5).
- Mask cells in `W2` and the link `nu` cells live in the carried region of W1: the design should state they sit in the dense carried area (they are in l.45) and that sigma1 on them is the explicit dense value.

## 3. Masked-C -- DEFECT
[T5] The mask `m(j,v)=[v<64]` on cell 81 is not K-linear: x -> low-half(x) violated K-linearity in 974/1000 random (c,z) trials. [H] It equals `sum_i c_i z^(2^i)` (Frobenius-twisted), whereas the back-end interface `<f1,sigma1>` takes a K-linear kernel on cell values. The ring-switch operand is `Lambda(E)` with E a **K scalar per cell**; a bit-dependent cell weight `E_{81,v}` breaks the tensor identity `s_hat = sum E (x) Z`. So the statements "rank-1 kernel with masked cell vector, bit-level weights in cell 81" (l.46, l.98) cannot be realized; the other 87 cells (whole-cell masks, 0/1 u_j) are fine.
The prover cannot exploit the zeroed rows: a=b=0 there (lincheck-bound) and c=0 is forced by a*b=c; the mask is public and computable in O(88) by the verifier. The problem is expressibility, not soundness.
Corrected statement / fixes (pick one, hand-derived, unmeasured):
 (a) keep **one 64-bit input row (row 163) as a tautology row** (kappa_A=1, B reads the slot, c=z): cell 81 becomes a full carry cell, mask boundary is a cell boundary (cells 82..87 whole), cost one zero-check row (+0.6%) and 64 nnz per block; the remaining 768 input bits fill 12 rows. 
 (b) 89 cells per block (+1.1% commitment), cell-aligned.
 (c) treat C as a third lincheck matrix (design option C2): the final opening is a plain point evaluation of z, no masked claim at all, which also removes `S^C` special-casing.
Recommend (c) or (a).

## 4. Zero columns / relabeling -- OK as relabeling, one lemma unclear
Row-major `msg1[(2blk+h)*44+c]` vs Lean `msg1[cB_0,..)`: a bijection of positions; fine if sigma1, extractor `wpart` (SPEC 7.3 l.660) and the carried/overflow rule share one map (SPEC l.821 demands this). Note body is row-major but carried is column-major (design l.45 count 44*12=528 >= 500 OK): freeze both in one map. Zero columns: folds `sum_c eqw_c(theta) Enc(col_c)` with col_c=0 are exact; privacy fine (nothing to hide). Soundness: Lean's zero-filled columns carry pads and enter the fold/agreement lemma; removing them needs the one-line "deterministic column" lemma at l.107 -- unproved, plausible. Not a defect.

## 5. Linear vs affine domain -- DEFECT, highest priority for privacy
[H] On a linear domain, `X_i(0)=prod W_j(0)=0` for i>0 (every W_j vanishes on span(beta_<j) which contains 0), so the codeword symbol at x=0 equals coefficient 0 of each column: **an exact witness cell, not masked by any pad** (pads sit at indices >= B_s). Query point 0 occurs with probability ~t/n per level (249/2^20, 125/2^18...; about 2^-11 to 2^-10 summed), each time leaking 44 cells (level 0) -- exact, so perfect HVZK (zeta=0) is false for this profile; PAD(s) requires `basis_eval_affine_ne_zero` (SPEC l.442). 
Fix cost [E]: (i) additive-FFT with a coset offset (twiddles change in the top layer; same butterfly count, so ~0 runtime; new code and tests; Binius-style coset NTT); or (ii) exclude x=0 from the domain/queries: n_s-1 points, puncturing lowers distance by 1 (A-radius `2*delta*n <= n-K` re-check, Lean `n` assumptions change); cheaper to code but needs re-proof. Recommend (i). The same problem applies to rate 2/3 three-coset domain: `affine_highPad_uniform` is stated for a single coset beta_d+span(beta_<d), not a union of three cosets of a 2^18 subspace with degree >2^19 polynomials; **a new PAD lemma is required** (unlisted in section 3.2).

## 6. C_0 = 12 and profile -- OK [T]
`regen.py` (generator `sm_profile_x` with C0 overridden): C0=1 -> K0=524,538; C0=12 -> K0=524,549; t = [249,125,126,125], lambda_q=103, reads 22,897 in both. Design's "at most 1 change in t0" is confirmed (no change). Caveat: the generator's N1 is the 2^25-cell full-width message, not 2^18*88+500 on 44 columns (rate/K/pad figures identical since B0=2^19 either way).

## 7. Cost table and capture -- DEFECT in C1
- S5 = 2.3e7 x 1.82 ns = 0.042 s and S6 lookups: arithmetic checks. Memory 370 MB is not binding.
- **AB statistic is free**: lincheck's z-fold by eq(x_outer) over blocks *is* S^AB (point fixed at lincheck start). OK.
- **C1 premise is false for Bizook's zero-check [S+H]**: Flock's capture is free because it samples `r` *before* round 1 (`zerocheck.rs` ~l.26-36 "Sample r"; `c_fold` "reads only the stripe, r and the C prelude") so the C evaluation point is pinned and known during round 1; the banks collapse with suffix[..6] challenges. In Bizook's masked zero-check `Q = eps*P_tau + M` (SPEC l.489, STUDY l.168) with claims L1-L3 at the sumcheck output point, the c point is the **round challenges** (the design says so at l.46: "zero-check challenge suffix r_rest"); it is unknown at round 1, and the progressive folding collapses the within-block index first, so S^C[j][v] (needs within-block retention x outer-point eq) is not a by-product. C1 therefore depends on the *pinned-challenge (DT24-style) lemma*, which STUDY l.168 lists as an open point [U]. Without it, C3 applies: 0.32 s, open side ~0.5 s, gain gone. C2 (item 3(c)) is the realistic path.
- l.12 "0.17 s provided..." should read "0.17 s only if C2 or pinned-r C1; otherwise ~0.49 s".
- S8 0.08 s is a copy of STEP1B counted rows scaled by a guess ("roughly halves"): [E], not [M].

## 8. Proof size and hash length
- Reproduced `openside_proofsize.out` (502,224 / 649,248 / 452,408 / 588,416 B).
- **Rate 2/3 t0**: delta=1/6 is inadmissible since K_0 > 2^19 = (2/3)n; fixed point with pads (kappa=t) gives **t0 = 393** [T] (design 392), ~+1.0 KB.
- 25-byte figures: (32-25)/(32-24) interpolation gives 458,635 / 596,020: arithmetic OK.
- **"200-bit collision resistance is the smallest compatible with 2^-100 binding" is not sound as stated.** Birthday bound q^2/2^(n+1): at n=200, q=2^64 gives 2^-73, q=2^80 gives 2^-41 [T]. It is a 100-bit *work* level (time/advantage), not a 2^-100 error at any query budget above 2^50. SPEC's ledger counts statistical terms (sum kappa <= 2^-100); the Merkle term needs an explicit adversary budget q: at q=2^64 one needs n >= 229 bits (29 bytes); 32 bytes gives 2^-129 at 2^64. Savings drop to ~(32-29)/8 x 49.8 KB = ~19 KB; rate 1/2 then ~483 KB, rate 2/3 ~626 KB (still over). State the adversary model in the ledger first.
- Salts: 8-byte salts (24+8, 16+8 rows) give a 2^64 dictionary test of leaf contents; SPEC l.1225 needs hiding at the 2^-100 level, so 8 B is unacceptable for ZK (design only rejects 16 B+8 B for collision reasons).

## Recommended order of corrections before coding
1. Decide the C claim: lincheck matrix C2 or tautology row (3a); remove "masked-C claim with bit-level weights".
2. Decide pinned-r (needs DT24-style lemma) vs C2 for S^C; restate cost (0.17 s only then).
3. Affine-domain NTT (coset twiddles) at every level; write the three-coset PAD lemma or drop rate 2/3.
4. State the new profile (mu_0=6, 44/64 live, rate 1/2) and run a G03-style ledger check; freeze one index map (body row-major, carried column-major) for sigma1/wpart.
5. Define U^iota, Lambda^iota, per-pair S4 formula; add cross-term test (T4 is the template).
6. Fix t0=393 (rate 2/3); restate hash-length claim with an explicit q; reject 8-byte salts.
