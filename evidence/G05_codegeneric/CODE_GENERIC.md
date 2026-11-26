# Code-generic interface for the Bizook back end

Author: session `bizook-6b`, 2026-11-20, at the coordinator's request. Scope: this directory only. It
is input for the owners of `Bizook/Capstone/Interfaces.lean` (rev 2), the SPEC and G06; it edits
none of them.

Base documents: `evidence/G03/SPEC.md` sha256 `91d67dd1a5ffd212…` (v3.2.1) and
`Bizook/Capstone/Interfaces.lean` as integrated (rev 1).

Labels: **[EST]** kernel-checked and audited elsewhere, cited by name. **[SCRATCH]** kernel-checked
here, not a repository module. **[PAPER]** written argument. Nothing here is **[COMP]**.

## 0. Summary

The construction's security arguments use three properties of each level's code and nothing else
about it. Stating the theorem against an abstract code record with those properties as hypotheses
makes SCOPE_UPDATE's deliverable 2 (parameterized by code) different from deliverable 3 (the
GF(2^128) Reed–Solomon corollary), which rev 1 of the interface does not.

- §1 is the interface: the record, the hypotheses, the admissibility conditions. **Read this first.**
- §2 is the generic error ledger and where each hypothesis is used.
- §3 classifies the SPEC's blocks as generic or instance-level.
- §4 lists what the Reed–Solomon instance must discharge.
- §5 lists what stays code-specific, and what this note does not establish.

## 1. Interface

A scratch Lean file with exactly these definitions is `lean/CodeRecord.lean`. It elaborates against
the repository's Mathlib with no errors or warnings (`lean/CodeRecord.out`) and contains data and
`Prop`-valued definitions only. **[SCRATCH]** applies to "the definitions type-check", not to any
property of them.

### 1.1 The per-level code record

`LevelCode F`, for a finite field `F`:

| field | type | meaning |
|---|---|---|
| `n` | `ℕ` | block length; rows are `Fin n` |
| `K` | `ℕ` | message dimension of one column, pads included |
| `enc` | `(Fin K → F) →ₗ[F] (Fin n → F)` | the encoder |
| `pad` | `Finset (Fin K)` | pad coordinates of one column; `κ := pad.card` |
| `rad` | `ℕ` | decoding radius, as a number of rows; `δ = rad / n` |
| `dist` | `ℕ` | a lower bound on the minimum distance |
| `caCount` | `ℕ` | bound on the number of bad line parameters (the ledger's `e_s`) |

Derived: generator row `gen x i := enc (Pi.single i 1) x`, so `enc c x = Σ_i c_i · gen x i`; the
`w`-column interleaved encoding `encI w`, row by row; `agree := n − rad − 1`.

Closeness is counted in rows, with one common set for all columns:

- `Close w c y`: the word `y` (with `w` columns) differs from `encI w c` on at most `rad` rows.
- `IsClose w y`: some `c` is close to `y`.
- `JointlyClose w a b`: codewords exist that agree with `a` and with `b` outside one common set of at
  most `rad` rows.

### 1.2 Hypotheses on a code (each a `Prop`; none is assumed)

| name | statement | used for |
|---|---|---|
| **INJ** | `enc` is injective | messages are determined by codewords; decoding is well defined |
| **U** | every nonzero codeword has at least `dist` nonzero positions, and `2·rad < dist` | uniqueness of the close codeword; the switch and terminal margins |
| **CA(w)** | for all `w`-column words `a, b`: if not `JointlyClose w a b`, then at most `caCount` values `θ ∈ F` make `a + θ·b` close | fold rounds (widths `m_s/2^j`); the blinder round (width 1) |
| **PAD** | for every set `X` of at most `κ` rows, the map from the pad values of one column to its contribution at the rows of `X` is surjective | privacy of the rows read from this code's oracle |

Remarks on the exact form.

- **U gives both margins.** Uniqueness needs `2·rad < dist`. The switch round needs: if `F` is within
  `rad` of `enc v` and `v' ≠ v`, then `enc v'` agrees with `F` on at most
  `(n − dist) + rad ≤ n − rad − 1 = agree` rows. That is the same inequality. A word that is not close
  to any codeword also agrees with every codeword on at most `agree` rows. So one number, `agree/n`,
  bounds the per-query pass probability in every case. **[PAPER]**
- **CA is correlated agreement, not mutual correlated agreement.** The arguments never use the
  "mutual" part (`evidence/G03_review_v2/REVIEW.md` §2).
- **CA at width 1 may suffice.** ArkLib proves `mcaError_interleaved_eq` for any module code and
  `mcaError_eq_epsCa_of_two_mul_lt_dist` below half the distance **[EST]**. Together they suggest
  CA(w) follows from CA(1) under U. I did not check that the composition matches the row-counted
  definitions above, so the interface keeps CA(w) as the hypothesis and treats the reduction to width
  1 as an instance-side lemma.
- **PAD is a perfect zero-knowledge encoding** in Zook's sense, with `t ≤ κ` queries and error 0.

### 1.3 Levels, placement and the aux code

`Level F`: fold bits `μ` (so `m := 2^μ` columns), queries `t`, and a `LevelCode`.

`Level.Adm`: `0 < n`, `1 ≤ t`, `t ≤ κ`. The first makes the query-position type `Fin n` nonempty.

`Level.CAAll`: CA at the widths `2^{μ−j}` for `j = 1..μ`, which are the widths of the line in fold
round `j`.

`Placement prevK L`: an injective map from the cells of the previous level's folded vector
(`Fin prevK`) into `Fin L.m × Fin L.code.K` that avoids the pad coordinates. This is the generic form
of "reshape": the next oracle's column `c` holds the placed cells, its fresh pads, and zeros
elsewhere, and the kernel is transported along the same map and is zero off its image. For level 0
the same record places the `N1 = q + 3ℓ + 1` message cells of `W1`.

The aux word `W2` and the blinders use plain `LevelCode`s at width 1: `C_2` with
`K = κ_2 + 4 + 2·Σ_s μ_s`, and the last level's code for `G_a`.

### 1.4 What changes in `Interfaces.lean`

| rev 1 | rev 2 (proposed) |
|---|---|
| `LevelShape` with `d`, `n := 2^d`, `body`, `carried`, `κ`, `rad` | generic shape: `μ, t, n, K, κ, rad` per level; `body`/`carried`/`d` move to the Reed–Solomon instance |
| `CodeAdm e d K rad := 1 ≤ d ∧ d+1 ≤ e ∧ 0 < rad ∧ 2·rad + K ≤ 2^d` | generic: `0 < n`, `0 < rad`; the distance condition becomes hypothesis U on the code |
| `QueryTuple t d := Fin t → Fin (2^d)` | `Fin t → Fin n` |
| `FieldShape` with `e`, `β`, `BetaIndependent` in `Params` | field data stays for `CharP F 2`; `β` and O1 move to the instance |
| `StepAdm` (exact body reshape, carried sizes) | generic: existence of a `Placement`; capacity `prevK ≤ m·(K − κ)` |
| cells per string `n·m` | unchanged, with generic `n` |
| `TerminalAcct`, schedule, round kinds, mask offsets | unchanged |

The round schedule, the mask-cell offsets in `W2`, the challenge types other than query tuples, and
`roundsOf_eq` do not mention the code and need no change.

## 2. Generic error ledger [PAPER]

With `e_s := C_s.caCount`, `A_s := C_s.agree`, and index 2 for the aux code:

| round | error | hypotheses used |
|---|---|---|
| `τ`; `ε`; each `α_j`; `λ`; `η` | `ℓ/|F|`; `1/|F|`; `3/|F|`; `2/|F|`; `2/|F|` | INJ and U for `C_0`, `C_2` (the decodings `D1`, `D2`) |
| fold `(s, j)` | `(e_s + 2)/|F|` | U and CA(`m_s/2^j`) for `C_s`; U for `C_2` |
| switch `s < S−1` | `(A_s/n_s)^{t_s} + 1/|F|` | U for `C_s` and `C_{s+1}`; `Placement` into `C_{s+1}` |
| blinders, `γ` | `(e_{S−1} + e_2 + 1)/|F|` | U and CA(1) for `C_{S−1}` and `C_2` |
| terminal | `max((A_{S−1}/n_{S−1})^{t_{S−1}}, (A_2/n_2)^{t_2})` | U for `C_{S−1}` and `C_2` |

The per-prefix case splits of `SOUNDNESS_SMALLMASK.md` (a maximum in place of the sums in the fold
and `γ` rows) carry over verbatim with `e_s` in place of `n_s`.

Privacy: perfect, under PAD with `|set Q_s| ≤ κ_s` for every level and `|set S2| ≤ κ_2`. The
triangular argument of `evidence/G03_smallmask/DESIGN.md` §3 uses PAD and linearity of `enc` only.

Completeness uses linearity of `enc` and the placement only.

Extractor: `E := (message cells of W1) ∘ dec_0`, where `dec_0` is the mathematical unique decoder
given by INJ and U. It may be noncomputable in the generic theorem.

## 3. SPEC blocks: generic or instance-level

| SPEC v3.2.1 block | status under this interface |
|---|---|
| §2.3 layout of rows, residual ⇔ `Sat` | generic (no code) |
| §3 basis, affine domains, encoder | **instance** |
| §3.3 LAY-DP (body, carried region, aligned high pads) | **instance**; its generic shadow is `Placement` |
| PAD(s) | generic hypothesis; its proof is instance-level |
| §4 front-end algebra, front mask, gadget | generic (no code) |
| SM1–SM3, INV (Z-σ2, LAST-1) | generic. PAD-K becomes "U holds for the padded `K`", which is U |
| §5 schedule, coins, challenge domains | generic, with `Fin n_s` positions |
| §6 prover, §7 verifier | generic, written with `enc_s` and `gen_s` |
| §8.1 extractor | generic as `dec_0`; the explicit decoder algorithm is **instance** |
| FOLD, SWITCH, GAMMA, TERM | generic, with `e_s` and `A_s` |
| PRIV, L-TRI order | generic |
| §12.2 counts (oracle cells, reads, rounds, coins) | generic formulas in `n_s, K_s, κ_s, m_s, t_s` |
| §12.3–12.4 work, factored kernel, FC-7 | **instance** |
| §13 profiles, the `N ≤ 2^24` range | **instance** |

## 4. Obligations of the Reed–Solomon instance

For each level's novel-basis Reed–Solomon code on an affine domain:

| obligation | source |
|---|---|
| INJ | local encoder lemmas (`FFT.message_polynomial_injective`), [EST] per the SPEC's table |
| U with `dist = n − K + 1` and `2·rad ≤ n − K` | Reed–Solomon minimum distance; `InterleavedDistance.novelBasis_unique_decoding` [EST] for the unique-decoding consequence |
| CA(w) with `caCount = n` | ArkLib `rs_mcaError_le_of_le_relUDR` and `mcaError_interleaved_eq` [EST], plus the four bridges of `G03_proximity` (task C01/C03): probability type, closeness versus ArkLib's distance, interleaving versus row-major storage, encoder image versus `ReedSolomon.code` |
| PAD for the aligned high pad block | `highPadHom`-type lemma; needs the affine offset and O1 (review finding: the offset is load-bearing here) |
| `Placement` | the LAY-DP layout |
| explicit decoder agrees with `dec` | C07/B01 |

A general linear code can instantiate the same record with CA from z-lean's
`MCA_unique_decoding_bound` at the smaller radius `3·rad < dist` (width 1; widths above 1 need the
interleaving step), at the cost of more queries.

## 5. What stays code-specific, and limits of this note

**Code-specific by nature.**

- Verifier work that is independent of circuit size (FC-7): it relies on the tensor structure of the
  novel basis. The generic theorem can state query and communication counts but not that bound. Zook
  has the analogous requirement and calls it code-switching friendliness.
- Extraction and simulation running times, which depend on the decoder and the encoder.
- The numeric value of `e_s`, the admissible range of `N`, and every profile.

**Differences from Zook's generality that this interface does not close.**

- Base alphabet `F` with row-wise interleaving only; Zook allows `F`-additive codes over `F^ι`.
- Zero-knowledge encodings are perfect only; Zook allows a statistical error `ζ`.
- Unique decoding only.
- The field must have characteristic two for the masks; the codes themselves could be over any field.

**Not established here.**

- No security statement is proved or re-proved; §2 restates existing paper arguments with the
  hypotheses named. Nobody has yet re-read the whole SPEC against the abstract record.
- The reduction of CA(w) to CA(1) is not checked against these definitions.
- The scratch file checks that the definitions elaborate. It proves nothing about them, and it has
  not been tested by instantiating it with the novel-basis code.
- I did not check that `Interfaces.lean`'s consumers (F07, G04's `NamedExtractor.lean`) survive the
  proposed rev 2.
