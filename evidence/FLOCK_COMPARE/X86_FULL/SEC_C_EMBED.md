# T5: the C prefix embedding `iota(c) = (c, 0)` in the AG round and its binding to the committed witness (2026-11-30, Round 5, Worker C)

Labels as in SEC_AG_MASK.md: **[P]** proved here; **[Pc]** proved here conditional on a named inherited lemma;
**[Inh]** inherited and unproved; **[C]** code (file:line); **[Cert]** AG certificate run (AG_VALIDATION.md §1:
SageMath 10.8, commit `84f045a0`, "PASS: equation-level certificate, 116-bit bound"); **[AG]** the AG paper
(ePrint 2026/2494, `agrepo/repo/F2_human_audit/paper.pdf`, dated 2026-10-15). No code was changed or run for this note.
Paths: `fe`, `zf`, `e2e`, `PQ` as in SEC_AG_MASK.md.

## 0. Result first

**Original zx6-comb circuit (identity C): result type "proved, conditional on the inherited front/back-end framework".
The soundness requirement remains UNRESOLVED**, because that framework (PQ N3-N9 and the Design-Q opening) is unproved.

Exact statements:
- **E3 (detection, against adversarial messages) [P].** Fix any binary witness bits and decoded mask coins `M'`.
  Assume the constraint residual has a nonzero prefix after the challenge `r`. Then for **every** message `S~` chosen
  after `r` (any function of the transcript), `Pr_P[ <S~ + M', psi_64..221(P)> = sum_x eq(x,r)(a'(x) b'(x) + c''(x)) ] <= 2248/n < 2^-116.87`,
  with `P` uniform on Y, `n = |Y| >= 2^128 - 2^92`.
- **E1 (pins) [P]** and **E1' (residual survives `r`) [P].** For an unsatisfying witness,
  `Pr_r[prefix = 0] <= 19/2^128`.
- **E4 (the C claim the verifier binds is the C claim the round reduced to) [P].** With the AG weights, the hidden value
  `vc` that the round needs is `V^C = sum_cell eq(x^C, cell) sum_v w^C_v bit_v(Z_cell)` for the SAME committed body
  cells `Z` from which `a = A z` and `b = B z` are defined, with `w^C_v = psi_{v&63}(P) eq(r_0, v>>6)`. The verifier
  derives exactly these weights (fe:432-436 with `lc = psi_0..63`).
- **Theorem E [Pc].** Under the inherited lemmas A1 (PQ N3-N7 RBR steps) and A2 (opening RBR soundness for the hidden
  linear claim), every false statement is rejected except with the front-end round errors `19/2^128` (round `r`) and
  `2248/n` (round `P`), plus the unchanged later front-end terms and the opening ledger.

The prover's statistics (`s_c`, `s_c128`, `stat_ok`) are **not** part of the binding. They are prover-only shortcuts
for the opening kernel. The verifier never receives them and recomputes `sigma1` from public data
(pk/qverify_factored.rs:335-352). A wrong statistic is a completeness bug, not a soundness hole.

Sections kept open: §6 for T3 (inferred C, `C_FUSION.md` not yet written) and §7 for T1 (carry-save, non-identity C,
virtual W, two witness points; `CARRY_SAVE.md` not yet written). The original-circuit result above does not cover them.

## 1. Setting (identity C, stacked instance)

Global index `G = (s, x)`: `s in [64]` = G bits 0..5 (skip), `x in {0,1}^26` = G bits 6..31 (Zook `r[0..26)`)
(AG_DESIGN §1.1). For each `x`: words `a(x), b(x), c(x) in F2^64`, with `a = A_T z`, `b = B_T z` and `c = z` bitwise.
These are bits of the decoded body cells `Z`. They are binary **by definition**, because the extracted witness is the
bit decomposition of decoded cells (PQ N1). The dummy quarter has `A = z = 0`. Relation:
`a(x)_s b(x)_s = c(x)_s` for all `(s, x)`.

Code objects [Cert; ag_code.rs]: `R = (I_64; R_0)` (222 x 64 over F2); base code `C(u)(P) = sum_s u_s phi_s(P)`; product
code `C*(w)(P) = sum_{i<222} w_i psi_i(P)` for `w in F^222` (F-linear in `w`); product `u x v := B(Ru, Rv) in F2^222`
for `u, v in F2^64`. `iota(c) := (c, 0^158)`. Zook pins (fe:618-623): `r_i = X^(2^i)/(1+X^(2^i))`, i = 0..6, on
G bits 6..12. `P_vec := sum_x eq(x, r)(a(x) x b(x) + iota(c(x))) in F^222`. `a'(x) := C(a(x))(P)`,
`b'(x) := C(b(x))(P)`, `c''(x) := C*(iota(c(x)))(P) = sum_{s<64} c(x)_s psi_s(P)`.

Facts from the certificate used [Cert]: (F1) product rule `C(u) o C(v) = C*(u x v)` for `u, v in F2^64`, as
codewords, i.e. at every point of Y ("block_convolution_symbolic_check: ok (all 222^2 coefficients)";
"symbolic_basis_product_checks: 4096"); (F2) product-systematic: the 64-prefix of `u x v` is `u o v`
("product_systematicity_and_binary_preservation: ok"); (F3) every nonzero `w in F^222` has at most 2248 zeros on Y, and
`n = |Y| >= 2^128 - 2^92` ("norm_bound: 2248", "point_count_lower_bound"; relative distance `>= 1 - 2248/n`). (F3) is
stated for coefficients in F: the norm argument extends constants from F2 to F ([AG] §3.3: "The same determinant
construction works after extending constants from F2 to F"). This is what the field-weighted message needs ([AG] §2.2
soundness uses `P~ != P` in `F^{k*}`).

## 2. Lemmas

**E1 (pins) [P].** `eq(r_0..r_6; j) = X^j / D7` for `j in [128]`, with `D7 = sum_{t<128} X^t != 0`. The 128 values are
F2-linearly independent.
*Proof.* In characteristic 2, `1 + r_i = 1/(1 + X^(2^i))`; `1 + X^(2^i) != 0` because `x^(2^i) = 1` would force `x = 1`
(Frobenius is injective). So `eq(r; j) = prod_i (j_i ? X^(2^i) : 1)/(1+X^(2^i)) = X^j / prod_{i<7}(1 + X^(2^i))`, and
`prod_{i<7}(1+X^(2^i)) = sum_{t<128} X^t` in `F2[X]`. In GF(2^128) (polynomial basis, modulus of degree 128) this is
the element with all 128 bits set, which is nonzero. `X^0..X^127` is the polynomial basis, and multiplication by `D7^-1`
is an F2-linear bijection. ∎ (Numerical confirmation: AG_VALIDATION row A0.)

**E1' (a nonzero residual survives `r`) [P].** If some `(s, x)` has `h(s,x) := (a o b + c)(x)_s = 1`, then
`Pr_{r_rand}[prefix(P_vec) = 0] <= 19/|F|`.
*Proof.* Write `x = (j, y)` with `j` the 7 pinned bits and `y in {0,1}^19`. Then
`prefix_s(P_vec) = sum_y eq(r_rand, y) G_s(y)` with `G_s(y) = D7^-1 sum_j h(s, (j,y)) X^j`. By E1, `G_s(y) != 0` for the
`y` of the bad entry, so `prefix_s` is a nonzero multilinear polynomial in the 19 uniform coordinates `r_rand`
(the multilinear extension of a nonzero function). Schwartz-Zippel with total degree <= 19 bounds its zero
probability. ∎ (The FS rule draws `r_rand` as one `sample_f128_vec(19)`, fe:634ff.)

**E2 (reduced-claim identity) [P, from F1].** For all binary `a(x), b(x), c(x)` and every `P in Y`:
`sum_x eq(x, r) [a'(x) b'(x) + c''(x)] = C*(P_vec)(P)`.
*Proof.* By F1, `a'(x) b'(x) = C*(a(x) x b(x))(P)`; by definition, `c''(x) = C*(iota(c(x)))(P)`. Evaluation
`w -> C*(w)(P)` is F-linear, so summing with the weights `eq(x, r) in F` gives `C*(P_vec)(P)`. ∎

**E3 (detection against adversarial messages) [P, from E2, F3].** Let `M' in F^158` be any decoded coin vector, fixed
before `r`. Let `S~` be any message that depends on `r` and on everything before it. Suppose `prefix(P_vec) != 0`.
Then `Pr_P[<S~ + M', psi_suf(P)> = sum_x eq(x,r)(a'b' + c'')] <= 2248/n`.
*Proof.* By E2 the event is `C*(w)(P) = 0` with `w := P_vec + (0, S~ + M')` (characteristic 2). Since
`prefix(w) = prefix(P_vec) != 0`, `w != 0` **whatever `S~` and `M'` are**: the adversary controls only the suffix,
and `iota` puts `c` into the prefix. `w` is fixed before `P` is drawn. `P` is uniform on Y (E5), and F3 bounds the
probability by `2248/n`. ∎
*What the proof uses about `iota`.* Two properties: (i) `iota` is F2-linear with prefix(`iota(c)`) = `c`, so
`prefix(P_vec)` is exactly the constraint residual `sum eq (a o b + c)`; (ii) the C contribution is evaluated through
the same code `C*` at the same `P`, so E2 is an identity. Any embedding with both properties works. C2's `R c` has
prefix `c` because `R = (I; R_0)`, and it is evaluated by `phi = R^T psi`, so the argument goes through for C2 as well.
What would fail is an embedding whose prefix is not `c` (the residual is then not what is tested), or a C value that is
not evaluated through `C*` at `P`. The verifier fixes the prefix to 0 (it is never sent), so no message can cancel
the residual.

**E4 (the C claim and its weights) [P].** For any body cells `Z` (bit `v` of the cell at index `(cell bits, block,
quarter)`, with `v & 63 = s` and `v >> 6 = x_0`):
`vc := sum_x eq(x, r) c''(x) = sum_cell eq(x^C, cell) sum_{v<128} w^C_v bit_v(Z_cell) = V^C`,
with `x^C = r[1..26)` and `w^C_v = psi_{v&63}(P) eq(r_0, v>>6)`.
*Proof.* `eq(x, r) = eq(r_0, x_0) eq(r[1..26), x_{1..25})`; substitute `c(x)_s = bit_{64 x_0 + s}(Z_cell(x))`
(identity C) and reorder the sums. ∎
Code [C]: `bit_weights_c` (fe:432-436) with `ev.lc = psi[..64]` (`ag_r1_challenge`, fe:625-630); `x_c = r[vh..]`, vh = 1
(fe:524 prover, fe:676 verifier); the verifier's link coefficients `lam_C = lam_coefs(lc, c_C, w_c, mu, eta')`, `c_C = lambda^2 P_rho`
(fe:680-682); `link_spec_from_front` puts `(x_c, lam_c)` into the level-0 kernel (pk/qverify_factored.rs:345-347).
Note that `w^C` uses `psi_0..63`, **not** `phi`. `phi_s = psi_s + sum_t R_0[t][s] psi_{64+t}`, so using `phi` for C would
be wrong; AG_DESIGN §3 Step 5 lists that tamper. The A/B side uses `phi`: `eqq` (fe:359-371) with `ev.la = phi`, and
`canonical_dummy_coefficient` (fe:379-399) with `phi`. By E2's definition of `a'`, that is correct.

**E5 (sampler) [P].** If the challenger outputs are uniform 128-bit strings, `sample_point` returns a uniform point of Y,
or panics after 4096 attempts. A verifier panic is a rejection (`verify_caught`, e2e:652; the plain `verify` path
would abort the process, which is also not an acceptance); the probability is `(31/32)^4096 = 2^-187.6`
(completeness only).
*Proof.* In one attempt (ag_code.rs:168-202), a point `Q = (x, y, z1, z2, z3) in Y` is output iff the draw `x` equals
`Q.x` (probability `1/|F|`), `sel.lo & 3` equals the index of `Q.y` among the at most four sorted roots
(probability 1/4), and the three bits `(sel.lo >> 2+i) & 1` select `Q.z_i` among `{z0, z0 + 1}` (probability 1/8; the
map from bits to roots is a bijection). So every point of Y has the same probability `1/(32|F|)` per attempt, and
conditioned on success the output is uniform on Y. Attempts use fresh challenger outputs. ∎ (The attempt-success
probability `n/(32|F|)` is about 1/32.)

## 3. Binding chain: why the hidden `vc` is the committed witness's C value

Inherited framework (PQ §5; all unproved for the packed design and labelled [Inh]):
- **A1 (front-end RBR steps)**: PQ N3 (masked cubic rounds with a hidden constant `H` that is "a function of D1 and earlier
  challenges"), N4 (product gadget), N5 (masked lincheck with pin), N6 (trace-dual link: exact algebra for arbitrary bit
  weights), N7 (batched squaring check).
- **A2 (opening)**: SPEC §8 RBR soundness of the opening, adapted to Design Q (PQ N8-N11). If the decoded `O_0`, `W2`
  violate `<msg1, sigma1> + <msg2, sigma2> = mu_hlc`, the opening accepts only with the opening ledger probability.
  Here `D1` = unique decoding of `O_0` (body cells `Z'`, coins `M'`, `rho1', rho2', pi'`), and `D2` = decoding of `W2`.

**Theorem E [Pc: A1, A2, Cert].** Suppose the decoded body bits `Z'` do not satisfy the relation. Define the hidden
constant from decoded data, `H' := V^C(Z', r, P) + <M', psi_suf(P)>` (E4). Then the statement "`run` after the AG
round equals `sum_x eq(x,r) a'(x) b'(x) + H'`" is false, except with probability `19/2^128 + 2248/n` over `(r, P)`
(E1', E3). From that point, A1's chain applies verbatim: (*) is false after the 26 masked rounds with the A1 round
errors, then R1, R2, BL, BS, and finally the HLC over `(D1, D2)` is false, and A2 rejects. The weights entering A1 are
the AG ones: `eqq` with `phi` (the A/B claims `a = a'(rho)`, `b = b'(rho)`), `w^C` with `psi` (E4), and coin
coefficients `lambda^2 P_rho psi_{64+t}(P)` for `M'` (fe:327). A1 uses no property of these weights. PQ N6 states that
the link "accepts any bit weights `w_v`"; N3 treats `H` generically; N5's `comb` is linear in `eqq`.
*Proof.* E1' and E3 give the AG round. The rest is the substitution of weights into A1 and A2, both of which are
statements over decoded values with arbitrary public weights. ∎

**"Same witness" in this theorem.** `V^C` (E4), the lincheck's `zv` (block fold of the same `Z'`), and the link's
`D_k` (K-linear in the same body cells) all read the one decoded oracle `O_0`. No separate C oracle or C statistic is
trusted. The verifier's only C-specific inputs are `x^C = r[1..26)` and `w^C` (public) [C: fe:676-682, pk/qverify_factored.rs:345].

**Round ledger (front end, AG profile; numerators over 2^128).** `r_rand`: 19. `P`: `2248 * 2^128/n` < 2248.0001;
the model uses 4096 (ag_ledger.py, proposed_hash_budget.py: `247 + 2^12 + 19`). The other PQ §7 terms are unchanged
(`rho_j` 3 each, 4 on the 16 block rounds; `lambda` 2; `alpha`, `beta` 1 each; `rL_j` 2 each; `eta` 1; `mu` 127;
`eta'` 2). Small bookkeeping note: PQ §7's 392 minus 19 minus the RS skip's 127 is 246; ag_ledger.py subtracts 145 and
keeps 247 (1/2^128 conservative).

## 4. Adversarial-message checklist (what the prover controls and why E3 still applies)

| prover choice | fixed when | effect in E3 |
|---|---|---|
| body cells `Z'` (so `a, b, c`) | `O_0` root, before `r` | determines `P_vec`; residual prefix nonzero w.p. >= 1 - 19/2^128 (E1') |
| mask coins `M'` (carried rows) | `O_0` root, before `r` | enters only the suffix of `w` |
| message `S~` (158 cells) | after `r`, before `P` | enters only the suffix of `w` |
| non-binary "bits" | impossible: bits are coordinates of decoded F-cells (PQ N1) | F1 needs binary `u, v` |
| dummy quarter contents | defined `A = z = 0` by the statement (canonical dummy, e2e:425-440) | contributes 0 to `P_vec` |
| sampler manipulation | `P` = deterministic function of the transcript after `S~` | uniform per transcript prefix (E5); under FS, one error term per distinct prefix queried (T6 H4) |
| wrong pins | pins are constants in the verifier (fe:618) and bound by `profile_digest` (e2e:110-118) | not a choice |

## 5. Code cross-check of every consumer of the round-one challenge [C]

`R1Ev` (fe:138) carries `la = phi`, `lc = psi_0..63`, `wmsg = wmask = psi_64..221` (fe:625-630). Consumers:
`run = <skip, wmsg>` (fe:641); `eqq` (`la`); `canonical_dummy_coefficient` (`la`); `bit_weights_c` (`lc`); `coin_side`
(`wmask`, fe:326-327); the prover's fold table (`ZOOK_FOLD_WEIGHTS = la`, zf:28), the rounds-2+ kernels (weight-agnostic,
AG_DESIGN §1.4); `vc` (zf:20-24, prover only); `Pub.z = pt.x` is unused by `coin_side`. All agree with E2-E4.
`verify_front_with_dummy` rejects a skip message of the wrong length (fe:636). There is no other check in round one, so
the verifier accepts any `S~`, as E3 assumes.

## 6. Open section for T3 (C-statistics deferral / inferred C): **unresolved, waiting for `C_FUSION.md`**

What any T3 variant must preserve for Theorem E to transfer (contract for the reviewer):
1. The **verifier is unchanged**: it still derives `w^C` from `psi_0..63(P)` and `x^C = r[1..26)`, and keeps the term
   `c_C V^C` in the link batch on the committed body cells. Inferring `vc` from an AB moment is allowed **only as a
   prover-side computation**. For a satisfying witness, `V^C = sum eq (a o b)`-type moments agree because
   `a o b = c`. For a false witness the inferred value is just one more prover choice, and E3/Theorem E already allow
   any prover value. If T3 instead removed `V^C` from the verifier's HLC ("C is implied by AB"), soundness breaks: the
   prefix residual would no longer be tied to `Z'`'s C bits. That would be a counterexample, and must be rejected.
2. Fiat-Shamir order unchanged (`vc` is not absorbed; it may be computed later than today, at any time before `cc` is
   needed for round two, zf:26).
3. Fixed-input byte identity of proofs is a required test, not an argument.
Status: no T3 artifact existed at writing time; nothing about T3 is claimed here.

## 7. Open section for T1 (carry-save, non-identity C, virtual W, two witness points): **unresolved, waiting for `CARRY_SAVE.md`**

What must be re-derived (and why the identity-C proof does not transfer):
1. **Binary inputs to F1.** The AG product rule needs binary `u, v` per row. If a merged row uses virtual
   `W = (x+m)(y+m)+m`, its A/B words must be bits of committed cells (or of committed linear combinations over F2).
   Otherwise `a(x)` is not in `F2^64` and E2 fails.
2. **C non-identity.** With `c = C z` (C an F2-linear map other than the identity), E4 becomes
   `vc = sum_x eq(x,r) sum_s (C z)(x)_s psi_s(P)`. That is a C-transpose image of the committed cells, not a point
   evaluation, so the link chain needs a third claim (or `alpha A + B + gamma C` in the lincheck). E1'-E3 still hold for
   any binary `c`, provided `iota` puts `C z` into the prefix.
3. **Virtual W.** If `W` is not committed, `c = W + m` is quadratic in committed bits. Then the C claim is itself a
   product claim, and needs the second sumcheck (at a non-pinned point) bound to the SAME `O_0`. Two witness evaluation
   points require two link claims, or a batched one. Each new hidden constant must be "fixed before its round's
   challenge", as A1 requires.
4. **Pins.** If the skip block layout changes, E1 must be re-checked for the new pinned bits.
Status: no T1 artifact existed at writing time. The original-circuit and changed-circuit results must stay separate.

## 8. Not covered

A1 and A2 themselves (the packed IOP soundness); the opening ledger; the 119-bit geometric AG bound (not certified, not
used); a proof-assistant check of the certificate; Fiat-Shamir/Merkle compilation (T6).

## 9. Review requested

1. Check E1-E5 line by line. In particular, that F3 (zeros of a nonzero `w in F^222`) is what the certificate's
   `norm_bound: 2248` certifies for **F-coefficient** combinations, not only F2 ones. Cross-check with [AG] §3.3 and
   the certificate's `certify.py`.
2. Check that F1 is certified as a **function identity** (hence at every P in Y). In particular, that the
   `psi = E_i/eta` evaluators compiled into `ag_code_consts.rs` are the certified ones (hash match, AG_VALIDATION §1).
3. Try to break E3. Look for a prover strategy where the residual's prefix is nonzero but `w = 0`: for example, can a
   malicious prover influence the prefix through `M'` or `S~`? (Claim: no; `prefix(w) = prefix(P_vec)`.)
4. Re-derive E4's index map against fe:432-436 and the cell layout (`x^C` coordinate order: lane 5, `c_hi` 2,
   block 16, sub-instance 2; pk/qopen_front_adapter.rs:9-17).
5. Theorem E's use of A1: confirm that PQ N3-N7 really treat the hidden constant and the weights generically. In
   particular, the claim that N5's pin argument (`4/|K|` on block rounds) is unaffected by `phi` replacing `L^S(z)`.
6. Confirm that the statistics are prover-only (no verifier path reads `s_c`, `s_ab`, `img_*`).
7. §6/§7 contracts: once `C_FUSION.md` and `CARRY_SAVE.md` exist, check them against these lists.
