# Experimental independent Zlock protocol

This document specifies the algebra behind the new masked reductions in this
directory. It does **not** establish a production security claim, a complete
Fiat–Shamir proof, or an audit. Passing the component tests establishes arithmetic
and transcript agreement, not zero knowledge. The ordinary `prover` and
`verifier` entry points remain the original non-ZK Flock protocol unless a
separate composed Zlock entry point explicitly selects all the layers below.

The composed experimental API is `flock_prover::zk::{prove,verify}`. It accepts
row-major block R1CS with `C=I`, `k_skip=6`, `k_log>=7` and `13<=m<=27`.
It proves satisfiability of the supplied circuit; application public values
must be enforced by that circuit. The `context` argument binds a session and
does not itself constrain a witness to a supplied output. The API recomputes
the statement digest from the actual matrices, dimensions and padding rather
than trusting a mutable cached digest.

The starting implementation is the pinned Flock source at
`5382d65cbabe2e17df916593eeaebcea2df1f7b3`. The construction uses its packed
Boolean witness, univariate skip, packed zerocheck kernels, circuit-specific
lincheck folding, ring-switch algebra, encoder, Merkle tree and Ligerito opening.
It has no Bizook protocol dependency. The new code adds masking and consistency
relations; it does not insert field-valued masks into kernels that assume
Boolean inputs or zero padding.

## Statement and commitment order

Let `K = GF(2^128)` in Flock's existing polynomial basis, and let `W` be the
original witness packed into 128 Boolean bits per element of K. Addition below
is characteristic-two addition. A composed statement must bind the circuit,
dimensions, padding interpretation, constant-wire convention and every claimed
public input/output. Proving existence of an unspecified satisfying witness is
not equivalent to verifying a supplied hash, ML-DSA signature, or other public
claim.

Before any frontend challenge, commit a single-use secret payload containing:

* `W`, in the original packed representation;
* every zerocheck and lincheck mask coefficient;
* a cell `pi = r_a*r_b` for the zerocheck terminal pads;
* two independent 128-by-128 Boolean matrices representing the two ring-switch
  pads (one for the A/B-derived opening and one for C);
* the auxiliary cells needed by the product/squaring bridge.

The last two matrices occupy 32,768 K cells in the experimental bridge. Only
these **small pads** are expanded into Boolean cells; the original large witness
remains packed. Their bitness must be certified, not presumed from a type or
from an honest-prover check. All roots enter the outer transcript before their
corresponding challenges. Commitments and randomness are not reused across
proofs or across multiple independent openings.

## Masked zerocheck

Write `ell = 64`, `S = phi_8(0..ell)` and
`Lambda = phi_8(ell..2*ell)`. Let `D` be a random polynomial of degree below
`2*ell` that vanishes on S, represented by its ell values on Lambda. Let `E`
be an independent random polynomial of degree below ell, also represented on
Lambda. The two native first-round vectors become

```
AB_masked = AB + D|Lambda + E|Lambda
C_masked  = C  + E|Lambda.
```

Thus their difference has the same required zeros on S. After the verifier
samples `z`, the initial additive mask on the running AB claim is
`M_0 = D(z) + E(z)`. This preserves the native skip-C interpolation.

For each subsequent weighted quadratic round, let `t_i` be the existing
equality coordinate. Native consistency is
`T = (1+t_i)*G(0) + t_i*G(1)`. Use fresh committed cells `a_i,b_i` and

```
q_i(X) = a_i*(X+t_i) + b_i*X*(X+1).
(1+t_i)*q_i(0) + t_i*q_i(1) = 0.
```

Given current carry `M_i`, mask the two transmitted coefficients as
`G(1) + M_i + a_i*(1+t_i)` and `G(infinity) + b_i`. After challenge `rho_i`,
update

```
M_(i+1) = M_i + a_i*(rho_i+t_i) + b_i*rho_i*(rho_i+1).
```

Mask the terminal evaluations as `A' = A+r_a`, `B' = B+r_b` and
`C' = C+E(z)`. The deferred terminal check is

```
T_final + A'*B' = M_final + B'*r_a + A'*r_b + pi,
pi = r_a*r_b.
```

A and B are evaluated at the fresh sumcheck coordinates `(z,rho)`, whereas C
is evaluated at `(z,t)`, the original equality point. These are distinct
openings; reusing the A/B suffix for C breaks the link to native skip-C.

Except for the single certified product pi, this is a K-linear opening of the
committed mask cells. `zerocheck::zk_mask::DeferredClaim` exposes these linear
kernels; its `reduce` method deliberately does not accept the deferred check.
The challenger adapter masks observations **before** sampling challenges while
retaining the original optimized raw computation. Raw terminal evaluations are
prover-private and must not be serialized.

The inherited weighted reconstruction divides by `1+t_i`. New random outer
coordinates equal to one are publicly resampled, identically by both sides;
the fixed coordinates are checked. No silent `inv(0)` assumption is used.

## Masked lincheck

Let alpha be lincheck's fresh A/B batching challenge. The initial target mask is
`L_0 = alpha*r_a+r_b`. A constant-wire pin, when present, contributes the same
public beta on both sides and adds no mask.

For native unweighted quadratic sumcheck, transmit
`(q(1)+L_i+u_i, q(infinity)+v_i)` using two independent committed cells
`(u_i,v_i)`. Since `q(0) = target+q(1)`, its additive carry after challenge x is

```
L_(i+1) = x*L_i + u_i + v_i*x*(1+x).
```

Mask the final length-ell `z_partial` vector by an independent committed vector
P. The final native equality is replaced by

```
running_masked + <comb_partial,z_partial_masked>
    = L_final + <comb_partial,P>.
```

The new skip challenge is sampled after the masked vector. Its derived opening
value has pad `<lambda(new_skip),P>`. Both relationships are K-linear in the
already committed cells. Preserve native challenge order, top-bit binding,
constant-wire pinning, root-DAG folding and Fold8 capture where their shape
preconditions hold.

## Two links per masked ring-switch tensor

For either opening, let S be the native 128-element `s_hat_v` tensor and let U
be a uniformly random 128-element pad. Send `V = S+U`, and only then sample the
ring-switch challenge `r''`. Never pass raw S to a transcript-observing native
prover and later replace its serialized value.

Let h denote native claim weights, e the Boolean equality weights of `r''`,
and R the native `rs_eq_ind` weights over packed W. If the upstream masked
opening is `v' = v+d`, the two required relations are

```
<h,U> + d                   = v' + <h,V>
<R,W> + <e,transpose(U)>    = <e,transpose(V)>.
```

The second uses the native identity
`<R,W> = <e,transpose(S)>`. The first links the hidden tensor to the masked
frontend value. Omitting either permits an unrelated tensor or witness.
All four relations for the two openings must enter the final batch with
independent fresh weights sampled after the masked tensors have been fixed.

Tensor transpose is F2-linear, **not K-linear**. The implementation includes a
counterexample test. To express both sides in one K-linear commitment, write
the pad's Boolean cells as `u[r,j]`. With the fixed polynomial-basis elements
`gamma^j`, define

```
U[r]              = sum_j gamma^j * u[r,j]
transpose(U)[j]   = sum_r gamma^r * u[r,j].
```

Consequently the coefficient of cell `u[r,j]` in
`<h,U>+<e,transpose(U)>` is `h[r]*gamma^j+e[j]*gamma^r`.
This correspondence requires `u[r,j]^2 = u[r,j]` for every cell. It is not a
valid replacement if unrestricted field cells are treated as bits.

## Nonlinear relations and one linear opening

For each claimed product `a*b=c`, commit two additional cells `r,s`, honestly
chosen as uniform r and `s=r*b`, before fresh challenge t. Reveal
`z = r+t*a`, then certify the two linear equations

```
r+t*a = z
s+t*c+z*b = 0.
```

Subtracting them leaves `s+r*b+t*(c+a*b)=0`. If the product is false, this is
a nonzero affine polynomial in t. It can vanish for at most one challenge.
There is no need to assume a malicious prover honestly formed s: this is what
the challenge detects. For privacy z is uniform when r is independently
uniform; s itself is never disclosed.

For square relations `x_j^2=y_j`, commit uniform r and a cell s honestly equal
to `r^2`. Sample independent mu_j and t after commitment, reveal
`z = r+t*sum_j mu_j*x_j`, and certify

```
r+t*sum_j mu_j*x_j = z
s+t^2*sum_j mu_j^2*y_j = z^2.
```

This applies to bitness using `(x_j,y_j)=(u_j,u_j)`. If any square relation is
false, random mu prevents its error from being cancelled systematically.
The same exceptional challenge t=0 has probability `1/|K|`. Every final linear
equation, including all frontend links, is batched using fresh independent
weights **after** z responses are fixed. A single-use hiding linear opening
then certifies the batch. An implementation that checks the relation only in
the honest `commit` method has not proved it to the verifier.

## Hiding linear PCS and precise security boundary

`pcs::hiding` embeds packed payload cells in even lanes and an independent full
random bank in adjacent odd lanes. The public linear form is duplicated across
each pair and is zero on extra pad cells. The first native sumcheck message is
pinned to `u_0 = claimed_target` and `u_2 = 0`; this prevents an unconstrained
mask claim from absorbing a false target. After the first fold challenge x, the
folded witness is `(1+x)*payload+x*random_bank`. For nonzero x this is an
independent mask, subject only to the claimed public linear relation.

Initial sampled leaves still refer to the commitment before that fold. They
therefore require additional independent **low-degree** coefficient pads in
each payload lane. Low-degree placement matters on Flock's unshifted additive
domain, which includes zero. The exact encoder's evaluation matrix must have
full row rank on every set of distinct queried positions, including zero.
The configured pad count must cover all initial disclosures; repeating an
opening or adding OOD disclosures invalidates the one-use count. The current
implementation rejects OOD configurations. Native UDR/recursive-opening
soundness remains a separate inherited assumption.

A conditional algebraic statement is justified: **if** the packed linear PCS
is binding and simulates its single linear opening, **if** all roots, messages
and statement data obey the above order, and **if** every deferred relation is
verified, then stripping the bound masks reduces accepting transcripts to the
corresponding public-coin Flock relations, except with the native polynomial
identity error, random-batching error and the stated exceptional-challenge
probabilities. Conversely, with independent uniform masks the displayed
frontend messages have witness-independent conditional distributions; product
and square responses are one-time masked. This is an interactive, idealized
composition argument, not a proof for the deployed hash transcript.

The following obligations remain explicit:

* Prove joint simulation for the concrete Merkle commitments, adaptively chosen
  leaf positions, all recursive messages, and any disclosed final vectors.
  A hiding PCS name or per-message randomness test does not establish it.
* Establish Fiat–Shamir security for the **new masked transcript**. Its
  challenges differ from the original Flock transcript, so the original
  noninteractive proof is not a black-box security proof for this one.
* Account for the concrete entropy expansion: `pcs::hiding` expands a 32-byte
  OS seed with SHA-256. Independence of all field pads is the mathematical
  model; the implementation additionally relies on computational pseudorandomness.
* State a complete soundness budget for the actual native configuration,
  including grinding, queries, field-polynomial degrees and every new batch.
* Cover malformed-proof bounds, constant and public-wire enforcement, padded
  shapes, and specialized kernel preconditions. Validating one toy circuit
  does not establish all circuit adapters or an ML-DSA relation.

The additional 32,768 tensor cells, full mask bank, low-degree padding and
rounding can dominate small instances. The experimental hiding payload is
currently bounded to `2^22` field cells, including auxiliary cells. It is
therefore not an unrestricted replacement for leaderboard-scale configurations.
Efficiency must be measured end to end at matching statements, disclosure,
security settings and thread counts before comparing with Bizook. Reusing
optimized kernels alone does not imply the complete ZK protocol is faster.
The composed path reuses the native fused round-one C tensor capture and
lincheck's pre-sumcheck outer fold for the A/B tensor. Both raw statistics remain
prover-private, are masked before transmission, and eliminate the additional
ring-switch witness scans. Differential tests compare C's captured tensor with
the native full bit fold and check that capture leaves the masked proof and
transcript identical. The generic entry point uses the sparse circuit adapter;
root-DAG and direct Fold8 routes remain separate specialization work.
