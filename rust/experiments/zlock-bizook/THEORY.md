# Zlock: algebra behind the experimental construction

This file specifies the algebra used by the Rust prototype. The masking and
linking identities below have elementary proofs. They are **not a proof of
security of the complete Rust implementation**. In particular, the prototype
uses Bizook's experimental hiding opening backend, whose knowledge soundness,
joint transcript simulation and Fiat–Shamir compilation remain unproved. A
complete ZK Flock construction is not obtained merely by hiding its PCS.

## Statement and order

Work over a finite field K of characteristic two, with size q. The committed
circuit vector w contains **only private input wires and AND gate outputs**,
in circuit order. Other circuit wires are virtual coordinates reconstructed
by the deterministic affine map Expand described below. The public circuit
determines affine maps A, B, C from this compact w to N constraint values,
where N = 2^m. Validity means A(w)[j] B(w)[j] + C(w)[j] = 0 at every Boolean
index j. Pad with identically zero constraints as needed; the implementation
chooses N at least two. Interpret the tables by their multilinear extensions,
using a consistent index order.

Rows contain only input Booleanity, AND constraints, and public outputs.
An AND row uses (A, B, C) = (left, right, output) in expanded coordinates.
A public wire row uses (wire + value, 1, 0). Boolean inputs use
(wire, wire, wire), enforcing wire * (wire + 1) = 0. XOR and NOT equations
are enforced by Expand itself and do not need additional rows.

The prover first commits to

    W = (w, a_0, b_0, c_0, ..., a_{m-1}, b_{m-1}, c_{m-1}, delta),

where the 3m coefficients and delta are independent uniform elements of K.
All of W is hidden. After this commitment is fixed, obtain a fresh random
point tau in K^m. Define

    E_tau(X) = product_i ((1+tau_i)(1+X_i) + tau_i X_i),
    F(X)     = E_tau(X) (A(w)(X) B(w)(X) + C(w)(X)).

F has individual degree at most three. The following construction masks
sumcheck for F without exposing the evaluations A(w)(r), B(w)(r), C(w)(r).
These evaluations must not be appended to the public transcript.

## Affine gate elimination and linear pullback

Define Expand(w) in topological gate order. Copy private input coordinates
from w. For an AND output, copy the next compact coordinate, without
performing multiplication. For XOR use the sum of the two earlier expanded
wires; for NOT use one plus its earlier expanded wire. Therefore Expand is
affine over K for **every** compact vector, including malicious non-Boolean
values. AND correctness is enforced by the remaining rows rather than by
this reconstruction map.

For an honestly evaluated Boolean circuit, selecting the input and AND
coordinates and applying Expand recovers the entire circuit witness. The
reduced rows are satisfied whenever its public outputs match.

Conversely, let any compact field vector satisfy every reduced row. Input
rows force each private input into {0,1}, since x(x+1)=0 has exactly these
roots in a field. Proceeding in gate order, XOR and NOT reconstruction
preserve Booleanity and their gate semantics. Each AND row forces the
committed output to equal the product of its already Boolean inputs, so it
also has the required Boolean value. Public output rows give the requested
outputs. Thus the reduced statement has exactly the intended Boolean
circuit witnesses, up to the deterministic reconstruction; no Booleanity
assumption about an adversarial compact vector is needed in advance.

The implementation leaves row indices in full-circuit coordinates, avoiding
explicit substitution of XOR/NOT expressions into every row. For any full
linear form f, a reverse circuit walk returns a compact form g and constant
k with

    <f, Expand(w)> = <g, w> + k    for every compact vector w.

To prove this identity, process gate outputs in reverse topological order.
For an XOR output with coefficient z, erase that output coefficient and add
z to each input coefficient. This substitutes z*(left+right). For a NOT
output, erase its coefficient, add z to the input, and add z to k. This
substitutes z*(1+input). Leave AND output coefficients unchanged because
they are independent compact coordinates. Each step preserves the evaluated
affine form. At termination only compact coordinates remain, which proves
the identity. Repeated XOR inputs receive z twice and cancel automatically.

Apply this pullback to the random combination of the A, B and C evaluation
forms. The link's public affine offset includes **both** original row
constants and the NOT constants accumulated by the walk. Because the walk
is linear in f, doing it once after batching is equivalent to pulling back
each evaluation separately. Its work is linear in the full circuit size;
the commitment and sumcheck tables instead scale with inputs, AND gates
and public outputs. Dense substituted matrices are not constructed.

## The zero-sum mask and its proof

For i = 0,...,m-1, let

    q_i(X) = a_i + b_i (X^2 + X) + c_i (X^3 + X),
    R(X)   = sum_i q_i(X_i) product_{j>i} X_j.

For every choice of its coefficients, R has individual degree at most three
and its sum over the Boolean cube is zero. Indeed q_i(0) = q_i(1) = a_i,
so summing the ith term over X_i gives zero. No honesty assumption about
these coefficients is needed for this identity.

Run ordinary degree-three sumcheck on F + R, with initial claimed sum zero.
Suppose the prefix challenges before round i are r_0,...,r_{i-1}. Set
carry_0 = 0 and

    carry_{i+1} = carry_i r_i + q_i(r_i).

The contribution of R to round i's univariate polynomial is exactly

    carry_i X + q_i(X).

To see this, terms with index greater than i vanish on summation over their
own Boolean coordinate. Terms with index less than i become their evaluated
prefix contribution times X, because the sum of each remaining coordinate
X_j over {0,1} is one. The ith term gives q_i(X).

The map (a,b,c) -> a + b(X^2+X) + c(X^3+X) is a bijection from K^3 onto
the space of cubics p for which p(0)+p(1)=0. Consequently the honest masked
round polynomial is uniform over the affine space of cubics h satisfying
h(0)+h(1)=the current claim, conditional on all previous messages and
challenges, in the ideal hiding model described below.

Equivalently, a simulator draws the constant, quadratic and cubic coefficients
independently uniformly, and sets the linear coefficient to

    current_claim + quadratic_coefficient + cubic_coefficient.

This remains valid for challenge values zero or one; the construction does
not divide by r_i or by r_i+1. Every round consumes three fresh mask
coefficients. After the last round, carry_m = R(r).

## Hidden terminal check and the shared-pad link

Let s be the final running sumcheck claim and e = E_tau(r). Form a fresh
terminal witness and commit to it:

    V = (v_A, v_B, v_C, v_R, v_P, delta),
    v_A = A(w)(r), v_B = B(w)(r), v_C = C(w)(r),
    v_R = R(r), v_P = v_A v_B.

The terminal commitment carries the product constraint v_A v_B = v_P.
Its delta is a copy of the same independently random pad in W. Nothing in
V is sent directly. Both commitment roots must be fixed before the linking
challenges below.

The four evaluations have known affine representations

    v_j = L_j(W) + k_j,    j in {A,B,C,R},

where L_j is linear, k_j is public, and k_R = 0. L_R's coefficients on
(a_i,b_i,c_i) are

    product_{t>i} r_t * (1, r_i^2+r_i, r_i^3+r_i).

Draw four independent uniform eta_j after both roots. The prover sends

    T = delta_W + sum_j eta_j L_j(W).

Derive an independent theta only after absorbing T. Open W once to the
linear claim above, and V once to

    delta_V + sum_j eta_j v_j + theta*(e*(v_P+v_C) + v_R)
       = T + sum_j eta_j k_j + theta*s.

Bind the entire circuit, public inputs/outputs, roots, sumcheck messages,
challenges and T into the transcript and into the context of these backend
openings. Each backend commitment is used only once.

### Link correctness and error

For honest values, the terminal identity e*(v_P+v_C)+v_R=s and the four
affine evaluation equalities imply both opening equations.

For adversarial values fixed by the two commitments, subtracting the opening
equations (addition in characteristic two) gives

    D + theta H = 0,
    D = delta_V + delta_W + sum_j eta_j (v_j + L_j(W) + k_j),
    H = e*(v_P+v_C) + v_R + s.

If any evaluation link is false, D vanishes with probability exactly 1/q
over eta; if only the pad link is false, it never vanishes. Conditional on
D and H being fixed before theta, if H is nonzero the combined equation
holds with probability 1/q. A conservative bound for accepting an incorrect
link or terminal equality is 2/q, in addition to backend opening errors.
This argument requires binding/extraction appropriate to adaptive commitments;
it is not a substitute for that property.

### Why the extra scalar T does not leak the evaluations

For the honest prover, delta is independent of w, all sumcheck masks, and
the sumcheck transcript. Since its coefficient in T is one, T is uniform
over K conditional on those values and eta. There is no exceptional zero
challenge case. Reusing delta in the second commitment lets the verifier
check the equality without learning the hidden terminal evaluations.

The shared pad is safe only with this single aggregate opening. Reusing W,
V, delta, or the sumcheck masks for another proof is outside this argument.

## Conditional completeness, soundness and privacy

Completeness follows from Boolean-cube validity of the circuit, zero total
sum of R, ordinary sumcheck identities, and the two correct linear openings
and terminal product constraint.

For soundness, assume the source commitment binds/extracts W before tau,
and the terminal commitment binds/extracts V before eta. If any circuit
constraint is false, its equality-weighted multilinear extension at tau is
nonzero except with probability at most m/q. The committed R cannot change
its Boolean-cube sum. Degree-three sumcheck then loses at most 3m/q.
Add at most 2/q for the hidden terminal link. Thus an elementary outer-layer
bound is (4m+2)/q **plus** all errors from the commitment/opening backend
and transcript compilation. This does not establish a claimed security-bit
target for the whole construction, and is not a full knowledge extractor.

For privacy, first consider an ideal commitment/opening interface whose
roots and proofs reveal only the explicitly opened linear targets, while
supporting the adaptive order above. The source opening form depends on the
masked sumcheck, and the terminal commitment depends on its challenges.
The simulator samples the uniform masked cubics round by round, followed
by uniform T. The terminal opening target is determined by T and public
values. Neither hidden terminal evaluations nor mask coefficients are
revealed. This gives a perfect honest-verifier simulation of the explicit
outer messages in that ideal model.

Transferring that argument to the concrete backend requires an adaptive
joint simulator: it must produce an initial root before the later query is
known, and simulate both commitment openings with their shared hidden pad
and transcript-dependent forms. Standalone hiding of individual field
elements, or a nonadaptive linear-opening ZK claim, is insufficient. The
Merkle/random-oracle simulation, Fiat–Shamir transform (including any quantum
model), malicious-verifier security and composition with ML-DSA are remaining
obligations. Bizook's current design document supplies a sketch rather than
these established theorems.

## Scope and efficiency

The mask needs 3m source coefficients, one shared pad, six hidden terminal
cells, and one terminal multiplication constraint. Its extra sumcheck work
is O(m). Affine elimination reduces the committed circuit cells to inputs
plus AND outputs, and the constraint count to those cells plus public output
checks. This adopts Flock's circuit-walking idea, with a new implementation
of the affine reduction above. The prototype also incurs a second backend
commitment and opening. It does not retain Flock's bit packing, ring
switching or univariate skips. Reusing Flock's field kernels and circuit
walking does not imply retaining Flock's end-to-end performance. Benchmark
the complete prover and verifier, at matched security assumptions, before
making that claim.
