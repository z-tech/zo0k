# Native experimental hiding Ligerito opening

`hiding.rs` builds on this checkout's actual `commit::commit`, additive NTT,
Merkle implementation, `recursive_prover_with_basis` and matching native verifier.
It has no Bizook dependency and imports no Bizook source. It is a new research
construction, not an established complete ZK Flock theorem.

## Layout

There are 64 native interleaved lanes: adjacent lanes 2j and 2j+1 contain a
payload polynomial W_j and an independent full random polynomial R_j. The
lowest lane-index bit is folded first by Flock's LSB sumcheck. Every W_j starts
with 512 independent random coefficients in the native novel polynomial basis.
Packed input field cells occupy subsequent coefficients, distributed over the
32 payload lanes; unfilled high coefficients are zero. Each input cell may
already pack 128 bits. This layer does not expand those bits.

The coefficient capacity per lane is the next power of two above
`512 + ceil(payload_len/32)`. The current minimum is 1024 coefficients per lane,
so small inputs pay a substantial fixed overhead: 65,536 committed field cells.
The initial code rate is the native Secure profile's rate, not an independently
tuned parameter. All recursion and query counts are derived by
`LigeritoSecurityConfig::derive_profile(..., Secure)` and validated by it.
The implementation rejects any configuration with more than 510 initial queries
or any out-of-domain samples. It uses native BLAKE3 Merkle and FS primitives.

## Why low-degree pads hide arbitrary sampled rows

The native normalized novel-basis polynomials b_i have degree i and nonzero
leading coefficient. Therefore b_0,...,b_(P-1) span all polynomials of degree<P.
Evaluation at any t<=P distinct points has rank t (ordinary polynomial
interpolation), including the unshifted domain's point zero. Hence fresh
coefficients on this prefix make each set of t queried W_j evaluations uniform
independent of the payload. This specifically avoids assuming that high-degree
padding hides the unshifted zero-domain point.

The two unused pad degrees beyond the maximum query count also leave fresh
entropy at any additional distinct point. Duplicate queries consume no extra
rank. A test constructs the evaluation matrix from the actual native transform,
including point zero, and checks its rank. This test is a correspondence check;
the general statement follows from the degree/interpolation argument.

## Opening and binding the first message

For a public form a and target b=<a,W>, put zeros on all pad positions and
repeat each coefficient across its adjacent pair, making native basis (a,a).
The prover sends c=<a,R>. Run native Ligerito on witness (W,R), basis (a,a),
and target b+c. The first sumcheck polynomial is

    h(X) = (1-X)b + Xc.

The wrapper MUST check that its first native message has u_0=b and u_2=0.
Without this check, a dishonest prover could adjust c and prove only the sum of
the two claims. That check is enforced both during proving and verification.
All public form coefficients, payload length, root, target, context and c are
bound into a domain-separated Fiat–Shamir transcript before native opening.

After the first challenge g, the native witness is

    U = (1-g)W + gR.

For g!=0, and for any fixed W satisfying <a,W>=b, U is uniform subject only to
<a,U>=(1-g)b+gc. Thus the subsequent native sumchecks, recursive commitments,
openings and final revealed `yr` depend on a uniformly masked vector, not W.
The verifier still sees initial W_j and R_j evaluations; given U, those reveal
only the uniformly padded W_j rows, with R_j determined by
`R_j=(U_j+(1-g)W_j)/g`. The pad-rank argument handles those rows.

If g=0, the masking disappears. This construction therefore has an explicit
statistical privacy exception at most 1/|F|=2^-128 in the interactive uniform
challenge model. It does not claim perfect zero knowledge. No challenge is
silently resampled and no probability-zero assumption is made.

## Security boundary

The statements above establish conditional algebra and the ideal-commitment
view distribution. Transferring this to actual commitments requires an adaptive
Merkle/random-oracle simulator: it must issue the initial root before the form,
c and g are known and simulate queried authentication paths. The uniform-pad
entropy argument is necessary but is not itself that simulator. Fiat–Shamir,
grinding effects and composition with the masked Flock frontend require their
own analysis. The native Secure profile's parameter validation does not prove
those additional claims.

The API consumes the opaque committed state on opening (including a failed
attempt). It cannot be cloned. Every public commit reads a fresh OS seed and
expands it with a domain-separated SHA-256 counter stream. There is no public
deterministic-seed entry point. This does not promise memory erasure or
side-channel hardening; upstream scratch buffers can retain secret data.

This PCS only proves a linear form of packed field cells. It does not by itself
hide Flock zerocheck/lincheck/ring-switch messages, prove circuit constraints or
supply the frontend's hidden nonlinear terminal bridge.
