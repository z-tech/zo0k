# Bizook formalization evidence — 2026-11-19

`build.log` records a successful default `lake build` (3,227 build jobs).
The model aggregator is now imported by `Bizook.lean`, so these proofs are
checked by the ordinary repository build rather than an optional local command.

`AxiomAudit.lean` audits 20 principal theorems. `axioms.log` reports only the
standard `propext`, `Classical.choice`, and `Quot.sound` dependencies. The new
proof sources contain no `sorry`, `admit`, `native_decide` or custom axioms.
`sources.sha256` records the relevant Lean sources, pinned package configuration,
and the Rust backend files inspected for mathematical correspondence.

```sh
lake build
lake env lean evidence/bizook-formal-2026-11-19/AxiomAudit.lean
shasum -a 256 -c evidence/bizook-formal-2026-11-19/sources.sha256
```

New proof families include novel-basis degree bounds, additive-FFT correctness
with zero padding, coefficient injectivity, interleaved minimum distance and
unique decoding without a column factor, prefix evaluation rank, actual
high-pad factorization/nonvanishing, joint distribution privacy, repeated-query
source independence, recursive/two-stage sumcheck completeness, and conditional
fresh-challenge probability bounds.

The commitment counting obstruction is also proved: the perfect-binding
`CodeCommit` interface cannot be instantiated by 256-bit roots for three or
more GF128 message cells. This is not a claim against computational hash
collision resistance. It identifies the abstraction boundary that the
cryptographic compiler must use.

The record does **not** certify the complete named IOP, a full simulator or
extractor, the concrete GF128 normalizers, deployed Merkle/Fiat–Shamir security,
or Rust machine-code refinement. Exact hypotheses and remaining construction
steps are in [the proof map](../../Bizook/Model/OBLIGATIONS.md).
