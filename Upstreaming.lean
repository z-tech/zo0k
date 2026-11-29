import Upstreaming.SumcheckAgreement
import Upstreaming.Folding
import Upstreaming.UniformMask
import Upstreaming.SuffixMask
import Upstreaming.CodeSampling
import Upstreaming.Lift
import Upstreaming.NovelBasisDegree
import Upstreaming.NovelBasisFFT
import Upstreaming.InterleavedDistance
import Upstreaming.NovelBasisRank
import Upstreaming.NovelBasisPad

/-!
# Upstreaming — general results that do not belong to this project

Proved, protocol-independent, and meant to be contributed to ArkLib / VCVio / z-lean
rather than kept here. Nothing in this directory imports `Zook`.

(Named `Upstreaming` rather than `Upstream` to avoid a lean_lib name collision with
the `Upstream` library in the `sumcheck` (z-lean) dependency.)

| Module | Content | Destination |
|---|---|---|
| `Lift` | the IOP contract transfers along a statement encoding | ArkLib (oracle reductions) |
| `NovelBasis`, `NovelBasisDegree`, `NovelBasisFFT` | LCH14 degree, domain and forward-transform correctness, including zero padding | z-lean (moved) |
| `InterleavedDistance` | row minimum distance and unique decoding without a column-count loss | z-lean |
| `NovelBasisRank`, `NovelBasisPad` | prefix evaluation rank, actual aligned-pad factor and affine nonvanishing | z-lean |
| `SumcheckAgreement` | Mathlib round-function adapter to z-lean’s existing sumcheck agreement bound | z-lean sumcheck API |
| `Folding` | shared scalar/vector folds, challenge congruence, total readers | sumcheck / IOP implementations |
| `UniformMask` | uniform finite laws for additive, dependent and adaptive masks | IOP privacy proofs |
| `SuffixMask` | characteristic-two sumcheck mask identities and cube reindexing | sumcheck algebra |
| `CodeSampling` | pad surjectivity with repeated query positions | linear codes / low-degree testing |
-/
