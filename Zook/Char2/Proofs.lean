import Zook.Char2.Proofs.Relation
import Zook.Char2.Proofs.Sumcheck
import Zook.Char2.Proofs.Joint
import Zook.Char2.Proofs.Components
import Zook.Char2.Proofs.Mask
import Zook.Char2.Proofs.Mask2
import Zook.Char2.Proofs.Packing
import Zook.Char2.Proofs.Packing2
import Zook.Char2.Proofs.Joint2

/-! Completed Zook.Char2 proof modules. See TASKS.txt for target names, dependencies
and the named-model capstone. All results are kernel-checked and depend only on
the standard `propext`/`Classical.choice`/`Quot.sound` axioms (no `sorry`,
custom axiom, or `native_decide`).

Proved here (all 41 component/algebra targets):
  Relation   B01-B03  (bits_boolean, boolean_iff_bits, affine_eval_sum)
  Sumcheck   S01-S06  (interpolation_endpoints … satisfied_round_sum)
  Joint      J01-J05  (aggregate/evaluation complete, two_response_extract,
                       padding_bijective, padding_surjective)
  Components P01-P05, Q01-Q05, A01-A03 (product / square / batch algebra)
  Mask       M01-M06  (compressed_round, terminal_suffix, recover/observe
                       inverses, observation/translated bijective)
  Packing    K01-K08  (trace_add, coordinate_roundtrip, trace_boolean,
                       ring_identity, horner_expansion/constraints,
                       masked_correction, coordinate_complete)

The five harder targets are in `Mask2` (M02 suffix-product induction),
`Packing2` (K04 Frobenius ring identity, K08 finite-cardinality surjectivity)
and `Joint2` (J04/J05 Vandermonde invertibility).

Out of scope here: the six contract templates completenessFor … capstoneFor
require constructing the named `Zook.Char2.model` production protocol (TASKS.txt
tasks 11-16), which does not yet exist; they cannot be discharged legitimately
without that construction. -/
