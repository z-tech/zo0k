# F07 audit: genericity of integrated foundational results

Date 2026-11-19. Module `Bizook/Capstone/Work/F07.lean`, namespace `Bizook.Capstone.F07`
(sha256 ad5115dd737bc1ee9f307087aa4309606a5da8878923ea848fa7503bd8873967).

## How this was checked

The binders of every declaration in F02, F03 and F05 were read from source. For I00, I01,
M00 and M06, a grep for `Field128 | GaloisField | CharP | Fintype.card F | [Field | [CommRing | IsDomain`
was followed by reading each match. A lift is only marked "consumable" if a Lean term is
checked against it: `evidence/F07/FrozenCheck.lean` closes the generic statement, and also
closes the concrete GF128 statement with the generic theorem. The
`capstone_*_eq_generic : @capstone_x = @generic_x Field128 _ := rfl` theorems elaborate only
because the two propositions are definitionally equal.

The target interface is `Generic.Candidate F cs := ProofTargets.Model F (Fin p → F) (Fin q → F) cs.Sat`
with `[Field F] [CharP F 2]`. `Model` stores its own `Fintype`/`Nonempty` coin instances, so the
Candidate needs no `Fintype F`. A protocol whose challenges are drawn from F does need `[Fintype F]`;
that hypothesis belongs to G05.

Legend for the "GenericTargets consumes directly" column:
* **yes**: the theorem's hypotheses are implied by `[Field F] [CharP F 2]` and it is stated at
  (or is definitionally) `Generic.ConstraintSystem F p q` or `cs.Sat`.
* **yes (coin-level)**: field-independent. It applies to whatever coin types the Candidate's
  `Model` fields carry.

## Table

| Result (task) | Generic status | Needed hypotheses | GenericTargets consumes directly? | Lift required / delivered |
|---|---|---|---|---|
| `Field128`, `field128_card`, `field128_fintype_card`, `field128_finrank` (F00, Field.lean) | concrete by nature | none (GF(2^128)) | n/a (concrete corollary layer) | Generic counterpart: `charTwo_card_eq_two_pow` (∃ n>0, card F = 2^n, from `[Fintype F] [CharP F 2]`). `field128_charP`, `field128_two_lt_card` DELIVERED. The generic `card = 2^finrank (ZMod 2) F` is NOT delivered (needs a chosen `Algebra (ZMod 2) F`; see F07b) |
| `Targets.ConstraintSystem/Candidate/*For` (F01) | concrete | `Field128` | yes, definitionally | DELIVERED `constraintSystem_eq_generic`, `candidate_eq_generic`, six `*For_eq_generic` (all `rfl`) |
| `GenericTargets` (F06) | generic | `[Field F] [CharP F 2]` | it is the interface | none |
| F02 `z_castAdd`, `z_natAdd`, statement/witness maps, `statementEquiv`, `toArkMatrices`, `toArkMatrices_mulVec(')` | generic | any `R`; `[CommSemiring R]` for mulVec | yes | none |
| F02 `relation_iff_sat`, `toArk_relation_iff`, `relation_of_sat`, `sat_of_relation` | generic | `[Field F]` | yes (`cs : Generic.ConstraintSystem F p q` is the same type) | none; restated at generic type as `generic_relation_iff/_sat_of_relation/_relation_of_sat` |
| F02 padded: `padStatement` … `padStatement_injective`, `padded_relation_iff/_of_sat`, `padded_sat_of_relation` | generic | `[Field F]`; size bounds `hm hx hw` explicit | yes | `generic_padded_relation_iff` |
| F02 `capstone_relation_iff`, `capstone_sat_of_relation`, `capstone_relation_of_sat`, `capstone_padded_relation_iff` | **GF128-only wrappers** (accidental restriction; proofs already generic) | `Field128` | no | DELIVERED generic versions plus `capstone_*_eq_generic` (rfl) |
| F03 residuals `sqResidual`, `arkResidual`, `relation_iff_arkResidual_eq_zero`, `embed_arkResidual`, `embed_mulVec_congr` | generic | `[CommRing]`; `sat_iff_sqResidual_eq_zero` uses `[Field]` | yes | none |
| F03 square padding (`rowIndex` … `sat_iff_padResidual_eq_zero`) | generic | `[Field F]` + `hm hx hw` | yes | none |
| F03 `pow2*` layout, `pow2_relation_iff`, `pow2_relation_of_sat` | generic | `[Field F]`; no size hypotheses (`pow2_hm/hx/hw` discharge them) | yes | `generic_pow2_relation_iff`, `generic_pow2_language_iff` (new language form) |
| F03 hypercube/MLE (`cubeIndex*`, `mulVec_cubeIndex`, `cubeResidual*`, `residualMLE*`, `sat_iff_cubeResidual`, `sat_iff_residualMLE_eq_zero`) | generic | `[Field F]` (`mulVec_cubeIndex`: semiring) | yes | `generic_sat_iff_cubeResidual`, `generic_sat_iff_residualMLE_eq_zero` |
| F03 constants (`withOne`, `AffineR1CS`, `sat_withOne_iff`, `sat_of_pinned_iff`, `pin_required`, `affine_pow2_relation_iff`) | generic | `[One F]` / `[CommSemiring F]` / `[Field F]` (`pin_required` needs only `0 ≠ 1`) | yes | `generic_sat_withOne_iff`; NEW `affineModelOfCandidate` + `capstone_affineModelOfCandidate` |
| F03 `capstone_pow2_relation_iff`, `capstone_sat_iff_cubeResidual`, `capstone_sat_iff_residualMLE_eq_zero`, `capstone_sat_withOne_iff` | **GF128-only wrappers** (accidental; proofs generic) | `Field128` | no | DELIVERED generic versions plus `capstone_*_eq_generic` (rfl) |
| F05 `exSys`, `exSys_sat_iff`, `bit_iff`, `exSys_sat_withOne_iff`, `bit_coordinate_boolean`, `nonbit_in_bit_slot_rejected`, `free_coordinate_arbitrary`, `public_binding`, `unpinned_loses_binding`, `exSys_affine_sat_iff` | generic | `[Field F]` | yes | none (`target_sat_iff` is shown equal to `exSys_sat_withOne_iff` at Field128) |
| F05 `exists_non_bit` | generic, explicit size hypothesis | `[Fintype F]`, `2 < card F` | yes, with the extra hypothesis | DELIVERED exact iff `exists_non_bit_iff_two_lt_card`. In characteristic two: `charTwo_exists_non_bit_iff` (↔ card = 2^n, n > 1). Necessity: `zmod_two_no_non_bit` |
| F05 `field128_exists_non_bit`, `target_accepts_nonboolean_witness`, `ark_relation_accepts_nonboolean_witness`, `pow2_relation_accepts_nonboolean_witness` | **GF128-only**. The restriction is partly accidental (Field128) and partly a GENUINE size condition: false over GF(2) | needs `2 < card F`, i.e. F ≠ GF(2) | no | DELIVERED `generic_*_accepts_nonboolean_witness (hcard)`, `accepts_nonboolean_witness_iff` (any field, exact), counterexample `zmod_two_rejects_nonboolean`, `*_eq_generic` (rfl) |
| F05 `target_public_binding`, `ark_public_binding`, `target_unpinned_accepts_wrong` | **GF128-only wrappers** (accidental) | none beyond `[Field F]` | no | DELIVERED `generic_target_public_binding`, `generic_ark_public_binding`, `generic_target_unpinned_accepts_wrong`, `*_eq_generic` (rfl) |
| I00 contract `prob`/`condProb` lemmas, `seedProb` bridges, VCVio bridges | generic (coin types) | `[Fintype Ω]`; `[Nonempty Ω]` where stated; no field | yes (coin-level) | none |
| I01 `FiberConditioning` core, `condProb_*` adapters, `rbr_round_*`, `knowledgeSound_of_fiber` | generic | coin `Fintype`; polynomial lemmas `[CommRing F] [IsDomain F]` or `[Field F] [Fintype F]` | yes (coin-level). The `d/|F|`, `d/(|F|-1)` forms need `[Fintype F]` from G05 | none. Note: over GF(2), `d/(|F|-1) = d` is vacuous for d ≥ 1. This is an admissibility issue (G05/G03), not a lift |
| M00 generic `seedProb_*` mask laws and contract `prob_*` | generic | `[Fintype]`, `[AddGroup]` / `→+` where stated | yes (coin-level). Additive masks in char 2 are XOR; no characteristic hypothesis is used | none |
| M06 sequential simulation (generic and contract layers) | generic | `Fintype`/`DecidableEq` observation types; `Nonempty` simulator coins | yes (coin-level) | none |
| `ProofTargets.Model` relation change (no prior result) | missing adapter | — | — | DELIVERED `pullbackIOP`, `pullbackState`, `complete_/knowledgeSound_/zeroKnowledge_/queryComplexity_pullback`, `pullbackModel` with all five predicates plus `Capstone`, Candidate adapters `candidateOfPow2/Padded/Square` with `*For_candidateOf*`, and the GF128 corollary `capstone_capstoneFor_candidateOfPow2` (+ `_eq_generic`) |

## Summary

* The **accidental** GF128 restrictions are exactly the 16 `capstone_*`/`target_*`/`ark_*`/`pow2_*`
  wrappers in F02, F03 and F05. All of their proofs were already generic. Each now has a
  generic statement and a kernel-checked `rfl` showing the GF128 theorem is that generic theorem
  at `Field128`.
* There is one **genuine** restriction: non-Boolean witness existence needs `2 < |F|`. In
  characteristic two this is equivalent to `|F| = 2^n` with `n > 1`, and it fails over GF(2)
  (proved).
* The probability layers (I00, I01, M00, M06) contain no field restriction. The Candidate
  consumes them at its coin types.
* The square-vs-rectangular indexing assumptions are unchanged. Padded results take explicit
  `hm hx hw`, and the `pow2` results discharge them. Statements with nonzero padded public
  entries are still not covered (inherited F02/F03 scope; the adapters use
  verifier-computed `padStatement`/`pow2Statement`).

## Registered lifts not done here (proposed task IDs)

* **F07a (coordinator)**: decide the permanent home of the generic IOP transport
  (`pullbackIOP` … `capstone_pullbackModel`). It is field-independent contract theory, so
  `Review/ProofTargets` (coordinator-only) or a shared interface module are candidates.
  Until then, consumers import `Bizook.Capstone.Work.F07`.
* **F07b**: generic `Fintype.card F = 2 ^ Module.finrank (ZMod 2) F` under `[CharP F 2]`. This
  needs a canonical `Algebra (ZMod 2) F` (Mathlib `ZMod.algebra` is a def). It is only needed
  if G05 parameterizes by extension degree instead of `Fintype.card F`.
* **F08 (only if G05 chooses rectangular inputs)**: re-encode an arbitrary rectangular
  ArkLib R1CS instance (with nonzero padded public entries) into the square target. This is the
  inherited F02/F03 non-goal.
* **G05 requirement (not a lift)**: the named model must carry `[Fintype F] [DecidableEq F]`
  and the field-size admissibility (at least `2 < Fintype.card F` wherever non-Boolean or
  nonzero-challenge arguments are used, plus the degree/error bounds from G03/E00). It must also
  pick its coin `Fintype` instances compatibly (`Fintype` is a subsingleton, so `card` agrees).
