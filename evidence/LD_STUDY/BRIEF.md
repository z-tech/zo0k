# Brief: can Bizook support list decoding, and is it worth building?

Author: session `bizook-3b`, 2026-11-21, for the coordinator to dispatch. This is a parameter study
with two verdicts. It selects no protocol, changes no Lean target and no SPEC text, and writes
only under `evidence/LD_STUDY/`.

## 1. The question

The proved Bizook back end uses unique decoding. A larger decoding radius needs fewer queries per
level, but its proximity error is larger, it needs an out-of-domain step with a new soundness proof,
and it may need a larger challenge field.

**Two questions, answered separately.**

1. *Scientific value.* Can a list-decoding extension of Bizook be supported by proved bounds for the
   codes in question, and what additional proof would the full protocol need? A positive answer
   supports the claim "characteristic two does not force unique decoding", whether or not it is
   faster.
2. *Performance value.* Compared with a matched unique-decoding baseline for the same computation
   and security target, does it lower the prover's total cost or the proof size, break even, or
   trade one for the other?

A break-even on performance does not rule the extension out of the paper. The first question decides
that.

## 2. Verdicts (rules fixed in advance; amendment history at the end of this section)

Everything below uses only bounds backed by a named theorem with its hypotheses checked for our
codes (binary-field Reed–Solomon on affine domains, the stated rate, the stated interleaving), at
total round-by-round error at most `2^-100`. No conjectured bound. No bound valid only for prime or
smooth multiplicative domains unless its proof covers additive domains.

### 2.1 Scientific verdict

One of:

- **SUPPORTED**: at least one list-decoding configuration meets the error budget with proved bounds.
  List every argument the full protocol would still need (soundness with the out-of-domain step and
  its state function, the extractor, zero knowledge of the out-of-domain answers and of every mask in
  characteristic two, composition across levels), each marked as existing in Zook, adaptable, or
  open.
- **NOT SUPPORTED**: bounds were verified and none meets the budget in any configuration studied.
- **NOT ESTABLISHED**: no proved bound could be verified for our setting.

Proximity bounds alone do not prove the composed zero-knowledge protocol. Any unresolved composition
or masking argument stays visible in the verdict even when the parameter arithmetic passes.

### 2.2 Performance verdict

Compare each list-decoding configuration with its **matched** baseline (§3): same computation, same
field layout, same security target, unique decoding. Evaluate at `N = 2^20`, and check that the
classification does not flip at `N = 2^16` or `N = 2^24`. Report exactly one of:

- **YES, worth prototyping under these assumptions**: estimated total prover cost at least 25% lower,
  with no increase in estimated proof size. This is the primary success criterion.
- **PROOF-SIZE WIN ONLY**: proof size at least 25% smaller, total prover cost not higher.
- **BREAK-EVEN**: neither quantity differs from the baseline by 25% and neither is worse by more
  than the stated sensitivity range (§4).
- **TRADE-OFF**: one quantity better and the other worse; give both numbers.
- **NO qualifying configuration among those studied.**

All of these are estimates. An estimated improvement is grounds to build a prototype; it is not a
measured speedup, and the result must say so.

Always report the best configuration for prover cost and the best for proof size, with both
quantities for each.

### 2.3 Amendment history

- *First version (2026-11-21, 22:30).* One verdict: YES if the proof is at least 25% smaller and the
  prover cost proxy at most 1.25 times the baseline's.
- *Amendment 1 (22:39), before any study file existed.* No regression on either quantity; a 25% gain
  on either one. Rate sweep added.
- *Amendment 2 (23:20).* Two verdicts; the primary performance criterion is a 25% lower total prover
  cost with no larger proof; matched baselines; per-oracle field tracking; whole-prover cost model;
  verdict wording. These follow the user's direction and an external critique they supplied.
  **Timing, for the record:** the study worker had already written inputs, scripts and a numeric
  output (`ld_study.out`, 23:17) when this amendment was made. The brief's author had not opened
  any of those files, and no `RESULT.md` or verdict existed. The worker should state in `RESULT.md`
  which numbers it had computed before receiving this amendment.

## 3. Configurations to evaluate

| id | configuration | statement proved |
|---|---|---|
| **U** | baseline: unique decoding over GF(2^128), SPEC v3.4 profiles | field-valued R1CS over GF(2^128) (the Lean capstone) |
| **L1** | list decoding at every level, everything in one larger field (try 2^160, 2^192) | field-valued R1CS over that field |
| **L2** | list decoding at every level; committed symbols in a base field (try 2^64, 2^32), challenges in an extension (2^128, 2^192) | R1CS over the **base** field; say what must then be re-derived (masks and pads over which field, the gadget, the hidden linear claim) |
| **L3** | hybrid: unique decoding at level 0, list decoding at the short later levels, over GF(2^128) | same as U |

For each list-decoding configuration, sweep the radius from just above the unique-decoding radius to
the limit of the bound used, and sweep the rate over 1/2, 1/4 and 1/8 at every level. Report the best
point for proof size and the best point for prover cost. In particular, find the highest rate at
which list decoding needs no more queries than the baseline does at its own rate.

**Matched baselines.** A list-decoding configuration is compared with a unique-decoding baseline
that has the same field layout and proves the same computation, not with **U** by default:

| id | matched baseline for | what it is |
|---|---|---|
| **U** | L1 where the field is GF(2^128)-compatible, and L3 | the proved baseline |
| **U1** | L1 over a larger field | unique decoding over that same larger field |
| **U2** | L2 | unique decoding with the same base field and the same extension for challenges, where such a protocol is supported; say so if it is not |

Without U2, a saving from smaller symbols would be credited to list decoding. If no matched baseline
exists for a configuration, report the comparison with **U** but label the saving as "field layout
and decoding regime together, not separated".

**Same computation.** When two configurations use different fields, fix one computation (state it)
and express it in each, counting any extra constraints or packing overhead that the change of field
causes. Note that GF(2^128) is not a subfield of GF(2^192): carrying arbitrary 128-bit field
arithmetic into a larger field by an embedding needs an extension whose degree over GF(2) is a
multiple of 128.

## 4. What to count

- **Error.** Per level: the proximity term from the cited theorem at the chosen radius; the list-size
  and out-of-domain terms from the cited analysis (state how many out-of-domain samples are assumed);
  the query term. Sum over all rounds, including the unchanged front-end terms.
- **Proof size (estimate, stated as such).** Queried symbols times symbol size, plus Merkle
  authentication paths at 32 bytes per node without cap optimisation, plus non-oracle messages. Give
  the IOP-level count (field elements read) next to it.
- **Field of every oracle at every level.** Derive it; do not assume it. A codeword committed over
  a base field does not stay there once it is folded with extension-field challenges, so later
  oracles, the terminal vector and the out-of-domain answers may all be over the extension. State,
  for each oracle and each opened value, which field its symbols lie in, before multiplying any query
  count by a symbol size.
- **Total prover cost (estimate).** Not encoding alone. Give a breakdown: witness and matrix-vector
  work, front-end sumcheck, encoding of every oracle, hashing for every commitment, mask and pad
  sampling, fold sumchecks, out-of-domain evaluations, and opening generation. State the unit costs
  assumed for each field's arithmetic and for hashing, and report the sensitivity of the verdict to
  those unit costs (at least: field multiplication cost ratio varied over a stated range). The
  sensitivity range is what "break-even" is measured against.
- **Zero-knowledge overhead.** Extra pads and masks the out-of-domain step needs (a private
  zero-evader or equivalent), as cells.

## 5. Sources to check, with what must be verified in each

- BCIKS20 (proximity gaps for Reed–Solomon codes): the Johnson-range correlated-agreement bound, its
  exact constants, and whether its proof covers arbitrary evaluation domains.
- ePrint 2025/2051 and 2025/2055 (cited in `Bizook/RESEARCH_SCAFFOLD.txt`): any sharper bound, with
  its domain and characteristic hypotheses.
- ECCC TR26-237 (counterexamples beyond the Johnson bound over binary fields): where the proven
  range ends for binary fields.
- The Proximity Prize binary track (`better.codes`): what is kernel-checked for a binary interleaved
  Reed–Solomon instance, as a sanity check on constants.
- Zook, Section 9 (out-of-domain samples, private zero-evaders): the error terms the step adds and
  whether any uses odd characteristic. `evidence/G02/PLAN.md` §2.2 says the zero-evader lemma has no
  characteristic hypothesis; confirm.
- ArkLib and z-lean at the pinned revisions: which of these bounds exist as kernel-checked theorems
  (`evidence/G03_proximity/PROXIMITY.md` §1.6 already lists the list-decoding routes it ruled out for
  the unique-decoding proof, with reasons).

A source that cannot be obtained is reported as not obtained. Nothing is quoted from memory.

## 6. A first rough estimate, to be checked and not relied on

The author computed the following with the BCIKS20 bound **as remembered**, namely
`ε = (m + 1/2)^7 / (3ρ^{3/2}) · n²/|F|` at gap `η = √ρ/(2m)`, `m = 3`. The formula has not been
checked against the paper.

| rate 1/8, code length | queries per level: list / unique | error over 2^128 | error over 2^192 |
|---|---|---|---|
| 2^11 | 80 / 123 | 2^-90 | 2^-154 |
| 2^15 | 80 / 123 | 2^-82 | 2^-146 |
| 2^19 | 80 / 123 | 2^-74 | 2^-138 |
| 2^23 | 80 / 123 | 2^-66 | 2^-130 |

If this is right, L1 over GF(2^128) and L3 fail the error budget under that bound, L1 over a 192-bit
field roughly breaks even on queried bytes (80 × 192 against 123 × 128), and L2 is the only
configuration with a clear upside (80 × 64 against 123 × 128). The study should confirm or refute
each of these.

## 7. Deliverables

1. `RESULT.md`: both verdicts of §2 in its first lines, worded exactly as §2 words them; the table of
   configurations with error, reads, estimated bytes and prover proxy at the three sizes; for each
   bound used, its exact statement, source and hypothesis check; what was not obtained.
2. For a SUPPORTED scientific verdict: the list of new mathematics the best configuration needs (soundness with an
   out-of-domain step and its state function, the extractor, zero knowledge of the out-of-domain
   answers in characteristic two), each marked as existing in Zook, adaptable, or open.
3. The script that produced the numbers, in exact rational arithmetic where the inputs allow.
4. An independent re-computation by a second worker before the verdict is reported.

## 8. Out of scope

Writing the list-decoding proof, changing the SPEC, any Lean work, any implementation, and any
conjectured parameter set.
