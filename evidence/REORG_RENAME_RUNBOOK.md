# Repo reorg + bizook→zook rename — executable runbook

**Decision (user, 2026-11-26):** this is a **formalization of Zook (characteristic-2 instantiation)**, not a
new construction. "Bizook" was a name coined under the wrong premise that char-2 made it new; the Nov-16 Zook
supports char 2, so the name retires. **Zook becomes the canonical namespace; the certified Bizook proofs
become its main proof development.** Non-negotiable: the certified capstone must survive the move
(rebuild + re-run `#print axioms` after, statements unchanged).

**Ownership:** the Lean namespace rename, module merge, lakefile, and rebuild are the **coordinator's** (the
Lean swarm owns `Bizook/`, `Zook/`, `lakefile.toml`, `tasks.json`). This runbook is the handoff; executing it
needs the user's go-ahead **typed in the coordinator session**. Framing in `evidence/` and `paper/` is updated
separately (my scope). z-lean stays protocol-neutral (no zook/bizook names) regardless.

**Sequence: reviewability pass FIRST (§1–2), then the mechanical rename (§3).** Reorganizing before the
documentation tells one true story just moves the confusion around.

---

## 1. Fix the documentation contradiction (URGENT — do before anything structural)

The repo currently **denies its own headline result.** Both are dated 2026-11-19 and predate the capstone:

- `STATUS.txt:30-31` — "The named full IOP/capstone still requires its explicit Query program, state
  function, extractor and simulator." **FALSE now.**
- `README.md:10` — "Neither complete protocol has an IOP/Fulfils proof yet." **FALSE now.**

The truth (verified live 2026-11-26, this session): `Bizook/Capstone/Work/H04All.lean:85`
`corollary_profileAll` — premise-free, `Field128` (GF(2^128)), char 2, k=16..24, proves the contract
capstone + knowledge soundness with the **named extractor `E_B` and native state function** + **HVZK error 0
with the named simulator `bizookSim`**. `#print axioms` = `[propext, Classical.choice, Quot.sound]` only; 0
real sorries. So the "still requires … extractor and simulator" line is exactly what is now DONE.

Correct both files to state the proved claim. Keep the prior text as a dated historical block, don't delete.

## 2. One authoritative entry point + reproducibility

**Root README, rewritten around the claim** (not around folders). It should expose, in this order — the same
order a human reviewer checks:

| Reviewer question | What the README points at |
|---|---|
| Is this the statement we intended? | the relation, security defs, quantifiers, error bounds (`Review/IOPContract.lean`, `…/Capstone/Targets.lean`) |
| Is this actually our protocol? | the **named** model/prover/verifier/simulator (`P05.bizookModel128`, `bizookProver`, `bizookVerifier`, `bizookSim`) |
| Are the assumptions acceptable? | the **full theorem type** of `corollary_profileAll`, instantiated params, remaining hypotheses (there are none beyond k-range) |
| Does Lean prove it? | the exact decl + reproduce command + transitive `#print axioms` |
| What about the executable? | the Rust↔Lean correspondence is **not** established; packed front-end is unverified engineering (see §4) |

Note for reviewers: a clean `#print axioms` does **not** rule out an over-strong hypothesis — the theorem's
*type* must be read. "0 sorries" and target counts are supporting checks, not the argument.

**Reproducibility blocker:** `lakefile.toml:16` has `path = "../anonymous_credentials/shared/credential-policy"`
— a relative dep on a sibling repo. A fresh checkout without that neighbour will not build, so independent
reproduction fails. Fix: pin it to a git rev, or isolate the core verification target from it. Acceptance test
= `lake build` + the axiom audit from a clean clone with only git-pinned deps (CompPoly, z-lean, ArkLib are
already git-pinned — fine).

## 3. The mechanical rename (after §1–2 land)

**3a. Dependency closure first (do NOT archive `Zook/` wholesale).** `corollary_profileAll`'s statement uses
`Bizook.Capstone.Targets.capstoneFor`, and `Capstone/{Targets,TargetsRev2,GenericTargets}.lean` + the
`F02/F03/F05` work files import the `Zook` namespace. So **part of `Zook/` is in the active artifact.** Compute
the transitive closure of `corollary_profileAll`; every `Zook/` def it reaches is KEPT (active math). Only the
`Zook/` material NOT in the closure — the 22 unproved `*Target` Props and the empty `Proofs/` scaffold that
nothing depends on — is archived to a labelled historical area.

**3b. Resolve the `Bizook`↔`Zook` collision by merge, not find-replace.** The current split is `Zook` (generic
paper scaffold, mostly unproved) and `Bizook` (char-2, certified, imports Zook). Merge the certified `Bizook`
development into the `Zook` namespace as its main proof body; the kept `Zook` definitions (3a) stay as the
shared base they already are. `Bizook`'s former imports of `Zook` become internal references — no self-import,
because it's one namespace now. Dedupe anything the scaffold and the proof both define.

**3c. Keep an old→new declaration map.** Many `evidence/` files and links name `Bizook.Capstone.*`,
`bizookModel128`, `rust/bizook*`. A map file (old path/decl → new) lets those be updated mechanically and lets
historical audit reports still resolve.

**3d. Rust + experiments:** label `rust/bizook`, `rust/bizook-pk`, `bizook3` by their relation to the theorem
(implementation under evaluation vs the verified model). Rename on the same map if desired; the Rust is not
part of the Lean artifact, so it can lag.

## 4. Remaining departures that still need a correspondence argument (even after renaming)

Renaming removes a *misleading* distinction; it does not erase the *real* deltas. These must be stated, not
hidden under the Zook name:

- **Packed front-end (Design Q)** — the Flock-beating layer is beyond the Zook paper and **unverified**
  (`evidence/FLOCK_COMPARE/DESIGN_Q/PACKED_VERIFICATION_PLAN.md`, obligations N1–N12). Label it an
  implementation/engineering layer with its own (open) verification, not part of the checked theorem.
- **Bookkeeping variants vs the paper** — Beaver-style product gadget, sum-zero fold masks, centralized W2,
  LAY-DP layout, kernel factorization differ in *form* from the paper's constructions. Each needs an explicit
  "same object, different presentation" note or a labelled formalization variant.
- **Scope of the checked theorem** — char-2, unique-decoding instantiation; the paper also has list decoding
  over any ring/module. State the instantiation precisely; don't imply the full paper is verified.

## 5. Acceptance (before = after on the math)

Before and after §3, export the theorem **statements** of the headline decls and their `#print axioms`, then
rebuild from a clean checkout. The two must match exactly; the rename is a relabelling, not a change to what is
proved. Preserve historical audit outputs as provenance, not as checks of the renamed sources.

*Central review question after the rename:* **does the protocol defined in Lean faithfully represent Zook as
in the paper, and does the checked theorem establish the claimed security for that protocol?** The rename
removes the misleading name; reading the definitions is what establishes that the distinction was unnecessary.

*This runbook is planning + handoff. It does not itself rename anything. Execution is the coordinator's, on the
user's go-ahead in that session.*
