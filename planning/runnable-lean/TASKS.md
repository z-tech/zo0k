# Runnable Lean Zook: task list

Written 2026-12-07. Each task below is meant to be done by one worker in one sitting.
Do them in order unless the "Needs" line says otherwise. Read "Background" and "Rules"
before any task.

## Goal

A Lean program, `lake exe zook-run`, that runs the Zook prover and the Zook verifier on a
real input and prints whether the verifier accepts, with timings.

## Background (facts checked on 2026-12-07)

- The repository holds a Lean **proof** about Zook. It has no executable: `lakefile.toml`
  declares three `lean_lib`s and no `lean_exe`, and no file defines `main`.
- The prover and verifier already exist as ordinary Lean functions:
  - `Zook.Char2.Capstone.P00.prover` (`Zook/Char2/Capstone/Work/P00.lean:392`), type `ProverFn F p q sh`.
  - `Zook.Char2.Capstone.P01.verifier` (`Zook/Char2/Capstone/Work/P01.lean:111`), type `QueryFn F p q sh`.
  - Both are plain `def`s (not `noncomputable`), generic in the field `F`, the code family
    `b : CodeFam F` and the constraint system `cs`. So Lean can compile them once every
    argument is computable.
  - `ProverFn`, `QueryFn`, `mkIOP`: `Zook/Char2/Capstone/TargetsRev2.lean:120,124,143`.
  - `Shape`, `RoundKind`, `Rand`, `Coins`, `CodeFam`, `SparseIndex`, `Params`:
    `Zook/Char2/Capstone/InterfacesRev2.lean` (lines 103, 297, 368, 409, 170, 60, 285).
  - Honest transcript builder: `honestOf` (`Zook/Char2/Capstone/Work/M02.lean:240`).
  - The verifier is a `Query` tree; `Query.run` (from the z-lean dependency, namespace
    `IOPKnowledge.Query`) executes it against proof strings.
- What stops it from running today:
  1. The fields used in the proof are Mathlib's `GaloisField 2 8` and `GaloisField 2 128`
     (`InterfacesRev2.lean:718`, `Capstone/Field.lean:7`). Their `Fintype` and `DecidableEq`
     instances are `noncomputable`.
  2. The Reed–Solomon code family `rsFam` (`InterfacesRev2.lean:634`) is `noncomputable`.
  3. Nothing samples coins and challenges, and nothing calls the prover and verifier.
  4. Messages are functions `Fin n → F`, not arrays. Each cell is recomputed every time it
     is read, so a direct run may be very slow even on tiny inputs.
- Computable fields already exist in the CompPoly dependency
  (`.lake/packages/CompPoly/CompPoly/Fields/Binary/`):
  - `BTF₃ := ConcreteBTField 3`, 8 bits, with `Field`, `DecidableEq`, `Fintype`
    (`AdditiveNTT/Impl.lean:71-77`).
  - `ConcreteBF128Ghash`, 128 bits, with `Field` (`BF128Ghash/Impl.lean:658`) and
    `CharP _ 2` (`:701`).
- Smallest ready-made shape: `shapeS2` with `p = q = 1` (`InterfacesRev2.lean:689`);
  it has 10 rounds (`schedule_shapeS2`, same file) and satisfies the RS conditions for
  an 8-bit field (`shapeS2_rs`, `shapeS2_rsAux`).
- What the Lean model is: the interactive protocol with ideal oracles. The verifier reads
  cells of the prover's messages directly. There is no Merkle tree, no hash and no
  Fiat–Shamir step in Lean; those exist only in the Rust crate `rust/zook`. Tasks 1–9
  make the proved model run. Tasks 10–12 (optional, larger) add the missing layers.

## Rules (apply to every task)

1. Call the protocol "Zook". No other names.
2. Do not edit `TargetsRev2.lean`, `InterfacesRev2.lean` or `CommittedVerifier.lean`.
   Do not edit any existing file under `Zook/Char2/` unless the task says so. New code
   goes under `Zook/Run/`.
3. No `sorry`, no new `axiom`, no `native_decide`. `partial def` and `IO` are fine in
   driver code, never inside a statement that a theorem depends on.
4. Do not run `lake build` in this checkout, and do not change git state (no commit,
   checkout, stash, reset, branch). Build in a separate copy. The known working place is
   the bench server: restore the Lean tree with `~/night/lean-setup-ram.sh` (it rebuilds
   `/ram/zook`), copy your new files there, and run every command through `~/bench-run`.
   A full build is about 3 minutes there.
5. Toolchain is fixed: Lean 4.35.0, Mathlib v4.35.0, dependency revisions as in
   `lakefile.toml`. Do not bump anything.
6. If a step fails for a reason the task did not foresee, stop and write what you found
   in `planning/runnable-lean/NOTES.md` under the task id. Do not work around it by
   weakening the goal.
7. When a task is done, append to `planning/runnable-lean/NOTES.md`: task id, files
   created, the exact command you ran, and its output (trimmed).

## Phase 1: run the proved definitions as they are

### T1. Computability audit

- Needs: nothing.
- Read: `P00.lean`, `P01.lean`, `M02.lean` (all in `Zook/Char2/Capstone/Work/`), and the
  definitions they call in `R00.lean`, `HonestWire.lean`, `InterfacesRev2.lean`.
- Do: create `Zook/Run/Audit.lean` that imports `Zook.Char2.Capstone.Work.P05` and, for
  each of `P00.prover`, `P01.verifier`, `P01.decisionCore`, `M02.honestOf`,
  `M02.readList`, contains a line of the form
  `def auditProver := @Zook.Char2.Capstone.P00.prover` (a non-`noncomputable` alias).
  Lean rejects the alias if the target depends on noncomputable code.
- Also list which type-class arguments each one takes (`Field`, `Fintype`, `DecidableEq`,
  `CharP`) and whether the body ever enumerates the field (`Finset.univ : Finset F`,
  `∑ a : F`). Enumerating a 128-bit field at run time would never finish.
- Done when: the file builds, and `NOTES.md` has a table: definition, computable yes/no,
  instances needed, enumerates the field yes/no. For every "no", name the definition that
  blocks it.

### T2. Executable 8-bit field

- Needs: nothing.
- Read: `.lake/packages/CompPoly/CompPoly/Fields/Binary/AdditiveNTT/Impl.lean:28-100`.
- Do: create `Zook/Run/Field8.lean` with `abbrev F8 := BTF₃` (or `ConcreteBTField 3`),
  and make sure these instances resolve without `noncomputable`:
  `Field F8`, `Fintype F8`, `DecidableEq F8`, `CharP F8 2`, `Repr F8`, `Inhabited F8`.
  Add any that are missing (prove `CharP` from `1 + 1 = 0`). Add
  `def F8.ofNat (n : Nat) : F8` and `def F8.toNat : F8 → Nat`.
- Done when: `#eval` shows `(F8.ofNat 3 * F8.ofNat 7).toNat`, `(F8.ofNat 5)⁻¹ * F8.ofNat 5 = 1`
  as `true`, and `Fintype.card F8 = 256` is proved by `by decide` or `rfl`-style proof
  (no `native_decide`).

### T3. Executable code family

- Needs: T2.
- Read: `InterfacesRev2.lean:165-200` (`CodeFam`, `enc`, `encInter`) and `:625-650`
  (`domN`, `rsFam`).
- Do: create `Zook/Run/Code.lean` with a computable
  `def rsRun (β : ℕ → F) : CodeFam F`: entry `(n, K, x, i)` is the value of the `i`-th
  basis polynomial at the `x`-th point of the domain `domN β (Nat.log 2 n)`. Start with
  the plain monomial basis (`point ^ i`); that is a Reed–Solomon code with distinct
  points, which is all the prover needs in order to run. Choose `β j := F8.ofNat (2^j)`
  for `j < 8`.
- Do not try to prove `rsRun = rsFam` here (that is T9).
- Done when: `#eval` prints the 16 × 4 generator table for `n = 16, K = 4` over `F8`,
  and a `by decide` example shows its 16 domain points are pairwise distinct.

### T4. Toy instance

- Needs: T2.
- Read: `InterfacesRev2.lean:55-75` (`Entry`, `SparseIndex`, `denote`), the definition
  of `Zook.R1CS.Sat` (search `def Sat` under `Zook/`), `shapeS2` and the theorems after
  it (`InterfacesRev2.lean:685-715`).
- Do: create `Zook/Run/Toy.lean` with, for `p = q = 1` over `F8`:
  - `toyIdx : SparseIndex F8 1 1` encoding one constraint that says "witness × witness =
    public input" (read `Sat` to place the three entries correctly);
  - `toyX : Fin 1 → F8`, `toyW : Fin 1 → F8` with `toyX = toyW * toyW`;
  - `toyBadW` that does not satisfy it;
  - `toyShape := shapeS2`.
- Done when: `example : toyIdx.denote.Sat toyX toyW := by decide` and
  `example : ¬ toyIdx.denote.Sat toyX toyBadW := by decide` both build.

### T5. Sampling coins and challenges

- Needs: T2.
- Read: `InterfacesRev2.lean:297-345` (`RoundKind`, `RoundKind.Chal`), `:368`
  (`Rand`), `:409` (`Coins`), and the `Seq` type used in `ProverFn`.
- Do: create `Zook/Run/Sample.lean`:
  - a tiny deterministic generator (state `Nat`, splitmix or `StdGen`);
  - `sampleChal : (k : RoundKind) → Gen → k.Chal F8 × Gen` covering every constructor
    (full field element, nonzero element, query tuple `Fin t → Fin n`, barrier `PUnit`);
  - `sampleChals : Gen → Chals F8 1 1 toyShape × Gen` (all rounds);
  - `sampleCoins : Gen → Coins F8 1 1 toyShape × Gen`.
  Store sampled vectors in an `Array` and index it, so that reading a value twice
  returns the same value without rerunning the generator.
- Done when: `#eval` prints the challenge of each of the 10 rounds for seed 1 in a
  readable form, and two runs with the same seed print the same thing.

### T6. Driver: run the model prover and verifier

- Needs: T1, T3, T4, T5.
- Read: `M02.lean:230-250` (`honestOf`), `P01.lean:1-120` (`readThenDecide`,
  `verifier`), `Query.run` in the z-lean package (`rg -n 'def run' .lake/packages/sumcheck`).
- Do: create `Zook/Run/Driver.lean` with
  `def runOnce (seed : Nat) (x w) : Bool × Nat` that samples coins and challenges,
  builds the honest proof strings with `honestOf` (or by calling `P00.prover` round by
  round with the challenge prefix), runs `(P01.verifier (rsRun β) toyIdx.denote x ρ).run proofs`,
  and returns the decision bit plus the number of cells read.
- Before running the verifier, materialise each proof string once into an `Array F8`
  and hand the verifier a lookup into that array. Without this, each cell read reruns
  the prover.
- Done when: `#eval runOnce 1 toyX toyW` returns `(true, _)` in under 60 seconds on the
  server. If it takes longer, record the time, find which round is slow with
  per-round timing, and report in `NOTES.md` (see T8, which removes the slowness).

### T7. Executable target and tests

- Needs: T6.
- Do:
  - create `Zook/Run/Main.lean` with `def main (args : List String) : IO UInt32`:
    arguments `--seed N`, `--bad` (use `toyBadW`), `--tamper R POS` (flip one cell of
    round `R` after proving). Print `accept` or `reject`, cells read, prover ms,
    verifier ms (`IO.monoMsNow`). Exit code 0 on accept, 1 on reject.
  - add to `lakefile.toml` (this one edit is allowed):
    ```toml
    [[lean_exe]]
    name = "zook-run"
    root = "Zook.Run.Main"
    ```
  - create `scripts/run-zook-lean.sh` that runs: 20 seeds honest (all must accept);
    20 seeds `--bad` (count rejections); for one seed, tamper each cell the verifier
    reads (count rejections).
- Done when: all 20 honest runs accept. Report the reject counts for the other two
  sets; do not require 100% (the protocol has a soundness error, and an 8-bit field
  makes it large). If any honest run rejects, that is a bug: stop and report the seed.

## Phase 2: make it fast enough for real sizes

### T8. Array-based prover

- Needs: T7.
- Read: `P00.lean` whole file (416 lines). Note `proverKind` at line 367: one case per
  round kind.
- Do: create `Zook/Run/FastProver.lean` with
  `def proveAll (b cs x w coins chals) : Array (Array F)` that produces all rounds'
  strings, computing each intermediate object (encoded oracles, folded columns, running
  claims) once and storing it in arrays. Keep it generic in `F`. Mirror `proverKind`
  case by case; do not redesign the protocol.
- Add `Zook/Run/FastCheck.lean`: for 50 seeds on the toy instance, compare every cell of
  `proveAll` with `P00.prover`. Print the first mismatch (round, position, both values).
- Done when: 50 of 50 seeds match on every cell, and `zook-run --fast` proves the toy
  instance at least 10× faster than T7's time.

### T9. Agreement theorems

- Needs: T8. Three independent parts; each can go to a different worker.
- (a) `Zook/Run/AgreeCode.lean`: prove `rsRun β = rsFam β`, or, if the bases differ,
  swap T3's basis for a computable copy of `LinearCodes.NovelBasis.basis` and prove
  that. Without this, the run uses a different (still valid) code than the theorem
  `corollary_profileAll` talks about.
- (b) `Zook/Run/AgreeProver.lean`: prove
  `(proveAll b cs x w c ρ)[i][pos] = P00.prover b cs x w c i (prefix ρ i) pos` for all
  in-range `i`, `pos`. Go one round kind at a time; each case is its own lemma.
- (c) `Zook/Run/AgreeField.lean`: state (and prove if a ring isomorphism is already in
  CompPoly, see `Fields/Binary/Tower/Equiv.lean`) that `F8 ≃+* GaloisField 2 8`.
- Done when: each file builds with no `sorry`. If a part cannot be finished, leave the
  statement out of the build and describe the gap in `NOTES.md`; do not leave `sorry`.

### T10. 128-bit field and a larger instance

- Needs: T8.
- Read: `.lake/packages/CompPoly/CompPoly/Fields/Binary/BF128Ghash/Impl.lean`,
  `InterfacesRev2.lean:654-680` (`FieldShape`, `RSParams`), `TargetsProfiles.lean`
  (the profile shapes used by the capstone theorem).
- Do: create `Zook/Run/Field128.lean` (`abbrev F128 := ConcreteBF128Ghash`, the same
  instance list as T2; `Fintype` must exist but must never be enumerated, so confirm
  with T1's table that nothing in the run path enumerates the field). Create
  `Zook/Run/Bench.lean`: a generated R1CS instance with `p + q = 2^k` for `k = 6, 8,
  10, 12`, a shape that satisfies `Adm` for it (check with `by decide` for the small
  ones, or a runtime `decide` printed by the program), and timing output.
- Done when: `zook-run --field 128 --log-size 10` accepts, and `NOTES.md` has a table
  of prover ms and verifier ms for each size, with the machine named. At most 3 timed
  runs per size.

## Phase 3 (optional, do not start without the owner's go-ahead)

These add what the Lean model does not have. They are new code with no existing proof
behind them.

### T11. BLAKE3 and Merkle commitments in Lean

- Create `Zook/Run/Blake3.lean` (the compression function and keyed hash over
  `UInt32`), tested against the official BLAKE3 test vectors, and `Zook/Run/Merkle.lean`
  (commit to an `Array F`, open positions, verify paths). Match the parent and leaf
  formats used in `rust/zook` (read the Rust first and cite file and line in comments).
- Done when: test vectors pass, and for 100 random arrays every opened path verifies
  and every tampered path fails.

### T12. Non-interactive proof

- Needs: T8, T11.
- Create `Zook/Run/FiatShamir.lean`: derive each round's challenge from a transcript
  hash in place of T5's generator; a `Proof` structure (roots, the cells the verifier
  reads, their paths); `prove : instance → witness → Proof` and
  `verify : instance → Proof → Bool`; byte serialisation and proof size output.
- Done when: `zook-run --noninteractive` accepts honest proofs, rejects a proof with any
  single byte flipped (test at least 200 positions), and prints the proof size in bytes.
- Matching the Rust crate's proof bytes exactly is a separate, later task; do not
  attempt it here.
