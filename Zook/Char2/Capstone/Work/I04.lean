import Zook.Char2.Capstone.Work.C07

/-!
# I04 — the permitted named extractor `E_B` and its access factorization

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`, I04 section unchanged rev 4 → rev 5):

```
def I04.agree (P : Params F p q) (decCol : ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : ProverFn F p q P.shape) (verifier : QueryFn F p q P.shape) : Prop :=
  C07.DC P.code P.shape.level0.n P.shape.level0.K P.shape.level0.rad decCol →
  (levelCode P.code P.shape.level0).U →
  ∀ x (pf : Proofs F p q P.shape) (c : Unit),
    EB P.code decCol prover verifier x pf c =
      (decSpec P.code P.shape.level0.n P.shape.level0.K P.shape.level0.m P.shape.level0.rad
        (firstWord p q P.shape pf)).elim 0 (wpart P.shape.level0 q)
def I04.access (P) (decCol) (prover) (verifier) : Prop :=
  ∀ x x' (pf pf' : Proofs F p q P.shape) (c c' : Unit),
    pf ⟨0, roundsOf_pos p q P.shape⟩ = pf' ⟨0, roundsOf_pos p q P.shape⟩ →
      EB P.code decCol prover verifier x pf c = EB P.code decCol prover verifier x' pf' c'
def I04.Target P decCol prover verifier : Prop := agree P decCol prover verifier ∧ access P decCol prover verifier
```

`E_B` (frozen `G06R2.EB`) is `firstMessageExtractor (mkIOP prover verifier) (DB P.code decCol) _`:
it reads ONLY the first proof string `Π₁`, reshapes it row-major into the level-0 word
`W1 : Fin n0 → Fin m0 → F`, decodes every column with the explicit decoder `decCol` (C07), keeps
the decoded columns `V` only if their common agreement with `W1` has at least `need = n0 − rad0`
rows, and outputs `wpart V` (the ONE frozen LAY-DP index map); otherwise the total default `0`.
Its coin type is `Unit`; its type contains no challenge, no auxiliary/intermediate witness and no
prover/verifier dependence (`eb_indep`); the relation `cs.Sat` occurs nowhere in its definition.

Delivered (namespace `Zook.Char2.Capstone.I04`):
* §1 generic (ANY code family, ANY decoder satisfying `C07.DC`; reusable, protocol-neutral):
  `agreeSet_eq_agreeRows` (rfl), `close_iff_need_le` (radius form ↔ `need = n − rad` form, i.e.
  the F04.radDC relation `n ≤ (n − rad) + rad`, which holds in `ℕ` for every `n, rad`),
  `extractCore_of_decSpec_some` (AGR: DC alone), `extractCore_of_decSpec_none` (U alone),
  `extractCore_eq_decSpec` (exact agreement, DC + U of the `codeAt` record).
* §2 the frozen assembly: `eb_apply` / `eb_eq_db` / `db_apply` (rfl unfoldings), `eb_indep`,
  `firstWord_eq_firstWordOf` (rfl), `db_agree` (`D_B` agreement on a single first string, the form
  consumed by `nativeState` users I05/S05/S06), `codeAt_U_of_levelCode` (bridge, rfl).
* §3 frozen targets: `agree`, `access`, `target : I04.Target P decCol prover verifier` — NO
  hypotheses beyond the frozen binders (DC and U are the target's own premises).
* §4 contract legality: `eb_contractType` (`E_B` has exactly the Review extractor type of
  `IOP.KnowledgeSound` for `mkModel`, coins `Unit` with `Fintype`/`Nonempty`).
* §5 RS instance with BOTH premises discharged: `agree_rs` (DC from `C07.c07_target`, level-0 U
  from `C02.level_u` + `F04.rs_normalizers`), `target_rs`.
-/

open Zook.Char2.Bsm2
open IOPContract
open scoped BigOperators

namespace Zook.Char2.Capstone.I04

/-! ## 1. Generic explicit-decoder core vs the analysis decoder (any code, any DC decoder) -/

section Generic
variable {F : Type} [Field F] [DecidableEq F]

/-- the extractor's agreement set is the interface's `agreeRows` (definitional) -/
theorem agreeSet_eq_agreeRows (b : CodeFam F) (n : ℕ+) (K m : ℕ) (V : Fin m → Fin K → F)
    (y : Fin n → Fin m → F) :
    G06R2.agreeSet (enc b n K) V y = agreeRows b n K m V y := rfl

/-- radius form of `Close` ↔ the extractor's agreement check with `need = n − rad`.
(The `→` direction is the F04.radDC relation `n ≤ (n − rad) + rad`, true for all `n rad : ℕ`.) -/
theorem close_iff_need_le {b : CodeFam F} {n : ℕ+} {K m rad : ℕ} {V : Fin m → Fin K → F}
    {y : Fin n → Fin m → F} :
    Close b n K m rad V y ↔ (n : ℕ) - rad ≤ (G06R2.agreeSet (enc b n K) V y).card := by
  rw [close_iff_agree, agreeSet_eq_agreeRows]
  omega

/-- **AGR** (the direction soundness consumes; DC alone, no U): if the analysis decoder returns
`V`, the explicit core outputs `wp V`. -/
theorem extractCore_of_decSpec_some {W : Type} {b : CodeFam F} {n : ℕ+} {K m rad : ℕ}
    {decCol : G06R2.ColDecoder F n K} (hDC : G06R2.C07.DC b n K rad decCol)
    (wp : (Fin m → Fin K → F) → W) (d : W) {y : Fin n → Fin m → F} {V : Fin m → Fin K → F}
    (h : decSpec b n K m rad y = some V) :
    G06R2.extractCore decCol (enc b n K) ((n : ℕ) - rad) wp d y = wp V := by
  have hC := Zook.Char2.Capstone.C07.close_of_decSpec_some h
  have hall := Zook.Char2.Capstone.C07.decAll_of_close hDC hC
  have hneed := close_iff_need_le.mp hC
  unfold G06R2.extractCore
  rw [hall]
  exact ite_eq_left hneed

/-- **FAR** (U alone, any decoder): if the analysis decoder returns `none`, the explicit core
returns the default — whatever the column decoder outputs, the agreement check rejects it. -/
theorem extractCore_of_decSpec_none {W : Type} {b : CodeFam F} {n : ℕ+} {K m rad : ℕ}
    (decCol : G06R2.ColDecoder F n K) (hU : (G06R2.codeAt b n K rad).U)
    (wp : (Fin m → Fin K → F) → W) (d : W) {y : Fin n → Fin m → F}
    (h : decSpec b n K m rad y = none) :
    G06R2.extractCore decCol (enc b n K) ((n : ℕ) - rad) wp d y = d := by
  have hfar := (Zook.Char2.Capstone.C02.decSpecOfU b n K rad hU m y).2 h
  unfold G06R2.extractCore
  split
  · rename_i V _
    exact ite_eq_right fun hc => hfar V (close_iff_need_le.mpr hc)
  · rfl

/-- **Exact agreement** of the explicit core with the analysis decoder on EVERY word (honest or
malformed): `extractCore = (decSpec y).elim d wp`, under DC (C07) and U (C02). -/
theorem extractCore_eq_decSpec {W : Type} {b : CodeFam F} {n : ℕ+} {K m rad : ℕ}
    {decCol : G06R2.ColDecoder F n K} (hDC : G06R2.C07.DC b n K rad decCol)
    (hU : (G06R2.codeAt b n K rad).U) (wp : (Fin m → Fin K → F) → W) (d : W)
    (y : Fin n → Fin m → F) :
    G06R2.extractCore decCol (enc b n K) ((n : ℕ) - rad) wp d y =
      (decSpec b n K m rad y).elim d wp := by
  cases h : decSpec b n K m rad y with
  | some V => exact extractCore_of_decSpec_some hDC wp d h
  | none => exact extractCore_of_decSpec_none decCol hU wp d h

end Generic

/-! ## 2. The frozen assembly `D_B`, `E_B` -/

section Assembly
variable {F : Type} [Field F] [DecidableEq F] {p q : ℕ}

/-- U of a level code is U of its `codeAt` record (pads are irrelevant to U; definitional) -/
theorem codeAt_U_of_levelCode [Fintype F] {b : CodeFam F} {l : LevelShape} (hU : (levelCode b l).U) :
    (G06R2.codeAt b l.n l.K l.rad).U := hU

omit [Field F] [DecidableEq F] in
/-- `firstWord` of the whole transcript is `firstWordOf` of its first string (definitional) -/
theorem firstWord_eq_firstWordOf (sh : Shape)
    (pf : Seq (ProofString (fun _ => F) (len p q sh)) (roundsOf p q sh)) :
    firstWord p q sh pf = G06R2.firstWordOf (pf ⟨0, roundsOf_pos p q sh⟩) := rfl

/-- `D_B` unfolded: the explicit core on the reshaped first string; the statement is ignored -/
theorem db_apply {sh : Shape} (b : CodeFam F) (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K)
    (x : Fin p → F) (s : ProofString (fun _ => F) (len p q sh) 1) :
    G06R2.DB b decCol x s =
      G06R2.extractCore decCol (enc b sh.level0.n sh.level0.K) (sh.level0.n - sh.level0.rad)
        (wpart sh.level0 q) 0 (G06R2.firstWordOf s) := rfl

/-- **Factorization**: `E_B x Π c = D_B x' Π₁` for ANY statement `x'` — `E_B` is `D_B` composed
with the projection onto the first proof string. -/
theorem eb_eq_db {sh : Shape} (b : CodeFam F) (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K)
    (prover : G06R2.ProverFn F p q sh) (verifier : G06R2.QueryFn F p q sh) (x x' : Fin p → F)
    (pf : G06R2.Proofs F p q sh) (c : Unit) :
    G06R2.EB b decCol prover verifier x pf c = G06R2.DB b decCol x' (pf ⟨0, roundsOf_pos p q sh⟩) :=
  rfl

/-- `E_B` unfolded on the whole transcript -/
theorem eb_apply {sh : Shape} (b : CodeFam F) (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K)
    (prover : G06R2.ProverFn F p q sh) (verifier : G06R2.QueryFn F p q sh) (x : Fin p → F)
    (pf : G06R2.Proofs F p q sh) (c : Unit) :
    G06R2.EB b decCol prover verifier x pf c =
      G06R2.extractCore decCol (enc b sh.level0.n sh.level0.K) (sh.level0.n - sh.level0.rad)
        (wpart sh.level0 q) 0 (firstWord p q sh pf) := rfl

/-- `E_B` does not depend on the prover or verifier slots (only on code, decoder, `Π₁`) -/
theorem eb_indep {sh : Shape} (b : CodeFam F) (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K)
    (prover prover' : G06R2.ProverFn F p q sh) (verifier verifier' : G06R2.QueryFn F p q sh) :
    G06R2.EB b decCol prover verifier = G06R2.EB b decCol prover' verifier' := rfl

/-- **`D_B` agreement** on a single (arbitrary, possibly malformed) first string — the form used
by the native state `nativeState … (DB P.code decCol) …` (I05/S05/S06). -/
theorem db_agree [Fintype F] {sh : Shape} (b : CodeFam F) (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K)
    (hDC : G06R2.C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol)
    (hU : (levelCode b sh.level0).U) (x : Fin p → F) (s : ProofString (fun _ => F) (len p q sh) 1) :
    G06R2.DB b decCol x s =
      (decSpec b sh.level0.n sh.level0.K sh.level0.m sh.level0.rad (G06R2.firstWordOf s)).elim 0
        (wpart sh.level0 q) :=
  extractCore_eq_decSpec hDC (codeAt_U_of_levelCode hU) _ _ _

/-- AGR for `E_B` (DC alone): `decSpec(W1) = some V → E_B = wpart V` -/
theorem eb_of_decSpec_some {sh : Shape} (b : CodeFam F)
    (decCol : G06R2.ColDecoder F sh.level0.n sh.level0.K)
    (hDC : G06R2.C07.DC b sh.level0.n sh.level0.K sh.level0.rad decCol)
    (prover : G06R2.ProverFn F p q sh) (verifier : G06R2.QueryFn F p q sh) (x : Fin p → F)
    (pf : G06R2.Proofs F p q sh) (c : Unit) {V : Fin sh.level0.m → Fin sh.level0.K → F}
    (h : decSpec b sh.level0.n sh.level0.K sh.level0.m sh.level0.rad (firstWord p q sh pf) = some V) :
    G06R2.EB b decCol prover verifier x pf c = wpart sh.level0 q V :=
  extractCore_of_decSpec_some hDC _ _ h

end Assembly

/-! ## 3. The frozen I04 targets -/

section Targets
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- **I04.agree (frozen)**: under the target's own premises DC (C07) and level-0 U (C02), `E_B`
equals the analysis decoder's `(decSpec W1).elim 0 wpart` on every statement and EVERY (malformed)
proof-string sequence. -/
theorem agree (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.agree P decCol prover verifier := fun hDC hU _ pf _ =>
  extractCore_eq_decSpec hDC (codeAt_U_of_levelCode hU) _ _ (firstWord p q P.shape pf)

/-- **I04.access (frozen)**: `E_B`'s value is determined by `Π₁` alone (statement, later strings
and coins are ignored). Reuses the interface lemma `extractVia_reads_only_first`. -/
theorem access (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.access P decCol prover verifier := fun x x' pf pf' c c' h =>
  extractVia_reads_only_first p q P.shape _ x x' pf pf' h c c'

/-- **I04.Target (frozen)** — no hypotheses beyond the frozen binders. -/
theorem target (P : Params F p q) (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.Target P decCol prover verifier :=
  ⟨agree P decCol prover verifier, access P decCol prover verifier⟩

/-! ## 4. Contract legality of `E_B` -/

/-- `E_B` has EXACTLY the Review extractor type of `IOP.KnowledgeSound` for the named model
(statement → all `k` proof strings → coins → witness), with coins `Unit` (finite, nonempty); no
challenge, intermediate or auxiliary witness occurs in its type. -/
theorem eb_contractType (P : Params F p q) (idx : SparseIndex F p q)
    (decCol : G06R2.ColDecoder F P.shape.level0.n P.shape.level0.K)
    (prover : G06R2.ProverFn F p q P.shape) (verifier : G06R2.QueryFn F p q P.shape)
    (κ : G06R2.Ledger F p) :
    ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
      (E : (Fin p → F) →
        Seq (ProofString (fun _ => F) (G06R2.mkModel P idx prover verifier κ).len)
          (G06R2.mkModel P idx prover verifier κ).protocol.rounds → C → (Fin q → F)),
      HEq E (G06R2.EB P.code decCol prover verifier) :=
  ⟨Unit, inferInstance, inferInstance, G06R2.EB P.code decCol prover verifier, HEq.rfl⟩

end Targets

/-! ## 5. RS instance: both premises discharged -/

section RS
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {p q : ℕ}

/-- level-0 U of the RS bundle (C02 `level_u`, O1 from F04 `rs_normalizers`) -/
theorem level0_u_rs (P : RSParams F p q) : (levelCode P.toParams.code P.toParams.shape.level0).U :=
  Zook.Char2.Capstone.C02.level_u P.field.β (Zook.Char2.Capstone.F04.rs_normalizers P)
    (Zook.Char2.Capstone.C07.level0_rsLevel P)

/-- **I04.agree at the RS instance, unconditional**: with the explicit Berlekamp–Welch decoder
`decColRS P` (C07), `E_B = (decSpec W1).elim 0 wpart` on every transcript. -/
theorem agree_rs (P : RSParams F p q) (prover : G06R2.ProverFn F p q P.shape)
    (verifier : G06R2.QueryFn F p q P.shape) (x : Fin p → F) (pf : G06R2.Proofs F p q P.shape)
    (c : Unit) :
    G06R2.EB P.toParams.code (Zook.Char2.Capstone.C07.decColRS P) prover verifier x pf c =
      (decSpec P.toParams.code P.shape.level0.n P.shape.level0.K P.shape.level0.m P.shape.level0.rad
        (firstWord p q P.shape pf)).elim 0 (wpart P.shape.level0 q) :=
  agree P.toParams (Zook.Char2.Capstone.C07.decColRS P) prover verifier
    (Zook.Char2.Capstone.C07.c07_target P) (level0_u_rs P) x pf c

/-- I04.Target at the RS instance (the decoder slot `decColRS P`) -/
theorem target_rs (P : RSParams F p q) (prover : G06R2.ProverFn F p q P.shape)
    (verifier : G06R2.QueryFn F p q P.shape) :
    G06R2.I04.Target P.toParams (Zook.Char2.Capstone.C07.decColRS P) prover verifier :=
  target P.toParams _ prover verifier

end RS

end Zook.Char2.Capstone.I04
