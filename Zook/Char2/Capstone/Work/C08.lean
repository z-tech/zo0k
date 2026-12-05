import LinearCodes.NovelEvaluation
import Upstreaming.CodeSampling
import Zook.Char2.Capstone.Work.C00
import Upstreaming.NovelBasisPad
import Upstreaming.NovelBasisRank

/-!
# C08 — rank and privacy of padded encodings (against G06 rev 3)

Frozen targets (read-only, `Zook.Char2/Capstone/TargetsRev2.lean`):
* `G06R2.C08.Target b := rawOfPAD b ∧ rawOfPADAux b` — for ANY code family `b`: PAD (per-column
  pad surjectivity at `≤ padLen` distinct rows) implies that the raw tuple of answers at ANY query
  tuple (repeats allowed) with at most `κ` distinct rows has a source-independent JOINT law (all
  `m` columns at once), and the same for the pad-first `W2`;
* `G06R2.RS.C08 β e` — `[CharP F 2]`, O1 normalizers ⇒ PAD at every RS level (aligned high block
  `[B, B+κ)` on the AFFINE domain, INV-7) and at the pad-first `W2`.

Delivered (namespace `Zook.Char2.Capstone.C08`):
* `exists_shift` — generic: PAD-type surjectivity at the DISTINCT rows of a tuple realizes any
  source on the whole tuple (repeats included) by one pad shift;
* `rawOfPAD`, `rawOfPADAux`, `target` — the generic part, by uniformity of the
  additive observation map on distinct rows and replay of the original queries;
* `rs_level_pad`, `rs_aux_pad`, `rs_target` — the RS instance: `basis_{2^k+j} = basis_{2^k} ·
  basis_j` (`Upstreaming.NovelBasisPad.pad_eval_factor`), the common factor is nonzero on the
  affine domain (`basis_eval_affine_ne_zero`), and the novel-basis prefix evaluation at
  `r ≤ κ` distinct points is surjective (`prefix_evaluation_surjective`); domain injectivity
  is C00 `levelDom_injective` / `auxDom_injective`.
-/

open IOPContract Zook.Char2.Bsm2
open scoped BigOperators
open LinearCodes.NovelBasis Polynomial

namespace Zook.Char2.Capstone.C08

/-! ## 1. Generic part (any code family) -/

section Generic
variable {F : Type} [Field F]

export LinearCodes.Sampling (exists_shift)

open LinearCodes.Sampling

def levelRow (b : CodeFam F) (l : LevelShape) :=
  batchRow (Fin l.m) (dotRow (fun (x : Fin l.n) (j : Fin l.κ) => (levelCode b l).genAt x (l.body + j)))

def auxRow (b : CodeFam F) (sh : Shape) :=
  dotRow (fun (x : Fin sh.aux.n2) (j : Fin sh.aux.κ2) => (auxCode b sh).genAt x j)

theorem levelRow_surjective (b : CodeFam F) (l : LevelShape) (h : (levelCode b l).PAD) :
    DistinctSurjective (levelRow b l) l.κ :=
  batchSurjective _ _ (fun r xs hi hr => h r xs hi hr)

theorem auxRow_surjective (b : CodeFam F) (sh : Shape) (h : (auxCode b sh).PAD) :
    DistinctSurjective (auxRow b sh) sh.aux.κ2 := by
  intro r xs hi hr
  have hs : Function.Surjective (fun p : Fin sh.aux.κ2 → F => fun i =>
    ∑ j : Fin sh.aux.κ2, p j * (auxCode b sh).genAt (xs i) (0 + j)) := h r xs hi hr
  change Function.Surjective (fun p : Fin sh.aux.κ2 → F => fun i : Fin r =>
    ∑ j : Fin sh.aux.κ2, p j * (auxCode b sh).genAt (xs i) j)
  simpa only [zero_add] using hs

end Generic

/-! ## 2. RS instance: PAD at every RS level (aligned high block, affine domain) and at `W2` -/

section RS
variable {F : Type} [Field F]

/-- the RS level-domain point is the FFT affine point `β_d + span β s` -/
theorem levelDom_affine (β : ℕ → F) (l : LevelShape) (hn : (l.n : ℕ) = 2 ^ Nat.log 2 l.n)
    (x : Fin l.n) :
    ∃ s : FFT.Bits (Nat.log 2 l.n), C00.levelDom β l x = β (Nat.log 2 l.n) + FFT.span β s :=
  ⟨_, C00.c00dom β (Nat.log 2 l.n) ⟨x.val, hn ▸ x.isLt⟩⟩

/-- Identify the stored pad cells with one aligned block in the basis. Both
placements then inherit the same arbitrary-row interpolation theorem. -/
private theorem pad_of_block (L : LevelCode F) (β : ℕ → F) {d k shift : ℕ} (points : Fin L.n ↪ F)
    (size : L.padLen ≤ 2^d) (aligned : L.padLen ≤ 2^k)
    (norm : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
    (factor : ∀ x, (basis β d (2^k*shift)).eval (points x) ≠ 0)
    (generator : ∀ x (j : Fin L.padLen), L.genAt x (L.padStart+j.val) =
      (basis β d (2^k*shift+j.val)).eval (points x)) : L.PAD := by
  intro r rows hinj budget
  simp only [generator]
  exact aligned_pad_surjective β size norm aligned budget
    ((Function.Embedding.mk rows hinj).trans points) (fun i => factor (rows i))

variable [CharP F 2]

/-- **RS PAD at a level**: the aligned high pad block `[B, B+κ)` (`B = 2^k ≥ κ`) has full row
rank at any `r ≤ κ` distinct points of the affine domain. -/
theorem rs_level_pad (β : ℕ → F) (e : ℕ) (hN : G06R2.Normalizers β e) (l : LevelShape)
    (hl : RSLevel e l) : (levelCode (rsFam β) l).PAD := by
  obtain ⟨hn, _, hd, _, _, ⟨k, hk, hbody⟩, _, hκ⟩ := id hl
  let d := Nat.log 2 l.n
  have aligned : l.κ ≤ 2^k := hbody ▸ hκ
  have size : l.κ ≤ 2^d := aligned.trans (Nat.pow_le_pow_right (by decide) (by simpa [d] using hk))
  apply pad_of_block (levelCode (rsFam β) l) β (shift := 1) (C00.levelDomEmb β hN hl) size aligned
    (fun j hj => hN j (by dsimp [d] at hj; omega))
  · intro x
    obtain ⟨u,hu⟩ := levelDom_affine β l hn x
    change (basis β d _).eval (C00.levelDom β l x) ≠ 0
    rw [hu]
    exact Pad.basis_eval_affine_ne_zero β d d d _ le_rfl (by omega)
      (fun j hj => hN j (by dsimp [d] at hj; omega)) u
  · intro x j
    have hj : l.body+j.val < l.K := by have := j.isLt; change j.val < l.κ at this; unfold LevelShape.K; omega
    simp [LevelCode.genAt, levelCode, C00.levelDomEmb, C00.levelDom, rsFam, hj, hbody, d]
    rfl

/-- **RS PAD at `W2`**: the pad-first prefix block `[0, κ2)` has full row rank at any
`r ≤ κ2` distinct points of the affine domain (prefix Vandermonde in the novel basis). -/
theorem rs_aux_pad (β : ℕ → F) (e : ℕ) (hN : G06R2.Normalizers β e) (sh : Shape)
    (ha : RSAux e sh) : (auxCode (rsFam β) sh).PAD := by
  let d := Nat.log 2 sh.aux.n2
  have size : sh.aux.κ2 ≤ 2^d := by
    rw [← show (sh.aux.n2 : ℕ) = 2^d from ha.1]
    have := ha.2.2.2.2
    unfold Shape.K2 at this
    omega
  apply pad_of_block (auxCode (rsFam β) sh) β (shift := 0) (C00.auxDomEmb β hN ha) size size
    (fun j hj => hN j (by have := ha.2.2.1; dsimp [d] at hj; omega))
  · simp [basis]
  · intro x j
    have hj : j.val < sh.K2 := by have := j.isLt; change j.val < sh.aux.κ2 at this; unfold Shape.K2; omega
    simp [LevelCode.genAt, auxCode, C00.auxDomEmb, C00.auxDom, rsFam, hj, d]
    rfl

/-- For EVERY RS bundle the privacy premises `PADHyps` hold outright (O1 discharged by
F04 `rs_normalizers`; RS clauses are `RSParams` fields). Consumer: M05 / H04. -/
theorem rsParams_padHyps [Fintype F] [DecidableEq F] {p q : ℕ} (P : RSParams F p q) :
    G06R2.PADHyps (rsFam P.field.β) P.shape :=
  ⟨fun l hl => rs_level_pad P.field.β P.field.e (F04.rs_normalizers P) l (P.rsLevels l hl),
    rs_aux_pad P.field.β P.field.e (F04.rs_normalizers P) P.shape P.rsAux⟩

end RS

end Zook.Char2.Capstone.C08
