import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R07

/-!
# C09 — deterministic code-check and evaluation identities

Task C09, against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2.C09`):

`C09.Target b := pair0 ∧ pairNext ∧ placeNextInv ∧ foldEnc b ∧ eqwFold ∧ blinderLin b`.

Delivered (namespace `Zook.Char2.Capstone.C09`), every identity for ARBITRARY words / matrices /
vectors (no honesty, no code hypothesis), arbitrary challenges (zeros included), any field. Only
the conjuncts the capstone consumes are proved here; the full `C09.Target` is not assembled.

* `placeNext_eq`      — under `StepAdm l l'` the frozen `placeNext l l' v pads` IS the level-0
  placement `placeLevel0 l' (vecD v) pads` (the one LAY-DP map, `body | pads | carried`).
* `pairNext_holds`    — `⟨V, placeNext l l' k 0⟩ = Σ_{i : Fin l.K} msgCell l' V i · k i`.
* `placeNextInv_holds`— `msgCell l' (placeNext l l' v pads) i = v i` (exact reshape, any pads).
* `foldEnc_holds`     — `Enc` commutes with one column fold (`foldCols`).
* `pair_switchKernel` — the switch pairing `⟨V, switchKernel b l l' k' Q ζ⟩ =
  Σ_i msgCell l' V i · (k' i + Σ_u ζ_u Bas(Q_u) i)` (consumer convenience for C05).

No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.C09

section Layout
variable {F : Type} [Field F]

/-- under `StepAdm`, the next-level placement is the level-0 placement of `vecD v` -/
theorem placeNext_eq (l l' : LevelShape) (h : StepAdm l l') (v : Fin l.K → F)
    (pads : Fin l'.m → Fin l'.κ → F) :
    placeNext l l' v pads = placeLevel0 l' (vecD v) pads := by
  funext c
  simp only [placeNext, placeLevel0, h.1]

omit [Field F] in
/-- the message region of level `l'` covers the whole column of level `l` -/
theorem K_le_region (l l' : LevelShape) (h : StepAdm l l') : l.K ≤ l'.m * (l'.body + l'.carried) := by
  obtain ⟨h1, h2⟩ := h
  unfold LevelShape.K
  rw [Nat.mul_add, h1]
  omega

/-- the frozen `C09.pairNext` -/
theorem pairNext_holds : C09.pairNext (F := F) := by
  intro l l' h V k
  calc (∑ c, ∑ i, V c i * placeNext l l' k (fun _ _ => 0) c i)
      = ∑ n ∈ Finset.range (l'.m * (l'.body + l'.carried)), msgCell l' V n * vecD k n := by
        rw [placeNext_eq l l' h, Zook.Char2.Capstone.R07.pair_placeLevel0]
    _ = ∑ n ∈ Finset.range l.K, msgCell l' V n * vecD k n :=
        (Finset.sum_subset (Finset.range_subset_range.2 (K_le_region l l' h)) fun n _ hn => by
          simp [vecD, show ¬ n < l.K from fun h' => hn (Finset.mem_range.2 h')]).symm
    _ = ∑ i : Fin l.K, msgCell l' V i * k i := by
        rw [← Fin.sum_univ_eq_sum_range (fun n => msgCell l' V n * vecD k n)]; simp [vecD]

/-- the frozen `C09.placeNextInv` -/
theorem placeNextInv_holds : C09.placeNextInv (F := F) := by
  intro l l' h v pads i
  rw [placeNext_eq l l' h,
    Zook.Char2.Capstone.R07.msgCell_placeLevel0' l' (vecD v) pads i
      (lt_of_lt_of_le i.isLt (K_le_region l l' h))]
  simp [vecD]

end Layout

section Code
variable {F : Type} [Field F]

/-- the frozen `C09.foldEnc` -/
theorem foldEnc_holds (b : CodeFam F) : C09.foldEnc b := by
  intro n K r V θ
  funext x c
  simp only [encInter, enc, foldCols, foldOnce, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

/-- the switch pairing (C05 convenience): pairing ANY next-level matrix with the frozen
`switchKernel` is the `msgCell` pairing with `k' + Σ_u ζ_u Bas(Q_u)` -/
theorem pair_switchKernel (b : CodeFam F) (l l' : LevelShape) (h : StepAdm l l')
    (V : Fin l'.m → Fin l'.K → F) (k' : Fin l.K → F) {t : ℕ} (Q : QueryTuple t l.n)
    (ζ : Fin t → F) :
    (∑ c, ∑ i, V c i * switchKernel b l l' k' Q ζ c i) =
      ∑ i : Fin l.K, msgCell l' V i * (k' i + ∑ u, ζ u * Bas b l.n l.K (Q u) i) :=
  pairNext_holds l l' h V _

end Code

end Zook.Char2.Capstone.C09
