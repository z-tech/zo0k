import Zook.Char2.Capstone.Work.I02

/-!
# S00: non-security structural premises of route R2 (Interfaces REVISION 2, Targets rev 6)

Proves the FROZEN target `G06R2.S00.Target sh` (`Zook.Char2/Capstone/TargetsRev2.lean`) for EVERY
field `F`, every `p q : ℕ` and EVERY `sh : Shape` (no admissibility premise is needed: each
conjunct is a pure layout/index fact that holds unconditionally):

* `inv1`   INV-1: the initial `σ2` (`sigma2Init`) is zero on the `κ2` pads (`i < κ2`) and on every
           mask cell / tail cell (`κ2 + 4 ≤ i`); only the four aux cells `κ2 + 0..3` are non-zero;
* `inv4`   INV-4: every switch kernel (`switchKernel`, the LAY-DP image `placeNext` with ZERO fresh
           pads) is zero on the pad block `padPos l' j`, for every code family, level pair,
           running kernel, query tuple and coefficients;
* `inv4σ1` INV-4 at level 0: `σ1` (`placeLevel0` of `sigma1Msg` with ZERO pads) is zero on `W1`'s
           pads, for every constraint system, public front data and level shape;
* `I02.order` INV-3 as index facts — reused verbatim from the integrated I02 closure
           (`Zook.Char2.Capstone.I02.order_all`).

Both INV-4 facts are instances of the frozen interface lemma `layoutCol_padPos` (the pad block of a
LAY-DP column holds exactly the pads), applied to the constant-zero pad function.
-/

open Zook.Char2.Bsm2

namespace Zook.Char2.Capstone.S00

open G06R2

variable {F : Type} [Field F] {p q : ℕ}

/-- S00.1 INV-1: the initial `σ2` vanishes on the `W2` pads (`i < κ2`) and on every mask/tail cell
(`κ2 + 4 ≤ i`). -/
theorem inv1_holds : G06R2.S00.inv1 (F := F) (p := p) (q := q) := by
  intro sh pub i hi
  unfold sigma2Init
  have h0 : i.val ≠ sh.aux.κ2 := by omega
  have h1 : i.val ≠ sh.aux.κ2 + 1 := by omega
  have h2 : i.val ≠ sh.aux.κ2 + 2 := by omega
  have h3 : i.val ≠ sh.aux.κ2 + 3 := by omega
  simp only [h0, h1, h2, h3, ite_false]

/-- the pad block of `placeNext` holds exactly the supplied pads -/
theorem placeNext_padPos (prev l : LevelShape) (v : Fin prev.K → F) (pads : Fin l.m → Fin l.κ → F)
    (c : Fin l.m) (j : Fin l.κ) : placeNext prev l v pads c (padPos l j) = pads c j :=
  layoutCol_padPos l _ _ (pads c) c j

omit [Field F] in
/-- the pad block of `placeLevel0` holds exactly the supplied pads -/
theorem placeLevel0_padPos (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F)
    (c : Fin l0.m) (j : Fin l0.κ) : placeLevel0 l0 msg1 pads c (padPos l0 j) = pads c j :=
  layoutCol_padPos l0 _ _ (pads c) c j

/-- S00.2 INV-4: every switch kernel is zero on the fresh pads of the next level. -/
theorem inv4_holds : G06R2.S00.inv4 (F := F) := by
  intro b l l' k' t Q ζ c j
  unfold switchKernel
  exact placeNext_padPos l l' _ (fun _ _ => 0) c j

/-- S00.3 INV-4 at level 0: `σ1` is zero on `W1`'s pads. -/
theorem inv4σ1_holds : G06R2.S00.inv4σ1 (F := F) (p := p) (q := q) := by
  intro cs pub l0 c j
  unfold sigma1
  exact placeLevel0_padPos l0 _ (fun _ _ => 0) c j

/-- **S00 target** (frozen, Targets rev 6): INV-1 ∧ INV-4 ∧ INV-4(σ1) ∧ I02.order, for EVERY
shape `sh` (no admissibility premise). -/
theorem target (sh : Shape) : G06R2.S00.Target (F := F) (p := p) (q := q) sh :=
  ⟨inv1_holds, inv4_holds, inv4σ1_holds, Zook.Char2.Capstone.I02.order_all (ell p q) sh⟩

end Zook.Char2.Capstone.S00
