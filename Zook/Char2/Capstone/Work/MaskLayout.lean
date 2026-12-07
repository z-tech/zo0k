import Zook.Char2.Capstone.Work.M04
import Zook.Char2.Capstone.Work.C08
import IOPKnowledge.TriangularObservation
import Mathlib.Tactic.DeriveFintype

open IOPContract Zook.Char2.Bsm2 G06R2
namespace Zook.Char2.Capstone.MaskLayout

inductive Coordinate (n : ℕ)
  | front | gadget | pad (s : Fin n) | mask (s : Fin n) | aux | ga | g2
  deriving DecidableEq, Fintype

def rank {n : ℕ} : Coordinate n → ℕ
  | .front => 0
  | .gadget => 1
  | .pad s => 2 + 2 * s.val
  | .mask s => 3 + 2 * s.val
  | .aux => 2 + 2 * n
  | .ga => 3 + 2 * n
  | .g2 => 4 + 2 * n

abbrev Tuple {n : ℕ} (T : Coordinate n → Type) :=
  T .front × T .gadget × ((s : Fin n) → T (.pad s)) × ((s : Fin n) → T (.mask s)) ×
    T .aux × T .ga × T .g2

def layout {n : ℕ} (T : Coordinate n → Type) : Tuple T ≃ ((i : Coordinate n) → T i) where
  toFun t
    | .front => t.1
    | .gadget => t.2.1
    | .pad s => t.2.2.1 s
    | .mask s => t.2.2.2.1 s
    | .aux => t.2.2.2.2.1
    | .ga => t.2.2.2.2.2.1
    | .g2 => t.2.2.2.2.2.2
  invFun f := (f .front, f .gadget, fun s => f (.pad s), fun s => f (.mask s), f .aux, f .ga, f .g2)
  left_inv _ := rfl
  right_inv f := funext fun i => by cases i <;> rfl

variable (F : Type) (ℓ : ℕ) (sh : Shape)

/-- The observation coordinates are shared by the simulator and the real transcript.
The real source has one independent pad coefficient per pad position. -/
def Space (pads : Bool) : Coordinate sh.levels.length → Type
  | .front => Fin (3 * ℓ + 1) → F
  | .gadget => F × F
  | .pad s => if pads then Fin (sh.levels.get s).m → Fin (sh.levels.get s).κ → F
              else Fin (sh.levels.get s).t → Fin (sh.levels.get s).m → F
  | .mask s => F × (Fin (sh.levels.get s).μ → FoldMsg F)
  | .aux => if pads then Fin sh.aux.κ2 → F else Fin sh.aux.t2 → F
  | .ga => Fin sh.NS → F
  | .g2 => Fin sh.K2 → F

instance [Field F] (pads : Bool) (i : Coordinate sh.levels.length) : AddCommGroup (Space F ℓ sh pads i) := by
  cases i <;> cases pads <;> dsimp [Space] <;> infer_instance
instance [Fintype F] (pads : Bool) (i : Coordinate sh.levels.length) : Fintype (Space F ℓ sh pads i) := by
  cases i <;> cases pads <;> dsimp [Space] <;> infer_instance

variable {F ℓ sh} [Field F] [Fintype F] [DecidableEq F] {p q : ℕ}

private noncomputable def frontEquiv (ℓ : ℕ) : (Fin (3*ℓ+1) → F) ≃ (Fin (3*ℓ+1) → F) :=
  Equiv.ofBijective _ (M04.frontObsVec_injective ℓ).bijective_of_finite

noncomputable def coins :
    Coins F p q sh ≃ ((i : Coordinate sh.levels.length) → Space F (ell p q) sh true i) :=
  (Equiv.prodCongr (frontEquiv _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
      (Equiv.piCongrRight fun s : Fin sh.levels.length => M01.stageObsEquiv (F := F) (sh.levels.get s).μ)
      (Equiv.refl _))))).trans (layout (Space F (ell p q) sh true))

def sim : SimCoins F ℓ sh ≃ ((i : Coordinate sh.levels.length) → Space F ℓ sh false i) := layout (Space F ℓ sh false)

def diagonal (b : CodeFam F) (ρ : Chals F p q sh) (i : Coordinate sh.levels.length) :
    Space F (ell p q) sh true i →+ Space F (ell p q) sh false i :=
  match i with
  | .pad s => AddMonoidHom.pi fun j => C08.levelRow b (sh.levels.get s) (M02.qOf ρ s j)
  | .aux => AddMonoidHom.pi fun j => C08.auxRow b sh (M02.s2Of ρ j)
  | .front | .gadget | .mask _ | .ga | .g2 => AddMonoidHom.id _

def project (ρ : Chals F p q sh) (i : Coordinate sh.levels.length) :
    Space F (ell p q) sh false i →+ Space F (ell p q) sh false i :=
  match i with
  | .pad s => AddMonoidHom.pi fun j => Pi.evalAddMonoidHom _ (M02.firstOcc (M02.qv ρ s) j)
  | .aux => AddMonoidHom.pi fun j => Pi.evalAddMonoidHom _ (M02.firstOcc (M02.s2v ρ) j)
  | .front | .gadget | .mask _ | .ga | .g2 => AddMonoidHom.id _

theorem images (b : CodeFam F) (ρ : Chals F p q sh) (pads : PADHyps b sh)
    (hq : ∀ s, (Finset.univ.image (M02.qOf ρ s)).card ≤ (sh.levels.get s).κ)
    (hs : (Finset.univ.image (M02.s2Of ρ)).card ≤ sh.aux.κ2) (i : Coordinate sh.levels.length) :
    (diagonal b ρ i).range = (project ρ i).range := by
  cases i with
  | pad s =>
    exact LinearCodes.Sampling.range_reads _ (C08.levelRow_surjective b _ (pads.1 _ (List.get_mem _ _)))
      _ (hq s) _ (fun j => Fin.ext (M02.firstOcc_spec (M02.qv ρ s) j))
      (fun _ _ e => M02.firstOcc_congr _ (congrArg Fin.val e))
  | aux =>
    exact LinearCodes.Sampling.range_reads _ (C08.auxRow_surjective b _ pads.2)
      _ hs _ (fun j => Fin.ext (M02.firstOcc_spec (M02.s2v ρ) j))
      (fun _ _ e => M02.firstOcc_congr _ (congrArg Fin.val e))
  | _ => rfl

private abbrev Earlier (i : Coordinate sh.levels.length) (c d : Coins F p q sh) :=
  ∀ j, rank j < rank i → coins c j = coins d j

theorem beforePad {i : Coordinate sh.levels.length} {c d : Coins F p q sh} (prev : Earlier i c d)
    {s : ℕ} (bound : 2 + 2*s ≤ rank i) : G06R2.M04.AgreeBeforePad s c d :=
  ⟨(frontEquiv _).injective (prev .front (by change 0 < rank i; omega)),
    prev .gadget (by change 1 < rank i; omega),
    fun j hj => prev (.pad j) (by change 2 + 2 * j.val < rank i; omega),
    fun j hj => (M01.stageObsEquiv _).injective (prev (.mask j) (by change 3 + 2 * j.val < rank i; omega))⟩

theorem beforeAux {i : Coordinate sh.levels.length} {c d : Coins F p q sh} (prev : Earlier i c d)
    (bound : 2 + 2*sh.levels.length ≤ rank i) : G06R2.M05.AgreeBeforeP2 c d :=
  let ⟨hf, hg, hp, hm⟩ := beforePad prev bound
  ⟨hf, hg, funext fun j => hp j j.isLt, funext fun j => hm j j.isLt⟩

end Zook.Char2.Capstone.MaskLayout
