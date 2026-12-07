import ObservedBlocks
import Zook.Char2.Capstone.Work.C08

namespace ZookRowAdapter
open ObservedBlocks LinearCodes.Sampling IOPContract Zook.Char2.Bsm2 Zook.Char2.Capstone

theorem observedReadStep {X P V C O : Type} [DecidableEq X] [AddGroup P] [AddGroup V]
    [Fintype P] [Fintype V] [Fintype C] [Fintype O] (prev : C → O) (hp : UniformImage prev)
    (row : X → P →+ V) {budget t : ℕ} (h : DistinctSurjective row budget) (Q : Fin t → X)
    (hq : (Finset.univ.image Q).card ≤ budget) (src : C → X → V) :
    UniformImage (fun s : C × P => (prev s.1, fun x : ↥(Finset.univ.image Q) =>
      row x.val s.2 + src s.1 x.val)) :=
  appendMask prev hp (fun _ => sample row Q) (fun _ => sample_surjective row h Q hq)
    (fun c x => src c x.val)

variable {F : Type} [Field F] [Fintype F]

/-- The same level can now be used as a single block after an arbitrary proven private prefix. -/
theorem prefixLevel {C O : Type} [Fintype C] [Fintype O] (prev : C → O) (hp : UniformImage prev)
    (b : CodeFam F) (l : LevelShape) (h : (levelCode b l).PAD) {t : ℕ} (Q : QueryTuple t l.n)
    (hq : (Finset.univ.image Q).card ≤ l.κ) (src : C → Fin l.n → Fin l.m → F) :
    UniformImage (fun s : C × (Fin l.m → Fin l.κ → F) => (prev s.1,
      fun x : ↥(Finset.univ.image Q) => C08.levelRow b l x.val s.2 + src s.1 x.val)) :=
  observedReadStep prev hp (C08.levelRow b l) (C08.levelRow_surjective b l h) Q hq src

theorem prefixAux {C O : Type} [Fintype C] [Fintype O] (prev : C → O) (hp : UniformImage prev)
    (b : CodeFam F) (sh : Shape) (h : (auxCode b sh).PAD) {t : ℕ} (Q : QueryTuple t sh.aux.n2)
    (hq : (Finset.univ.image Q).card ≤ sh.aux.κ2) (src : C → Fin sh.aux.n2 → F) :
    UniformImage (fun s : C × (Fin sh.aux.κ2 → F) => (prev s.1,
      fun x : ↥(Finset.univ.image Q) => C08.auxRow b sh x.val s.2 + src s.1 x.val)) :=
  observedReadStep prev hp (C08.auxRow b sh) (C08.auxRow_surjective b sh h) Q hq src

#print axioms prefixLevel
#print axioms prefixAux
end ZookRowAdapter
