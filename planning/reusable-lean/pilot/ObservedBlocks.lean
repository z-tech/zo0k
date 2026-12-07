import IOPKnowledge.JointLaw

/-! Exact privacy for observations of successive, independently sampled finite coin blocks.
The hypotheses describe the map for the next block at a fixed private prefix.
The resulting law covers arbitrary tests of the whole sequence of observations. -/
namespace ObservedBlocks
open LinearCodes LinearCodes.Uniform IOPKnowledge.JointLaw

/-- The image of a uniform seed is uniform for every event on the observation. -/
def UniformImage {C O : Type*} [Fintype C] [Fintype O] (observe : C → O) : Prop :=
  ∀ e : O → Prop, seedProb (fun c => e (observe c)) = seedProb e

/-- A fresh block may use a different transformation for every realization of the previous
private coins. Equal fiber laws suffice to append its observation to the previous output. -/
theorem append {C O A B : Type*} [Fintype C] [Fintype O] [Fintype A] [Fintype B]
    (prev : C → O) (step : C → A → B)
    (hp : UniformImage prev) (hs : ∀ c, UniformImage (step c)) :
    UniformImage (fun ca : C × A => (prev ca.1, step ca.1 ca.2)) := by
  intro event
  calc
    _ = seedProb (fun ac : A × C => event (prev ac.2, step ac.2 ac.1)) :=
      seedProb_comp_bijective (Equiv.prodComm C A) (Equiv.prodComm C A).bijective _
    _ = seedProb (fun cb : C × B => event (prev cb.1, cb.2)) :=
      seedProb_joint_of_fiber step (fun _ b => b) hs (fun c b => event (prev c, b))
    _ = seedProb (fun bo : B × O => event (bo.2, bo.1)) :=
      seedProb_joint_of_fiber (fun _ c => prev c) (fun _ o => o) (fun _ => hp)
        (fun b o => event (o, b))
    _ = seedProb event :=
      seedProb_comp_bijective (Equiv.prodComm B O) (Equiv.prodComm B O).bijective event

/-- In particular, the next observation can be a surjective additive restriction plus a shift.
Both the map and the shift may depend on the private prefix. -/
theorem appendMask {C O A B : Type*} [Fintype C] [Fintype O]
    [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (prev : C → O) (hp : UniformImage prev)
    (pad : C → A →+ B) (onto : ∀ c, Function.Surjective (pad c)) (shift : C → B) :
    UniformImage (fun ca : C × A => (prev ca.1, pad ca.1 ca.2 + shift ca.1)) :=
  append prev _ hp (fun c => seedProb_comp_masked_surjective (pad c) (onto c) (shift c))

/-- Heterogeneous tuples of coin or observation blocks in schedule order. -/
def Blocks (T : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Blocks T n × T n

instance blocksFinite (T : ℕ → Type) [∀ i, Fintype (T i)] : ∀ n, Fintype (Blocks T n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := blocksFinite T n
    inferInstanceAs (Fintype (Blocks T n × T n))

def run {C O : ℕ → Type} (observe : (i : ℕ) → Blocks C i → C i → O i) :
    (n : ℕ) → Blocks C n → Blocks O n
  | 0, _ => ()
  | n + 1, ca => (run observe n ca.1, observe n ca.1 ca.2)

/-- Every finite sequence of prefix-dependent observations has the joint uniform law
when each fresh block has the uniform law conditional on its private prefix. -/
theorem run_uniform {C O : ℕ → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (O i)]
    (observe : (i : ℕ) → Blocks C i → C i → O i)
    (localLaw : ∀ i p, UniformImage (observe i p)) :
    ∀ n, UniformImage (run observe n)
  | 0 => fun _ => rfl
  | n + 1 => append (run observe n) (observe n) (run_uniform observe localLaw n) (localLaw n)

section Example
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The verifier sees the first prefix coordinate. Its hidden companion selects which of
two fresh pads to disclose. The row is offset by a private value, and its two reads must agree.
The simulator samples a single row value and replays it twice. -/
theorem repeatedRow (select : G → Bool) (shift : G × G → G) (test : G × G × G → Prop) :
    seedProb (fun s : (G × G) × (G × G) =>
      let row := (if select s.1.2 then s.2.1 else s.2.2) + shift s.1
      test (s.1.1, row, row)) =
      seedProb (fun sim : G × G => test (sim.1, sim.2, sim.2)) := by
  let pad (p : G × G) : (G × G) →+ G :=
    if select p.2 then AddMonoidHom.fst G G else AddMonoidHom.snd G G
  have onto (p : G × G) : Function.Surjective (pad p) := by
    intro v
    exact ⟨(v, v), by simp [pad]; split <;> rfl⟩
  have hprev : UniformImage (Prod.fst : G × G → G) := fun e =>
    seedProb_comp_surjective_addHom (AddMonoidHom.fst G G) (fun v => ⟨(v, v), rfl⟩) e
  have law := appendMask Prod.fst hprev pad onto shift (fun z => test (z.1, z.2, z.2))
  have pad_apply (p a : G × G) : pad p a = (if select p.2 then a.1 else a.2) := by
    cases h : select p.2 <;> simp [pad, h]
  simpa only [pad_apply] using law
end Example

#print axioms run_uniform
#print axioms appendMask
#print axioms repeatedRow
end ObservedBlocks
