import Bizook.Capstone.Work.F07

/-! F07 frozen-type check: hand-written exact statements closed by the delivered theorems.
Empty output = success. -/

open IOPContract Bizook.Capstone Bizook.Capstone.R1CSBridge Bizook.Capstone.R1CSIndex
  Bizook.Capstone.R1CSExamples Bizook.Capstone.F07

/-! ## 1. Target layer -/

example : CharP Field128 2 := field128_charP
example : 2 < Fintype.card Field128 := field128_two_lt_card
example (p q : ℕ) : ConstraintSystem p q = Generic.ConstraintSystem Field128 p q :=
  constraintSystem_eq_generic p q
example {p q : ℕ} (cs : ConstraintSystem p q) : Candidate cs = Generic.Candidate Field128 cs :=
  candidate_eq_generic cs
example {p q : ℕ} {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.capstoneFor m = Generic.Targets.capstoneFor (F := Field128) m :=
  capstoneFor_eq_generic m
example {p q : ℕ} {cs : ConstraintSystem p q} (m : Candidate cs) :
    Targets.knowledgeFor m = Generic.Targets.knowledgeFor (F := Field128) m :=
  knowledgeFor_eq_generic m

/-! ## 2. Generic relation bridges (hypotheses: `[Field F]` only) -/

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q)
    (x : R1CS.Statement F (squareSize p q)) (wit : R1CS.Witness F (squareSize p q)) :
    R1CS.relation F (squareSize p q) x (toArkMatrices cs) wit ↔
      cs.Sat (ofArkStatement x) (ofArkWitness wit) :=
  generic_relation_iff cs x wit

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (squareSize p q))
    (h : R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) wit) :
    cs.Sat v (ofArkWitness wit) :=
  generic_sat_of_relation cs v wit h

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (w : Fin q → F) (h : cs.Sat v w) :
    R1CS.relation F (squareSize p q) (toArkStatement v) (toArkMatrices cs) (toArkWitness w) :=
  generic_relation_of_sat cs v w h

example {F : Type} [Field F] {p q : ℕ} (sz : R1CS.Size) (hm : p + q ≤ sz.m)
    (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F sz) :
    R1CS.relation F sz (padStatement p q sz v) (padMatrices sz cs) wit ↔
      cs.Sat v (unpadWitness p q sz hw wit) :=
  generic_padded_relation_iff sz hm hx hw cs v wit

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) :=
  generic_pow2_relation_iff cs v wit

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ ∀ b, cubeResidual cs v wit b = 0 :=
  generic_sat_iff_cubeResidual cs v wit

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q) (v : Fin p → F)
    (wit : R1CS.Witness F (pow2Size p q)) :
    cs.Sat v (pow2Unpad wit) ↔ residualMLE cs v wit = 0 :=
  generic_sat_iff_residualMLE_eq_zero cs v wit

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F (p + 1) q)
    (v : Fin p → F) (w : Fin q → F) :
    cs.Sat (withOne v) w ↔ (AffineR1CS.ofR1CS cs).Sat v w :=
  generic_sat_withOne_iff cs v w

example {F : Type} [Field F] {p q : ℕ} (cs : Generic.ConstraintSystem F p q) (v : Fin p → F) :
    (∃ w, cs.Sat v w) ↔
      ∃ wit, R1CS.relation F (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit :=
  generic_pow2_language_iff cs v

-- The concrete GF128 statements are closed by the generic theorems at `Field128`.
example {p q : ℕ} (cs : ConstraintSystem p q) (v : Fin p → Field128)
    (wit : R1CS.Witness Field128 (pow2Size p q)) :
    R1CS.relation Field128 (pow2Size p q) (pow2Statement v) (pow2Matrices cs) wit ↔
      cs.Sat v (pow2Unpad wit) :=
  generic_pow2_relation_iff cs v wit
example : @R1CSBridge.capstone_relation_iff = @generic_relation_iff Field128 _ :=
  capstone_relation_iff_eq_generic
example : @R1CSIndex.capstone_sat_withOne_iff = @generic_sat_withOne_iff Field128 _ :=
  capstone_sat_withOne_iff_eq_generic

/-! ## 3. Field-size facts and F05 lifts -/

example (F : Type) [Field F] [Fintype F] :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1) ↔ 2 < Fintype.card F :=
  exists_non_bit_iff_two_lt_card F
example (F : Type) [Field F] [Fintype F] [CharP F 2] :
    ∃ n : ℕ, 0 < n ∧ Fintype.card F = 2 ^ n :=
  charTwo_card_eq_two_pow F
example (F : Type) [Field F] [Fintype F] [CharP F 2] :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1) ↔ ∃ n : ℕ, 1 < n ∧ Fintype.card F = 2 ^ n :=
  charTwo_exists_non_bit_iff F
example : ¬ ∃ g : ZMod 2, g ≠ 0 ∧ g ≠ 1 := zmod_two_no_non_bit
example : ¬ ∃ g : ZMod 2, g ≠ 0 ∧ g ≠ 1 ∧
    (exSys (ZMod 2)).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] :=
  zmod_two_rejects_nonboolean

example (F : Type) [Field F] :
    (∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ (exSys F).Sat (withOne (fun _ : Fin 1 => g)) ![0, g]) ↔
      ∃ g : F, g ≠ 0 ∧ g ≠ 1 :=
  accepts_nonboolean_witness_iff F
example (F : Type) [Field F] [Fintype F] (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ (exSys F).Sat (withOne (fun _ : Fin 1 => g)) ![0, g] :=
  generic_target_accepts_nonboolean_witness F hcard
example (F : Type) [Field F] [Fintype F] (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧
      R1CS.relation F (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => g))) (toArkMatrices (exSys F))
        (toArkWitness ![0, g]) :=
  generic_ark_relation_accepts_nonboolean_witness F hcard
example (F : Type) [Field F] [Fintype F] (hcard : 2 < Fintype.card F) :
    ∃ g : F, g ≠ 0 ∧ g ≠ 1 ∧ ∀ wit : R1CS.Witness F (pow2Size 2 2),
      pow2Unpad wit = ![0, g] →
      R1CS.relation F (pow2Size 2 2) (pow2Statement (withOne (fun _ : Fin 1 => g)))
        (pow2Matrices (exSys F)) wit :=
  generic_pow2_relation_accepts_nonboolean_witness F hcard
example (F : Type) [Field F] (x x' : F) (hne : x' ≠ x) :
    (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![0, x] ∧
    ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x')) ![0, x] :=
  generic_target_public_binding F x x' hne
example (F : Type) [Field F] (x x' : F) (hne : x' ≠ x) :
    ¬ R1CS.relation F (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => x'))) (toArkMatrices (exSys F))
        (toArkWitness ![0, x]) :=
  generic_ark_public_binding F x x' hne
example (F : Type) [Field F] (x : F) (hx : x ≠ 0) :
    (exSys F).Sat ![0, x] ![0, 0] ∧
      ¬ (exSys F).Sat (withOne (fun _ : Fin 1 => x)) ![0, 0] :=
  generic_target_unpinned_accepts_wrong F x hx

-- F05's GF128 statements are closed by the generic lifts.
example : ∃ g : Field128, g ≠ 0 ∧ g ≠ 1 ∧
    exTarget.Sat (withOne (fun _ : Fin 1 => g)) ![0, g] :=
  generic_target_accepts_nonboolean_witness Field128 field128_two_lt_card
example (x x' : Field128) (hne : x' ≠ x) :
    ¬ R1CS.relation Field128 (squareSize 2 2)
        (toArkStatement (withOne (fun _ : Fin 1 => x'))) (toArkMatrices exTarget)
        (toArkWitness ![0, x]) :=
  generic_ark_public_binding Field128 x x' hne

/-! ## 4. Transport -/

example {Ω : Type} [Fintype Ω] {e e' c : Ω → Bool}
    (h : ∀ ω, e ω = true → c ω = true → e' ω = true) : condProb e c ≤ condProb e' c :=
  condProb_mono h

example {Stmt Wit Stmt' Wit' Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
    [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit')
    {R : Stmt → Wit → Prop} {R' : Stmt' → Wit' → Prop}
    (hR : ∀ x w, R x w → R' (s x) (enc w)) (h : π.Complete R') :
    (pullbackIOP π s enc).Complete R :=
  complete_pullback π s enc hR h

example {Stmt Wit Stmt' Wit' Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
    [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit')
    (dec : Wit' → Wit) {R : Stmt → Wit → Prop} {R' : Stmt' → Wit' → Prop}
    [∀ x w, Decidable (R x w)] [∀ x w, Decidable (R' x w)] {κ : ℕ → Stmt' → ℚ}
    (hdec : ∀ x w', R' (s x) w' → R x (dec w')) (h : π.KnowledgeSound R' κ) :
    (pullbackIOP π s enc).KnowledgeSound R (fun n x => κ n (s x)) :=
  knowledgeSound_pullback π s enc dec hdec h

example {Stmt Wit Stmt' Wit' Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
    [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit')
    {R : Stmt → Wit → Prop} {R' : Stmt' → Wit' → Prop} {ζ : Stmt' → ℚ}
    (hR : ∀ x w, R x w → R' (s x) (enc w)) (h : π.ZeroKnowledge R' ζ) :
    (pullbackIOP π s enc).ZeroKnowledge R (fun x => ζ (s x)) :=
  zeroKnowledge_pullback π s enc hR h

example {Stmt Wit Stmt' Wit' Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
    (π : IOP Stmt' Wit' Sym len Rand Coins) (s : Stmt → Stmt') (enc : Wit → Wit')
    {qb : ℕ → Stmt' → ℕ} (h : π.QueryComplexity qb) :
    (pullbackIOP π s enc).QueryComplexity (fun j x => qb j (s x)) :=
  queryComplexity_pullback π s enc h

example {F Stmt Wit Stmt' Wit' : Type} {R' : Stmt' → Wit' → Prop}
    (m : ProofTargets.Model F Stmt' Wit' R') (R : Stmt → Wit → Prop) (s : Stmt → Stmt')
    (enc : Wit → Wit') (dec : Wit' → Wit) (hR : ∀ x w, R x w → R' (s x) (enc w))
    (hdec : ∀ x w', R' (s x) w' → R x (dec w')) (h : m.Capstone) :
    (pullbackModel m R s enc).Capstone :=
  capstone_pullbackModel m R s enc dec hR hdec h

/-! ## 5. Candidate adapters -/

example {F : Type} [Field F] [CharP F 2] {p q : ℕ} (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (Fin p → F) (R1CS.Witness F (pow2Size p q)) (pow2Rel cs))
    (h : m.Capstone) : Generic.Targets.capstoneFor (candidateOfPow2 cs m) :=
  capstoneFor_candidateOfPow2 cs m h

example {F : Type} [Field F] [CharP F 2] {p q : ℕ} (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (Fin p → F) (R1CS.Witness F (pow2Size p q)) (pow2Rel cs))
    (h : m.KnowledgeSoundness) : Generic.Targets.knowledgeFor (candidateOfPow2 cs m) :=
  knowledgeFor_candidateOfPow2 cs m h

example {F : Type} [Field F] [CharP F 2] {p q : ℕ} (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (Fin p → F) (R1CS.Witness F (pow2Size p q)) (pow2Rel cs)) :
    (candidateOfPow2 cs m).bounds.knowledgeError = m.bounds.knowledgeError :=
  candidateOfPow2_knowledgeError cs m

example {F : Type} [Field F] [CharP F 2] {p q : ℕ} (sz : R1CS.Size) (hm : p + q ≤ sz.m)
    (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (R1CS.Statement F sz) (R1CS.Witness F sz) (paddedRel sz cs))
    (h : m.Capstone) : Generic.Targets.capstoneFor (candidateOfPadded sz cs m) :=
  capstoneFor_candidateOfPadded sz hm hx hw cs m h

example {F : Type} [Field F] [CharP F 2] {p q : ℕ} (cs : Generic.ConstraintSystem F p q)
    (m : ProofTargets.Model F (R1CS.Statement F (squareSize p q))
      (R1CS.Witness F (squareSize p q)) (squareRel cs))
    (h : m.Capstone) : Generic.Targets.capstoneFor (candidateOfSquare cs m) :=
  capstoneFor_candidateOfSquare cs m h

example {p q : ℕ} (cs : ConstraintSystem p q)
    (m : ProofTargets.Model Field128 (Fin p → Field128) (R1CS.Witness Field128 (pow2Size p q))
      (pow2Rel cs)) (h : m.Capstone) :
    Targets.capstoneFor (candidateOfPow2 cs m) :=
  capstone_capstoneFor_candidateOfPow2 cs m h

-- The concrete corollary is literally the generic adapter at `Field128`.
example {p q : ℕ} (cs : ConstraintSystem p q)
    (m : ProofTargets.Model Field128 (Fin p → Field128) (R1CS.Witness Field128 (pow2Size p q))
      (pow2Rel cs)) (h : m.Capstone) :
    Targets.capstoneFor (candidateOfPow2 cs m) :=
  capstoneFor_candidateOfPow2 (F := Field128) cs m h

example {F : Type} [Field F] [CharP F 2] {p q : ℕ} (S : AffineR1CS F (Fin (p + 1) ⊕ Fin q) p q)
    (m : Generic.Candidate F S.toR1CS) (h : Generic.Targets.capstoneFor m) :
    (affineModelOfCandidate S m).Capstone :=
  capstone_affineModelOfCandidate S m h
