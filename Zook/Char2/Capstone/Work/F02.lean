import IOPKnowledge.Encoding
import ArkLib.ProofSystem.ConstraintSystem.R1CS
import Zook.Char2.Capstone.Targets

/-!
# F02: bridge between square (Review) and rectangular (ArkLib) R1CS

`Zook.R1CS.Sat` (Review/R1CS.lean, the capstone relation) uses three square matrices indexed by
`Fin p ⊕ Fin q` (public ⊕ private) and the assignment `Sum.elim v w`. ArkLib's `R1CS.relation`
(ArkLib 51a35e41, `ProofSystem/ConstraintSystem/R1CS.lean`) uses rectangular
`Fin sz.m × Fin sz.n` matrices, a statement `Fin sz.n_x → R`, a witness `Fin sz.n_w → R`, and
the assignment `𝕫 stmt wit = Fin.append stmt wit ∘ Fin.cast _`.

Layout chosen here (`squareSize p q = {m := p + q, n := p + q, n_w := q}`):
* rows and columns are reindexed by `finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)`, so
  `Sum.inl i ↦ i` and `Sum.inr j ↦ p + j` (public block first, then private, the same order
  as ArkLib's `𝕫`);
* the statement is `v` transported along the propositional equality `(squareSize p q).n_x = p`
  (`p + q - q = p` is NOT definitional; no definitional equality is claimed);
* the witness type `Fin (squareSize p q).n_w → R` reduces to `Fin q → R`, so the witness maps
  are identities, stated as named functions with inverse lemmas.

Main results:
* `relation_iff_sat`: for EVERY ArkLib statement `x` and EVERY ArkLib witness `wit`,
  the ArkLib relation on `toArkMatrices cs` holds iff
  `cs.Sat (ofArkStatement x) (ofArkWitness wit)`.
  Since the statement map is an `Equiv`, this is exact public-input binding.
* Padded version reusing ArkLib's `relation_embed_iff`, `pullbackWitness_embedWitness`,
  `embed_preserves_relation` for any larger ArkLib size: `padded_relation_iff` (arbitrary target
  witness, no honest-padding assumption), `unpadWitness_padWitness`, `unpadStatement_padStatement`.

All layouts are packaged by ONE contract, `RelEncoding` (statement map, witness encode/decode, exact
decoding law for every enlarged witness, injective statement map). The honest direction, the
extraction direction and the language-level equivalence are proved once from it
(`RelEncoding.of_rel`, `.dec_rel`, `.exists_iff`); `squareEncoding` and `paddedEncoding` here, and
`pow2Encoding` and `affineEncoding` in F03, are its instances.

Neither relation carries an implicit constant-one coordinate; affine constants must be encoded by
a public coordinate pinned to `1` (F03), and this bridge maps it unchanged.
-/

namespace Zook.Char2.Capstone.R1CSBridge

open Matrix

/-! ## The relation-encoding contract -/

abbrev RelEncoding {S W S' W' : Type} (R : S → W → Prop) (R' : S' → W' → Prop) :=
  IOPContract.BindingEncoding R R'


/-! ## Generic facts about ArkLib's `𝕫` layout (any size, any coefficient type) -/

theorem z_castAdd {R : Type} (sz : R1CS.Size) (stmt : R1CS.Statement R sz)
    (wit : R1CS.Witness R sz) (j : Fin sz.n_x) :
    R1CS.𝕫 stmt wit (Fin.cast sz.n_eq_n_x_add_n_w.symm (Fin.castAdd sz.n_w j)) = stmt j := by
  simp [R1CS.𝕫]

theorem z_natAdd {R : Type} (sz : R1CS.Size) (stmt : R1CS.Statement R sz)
    (wit : R1CS.Witness R sz) (j : Fin sz.n_w) :
    R1CS.𝕫 stmt wit (Fin.cast sz.n_eq_n_x_add_n_w.symm (Fin.natAdd sz.n_x j)) = wit j := by
  simp [R1CS.𝕫]

/-! ## The ArkLib size of a square instance -/

/-- ArkLib size for a square instance with `p` public and `q` private variables:
`p + q` rows, `p + q` columns, `q` witness columns. -/
abbrev squareSize (p q : ℕ) : R1CS.Size where
  m := p + q
  n := p + q
  n_w := q

theorem squareSize_n_x (p q : ℕ) : (squareSize p q).n_x = p := by
  simp [R1CS.Size.n_x]

/-! ## Statement and witness maps -/

section Maps

variable {R : Type} {p q : ℕ}

/-- Public input `v` as an ArkLib statement (transport along `p = p + q - q`). -/
def toArkStatement (v : Fin p → R) : R1CS.Statement R (squareSize p q) :=
  fun j => v (Fin.cast (squareSize_n_x p q) j)

/-- ArkLib statement back to the original public input. -/
def ofArkStatement (x : R1CS.Statement R (squareSize p q)) : Fin p → R :=
  fun i => x (Fin.cast (squareSize_n_x p q).symm i)

@[simp] theorem ofArkStatement_toArkStatement (v : Fin p → R) :
    ofArkStatement (q := q) (toArkStatement v) = v := rfl

@[simp] theorem toArkStatement_ofArkStatement (x : R1CS.Statement R (squareSize p q)) :
    toArkStatement (ofArkStatement x) = x := rfl

/-- The statement correspondence is a bijection: public inputs are bound exactly. -/
def statementEquiv (R : Type) (p q : ℕ) :
    (Fin p → R) ≃ R1CS.Statement R (squareSize p q) where
  toFun := toArkStatement
  invFun := ofArkStatement
  left_inv := ofArkStatement_toArkStatement
  right_inv := toArkStatement_ofArkStatement

/-- Private witness as an ArkLib witness (the types agree after unfolding `squareSize`). -/
def toArkWitness (w : Fin q → R) : R1CS.Witness R (squareSize p q) := w

/-- ArkLib witness back to an original private witness; defined on ALL ArkLib witnesses. -/
def ofArkWitness (wit : R1CS.Witness R (squareSize p q)) : Fin q → R := wit

@[simp] theorem ofArkWitness_toArkWitness (w : Fin q → R) :
    ofArkWitness (p := p) (toArkWitness w) = w := rfl

@[simp] theorem toArkWitness_ofArkWitness (wit : R1CS.Witness R (squareSize p q)) :
    toArkWitness (ofArkWitness wit) = wit := rfl

/-- ArkLib's assignment vector, read through `finSumFinEquiv`, is the original `Sum.elim v w`. -/
theorem z_toArk (v : Fin p → R) (w : Fin q → R) (j : Fin (p + q)) :
    R1CS.𝕫 (sz := squareSize p q) (toArkStatement v) (toArkWitness w) j =
      Sum.elim v w (finSumFinEquiv.symm j) := by
  induction j using Fin.addCases with
  | left i =>
    rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, show (Fin.castAdd q i : Fin (p + q)) =
      Fin.cast (squareSize p q).n_eq_n_x_add_n_w.symm
        (Fin.castAdd (squareSize p q).n_w (Fin.cast (squareSize_n_x p q).symm i)) from Fin.ext rfl]
    exact (z_castAdd (squareSize p q) _ _ _).trans (by simp [toArkStatement])
  | right i =>
    rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, show (Fin.natAdd p i : Fin (p + q)) =
      Fin.cast (squareSize p q).n_eq_n_x_add_n_w.symm
        (Fin.natAdd (squareSize p q).n_x (i : Fin (squareSize p q).n_w)) from Fin.ext (by simp)]
    exact z_natAdd (squareSize p q) _ _ _

theorem z_toArk_comp (v : Fin p → R) (w : Fin q → R) :
    R1CS.𝕫 (sz := squareSize p q) (toArkStatement v) (toArkWitness w) ∘ finSumFinEquiv =
      Sum.elim v w :=
  funext fun s => (z_toArk v w (finSumFinEquiv s)).trans (by simp)

end Maps

/-! ## Matrix map -/

section Matrices

variable {R : Type} {p q : ℕ}

/-- Select one of the three square matrices. -/
def selectMatrix (cs : Zook.R1CS R (Fin p) (Fin q)) : R1CS.MatrixIdx →
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R
  | .A => cs.A
  | .B => cs.B
  | .C => cs.C

/-- The square matrices, reindexed by `finSumFinEquiv` on rows and columns. -/
def toArkMatrices (cs : Zook.R1CS R (Fin p) (Fin q)) :
    ∀ idx, R1CS.OracleStatement R (squareSize p q) idx :=
  fun idx => (selectMatrix cs idx).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem toArkMatrices_mulVec [CommSemiring R] (cs : Zook.R1CS R (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (v : Fin p → R) (w : Fin q → R) :
    toArkMatrices cs idx *ᵥ R1CS.𝕫 (sz := squareSize p q) (toArkStatement v) (toArkWitness w) =
      (selectMatrix cs idx *ᵥ Sum.elim v w) ∘ finSumFinEquiv.symm := by
  simp only [toArkMatrices]
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, z_toArk_comp]

/-- `toArkMatrices_mulVec` for an arbitrary ArkLib statement and witness. -/
theorem toArkMatrices_mulVec' [CommSemiring R] (cs : Zook.R1CS R (Fin p) (Fin q))
    (idx : R1CS.MatrixIdx) (x : R1CS.Statement R (squareSize p q))
    (wit : R1CS.Witness R (squareSize p q)) :
    toArkMatrices cs idx *ᵥ R1CS.𝕫 x wit =
      (selectMatrix cs idx *ᵥ Sum.elim (ofArkStatement x) (ofArkWitness wit)) ∘
        finSumFinEquiv.symm := by
  simpa using toArkMatrices_mulVec cs idx (ofArkStatement x) (ofArkWitness wit)

end Matrices

/-! ## Satisfaction equivalence (general field) -/

section Relation

variable {F : Type} [Field F] {p q : ℕ}

/-- **Exact bridge.** For every ArkLib statement and every ArkLib witness, the rectangular
relation on the reindexed matrices holds iff the original square relation holds for the decoded
public input and witness. -/
theorem relation_iff_sat (cs : Zook.R1CS F (Fin p) (Fin q))
    (x : R1CS.Statement F (squareSize p q)) (wit : R1CS.Witness F (squareSize p q)) :
    R1CS.relation F (squareSize p q) x (toArkMatrices cs) wit ↔
      cs.Sat (ofArkStatement x) (ofArkWitness wit) := by
  show toArkMatrices cs .A *ᵥ R1CS.𝕫 x wit * (toArkMatrices cs .B *ᵥ R1CS.𝕫 x wit) =
      toArkMatrices cs .C *ᵥ R1CS.𝕫 x wit ↔ _
  rw [toArkMatrices_mulVec', toArkMatrices_mulVec', toArkMatrices_mulVec']
  exact ⟨fun h s => by simpa [Pi.mul_apply, selectMatrix] using congr_fun h (finSumFinEquiv s),
    fun h => funext fun j => by simpa [Pi.mul_apply, selectMatrix] using h (finSumFinEquiv.symm j)⟩

/-- The square layout as an instance of the contract (`stmt_inj` is the exact public binding
`statementEquiv`). -/
def squareEncoding (cs : Zook.R1CS F (Fin p) (Fin q)) :
    RelEncoding cs.Sat
      (fun x wit => R1CS.relation F (squareSize p q) x (toArkMatrices cs) wit) where
  stmt := toArkStatement
  enc := toArkWitness
  dec := ofArkWitness
  stmt_inj := (statementEquiv F p q).injective
  dec_enc _ := rfl
  iff _ _ := by rw [relation_iff_sat]; simp

end Relation

/-! ## Padding into a larger ArkLib instance (reuses ArkLib's embedding lemmas) -/

section Padded

variable {F : Type} [Field F]

theorem squareSize_n_x_le {p q : ℕ} {sz : R1CS.Size} (hx : p ≤ sz.n_x) :
    (squareSize p q).n_x ≤ sz.n_x :=
  (squareSize_n_x p q).trans_le hx

/-- Public input, encoded and zero-padded into the larger statement. -/
def padStatement (p q : ℕ) (sz : R1CS.Size) (v : Fin p → F) : R1CS.Statement F sz :=
  R1CS.embedStatement F (squareSize p q) sz (toArkStatement v)

/-- Matrices, encoded and zero-padded (extra rows and columns are zero). -/
def padMatrices {p q : ℕ} (sz : R1CS.Size) (cs : Zook.R1CS F (Fin p) (Fin q)) :
    ∀ idx, R1CS.OracleStatement F sz idx :=
  R1CS.embedMatrices F (squareSize p q) sz (toArkMatrices cs)

/-- Honest witness, encoded and zero-padded. -/
def padWitness (p q : ℕ) (sz : R1CS.Size) (w : Fin q → F) : R1CS.Witness F sz :=
  R1CS.embedWitness F (squareSize p q) sz (toArkWitness w)

/-- Original witness recovered from ANY witness of the larger instance (padding coordinates are
discarded, whatever their values). -/
def unpadWitness (p q : ℕ) (sz : R1CS.Size) (hw : q ≤ sz.n_w) (wit : R1CS.Witness F sz) :
    Fin q → F :=
  ofArkWitness (R1CS.pullbackWitness F (squareSize p q) sz hw wit)

/-- Original public input recovered from the larger statement. -/
def unpadStatement (p q : ℕ) (sz : R1CS.Size) (hx : p ≤ sz.n_x) (x : R1CS.Statement F sz) :
    Fin p → F :=
  ofArkStatement (q := q) (fun j => x (Fin.castLE (squareSize_n_x_le hx) j))

/-- **Padded bridge**, for every witness of the larger instance. -/
theorem padded_relation_iff {p q : ℕ} (sz : R1CS.Size) (hm : p + q ≤ sz.m)
    (hx : p ≤ sz.n_x) (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) (v : Fin p → F)
    (wit : R1CS.Witness F sz) :
    R1CS.relation F sz (padStatement p q sz v) (padMatrices sz cs) wit ↔
      cs.Sat v (unpadWitness p q sz hw wit) := by
  rw [padStatement, padMatrices,
    R1CS.relation_embed_iff F (squareSize p q) sz hm (squareSize_n_x_le hx) hw]
  exact (relation_iff_sat cs _ _).trans (by simp [unpadWitness])

/-- Pullback inverts honest padding (via ArkLib's `pullbackWitness_embedWitness`). -/
@[simp] theorem unpadWitness_padWitness {p q : ℕ} (sz : R1CS.Size) (hw : q ≤ sz.n_w)
    (w : Fin q → F) :
    unpadWitness p q sz hw (padWitness p q sz w) = w := by
  simp [unpadWitness, padWitness]

/-- Public-input preservation: the original public input is recovered from the padded
statement. -/
@[simp] theorem unpadStatement_padStatement {p q : ℕ} (sz : R1CS.Size) (hx : p ≤ sz.n_x)
    (v : Fin p → F) :
    unpadStatement p q sz hx (padStatement p q sz v) = v := by
  funext i
  simp [unpadStatement, padStatement, R1CS.embedStatement, ofArkStatement, toArkStatement,
    Fin.rightpad]

/-- The padded layout, at any enlarged size, as an instance of the contract. -/
def paddedEncoding {p q : ℕ} (sz : R1CS.Size) (hm : p + q ≤ sz.m) (hx : p ≤ sz.n_x)
    (hw : q ≤ sz.n_w) (cs : Zook.R1CS F (Fin p) (Fin q)) :
    RelEncoding cs.Sat (fun x wit => R1CS.relation F sz x (padMatrices sz cs) wit) where
  stmt := padStatement p q sz
  enc := padWitness p q sz
  dec := unpadWitness p q sz hw
  stmt_inj a b h := by simpa using congrArg (unpadStatement p q sz hx) h
  dec_enc := unpadWitness_padWitness sz hw
  iff := padded_relation_iff sz hm hx hw cs

end Padded

end Zook.Char2.Capstone.R1CSBridge
