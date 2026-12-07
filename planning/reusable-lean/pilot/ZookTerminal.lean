import ObservedVerifier
import Zook.Char2.Capstone.TargetsRev2

namespace ZookTerminal
open ObservedVerifier ObservedVerifier.Expr Zook.Char2.Bsm2 G06R2
open scoped BigOperators
variable {Addr F : Type} [DecidableEq Addr] [Field F] [DecidableEq F]

private instance {n m : ℕ} (s : TermStmt F n m) (u : TerminalMsg F n m) :
    Decidable (s.Check u) := by unfold TermStmt.Check; infer_instance

/-- The terminal relation on two words. Inputs may themselves be verifier expressions
(for example, the folded value of a row read across several previous rounds). -/
def terminal (b : CodeFam F) (la : LevelShape) (n2 : ℕ+) {K2 t t2 : ℕ}
    (Q : QueryTuple t la.n) (S₂ : QueryTuple t2 n2)
    (st : Expr Addr F (TermStmt F la.K K2))
    (ua : Fin la.K → Expr Addr F F) (u2 : Fin K2 → Expr Addr F F)
    (ga fw : Fin la.n → Expr Addr F F) (g2 w2 : Fin n2 → Expr Addr F F) : Expr Addr F Bool :=
  let words := pair (gather ua) (gather u2)
  let rows := gather fun i => pair (ga (Q i)) (fw (Q i))
  let aux := gather fun i => pair (g2 (S₂ i)) (w2 (S₂ i))
  map (fun ⟨s, ⟨a, z⟩, r, v⟩ => decide (s.Check ⟨a, z⟩ ∧
    (∀ i, enc b la.n la.K a (Q i) = (r i).1 + s.γ * (r i).2) ∧
    (∀ i, enc b n2 K2 z (S₂ i) = (v i).1 + s.γ * (v i).2)))
    (pair st (pair words (pair rows aux)))

/-- The compiled decision is the original terminal predicate at every transcript.
This statement also covers repeated query positions and arbitrary malformed words. -/
theorem correct {len : ℕ → ℕ} {k : ℕ} (b : CodeFam F) (la : LevelShape) (n2 : ℕ+)
    {K2 t t2 : ℕ} (Q : QueryTuple t la.n) (S₂ : QueryTuple t2 n2)
    (st : Expr (Cells len k) F (TermStmt F la.K K2))
    (ua : Fin la.K → Expr (Cells len k) F F) (u2 : Fin K2 → Expr (Cells len k) F F)
    (ga fw : Fin la.n → Expr (Cells len k) F F) (g2 w2 : Fin n2 → Expr (Cells len k) F F)
    (pf : WordSeq F len k) :
    let v {A : Type} (e : Expr (Cells len k) F A) := e.eval (fun p => pf p.1 p.2)
    ((compile (terminal b la n2 Q S₂ st ua u2 ga fw g2 w2)).run pf).1 = true ↔
      TermChecks b la n2 K2 (fun i => v (ga i)) (fun i => v (fw i))
        (fun i => v (g2 i)) (fun i => v (w2 i)) (v st).k' (v st).σ2
        (v st).μ' (v st).γ (v st).run (fun i => v (ua i)) (fun i => v (u2 i)) Q S₂ := by
  dsimp only
  rw [decision]
  exact decide_eq_true_iff

#print axioms correct
end ZookTerminal
