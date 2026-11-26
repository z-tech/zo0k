import Review.EID

/-!
# Consequences of the e-ID circuit obligations

The statement and the obligations are in `Review.EID`.
-/

namespace Zook.EID

/-- A compiler meets the existential obligation. -/
theorem Compiler.encodes {F : Type} [Field F] {n0 ℓ : Type} [Fintype n0] [Fintype ℓ]
    {S : SigScheme} {Pr : Primitives} {cs : R1CS F n0 ℓ} (c : Compiler S Pr cs) :
    Encodes S Pr cs c.stmt where
  pub_injective := c.stmt_injective
  complete pub w h := ⟨c.encode pub w, c.complete pub w h⟩
  knowledge_sound := ⟨c.decode, c.sound⟩

end Zook.EID
