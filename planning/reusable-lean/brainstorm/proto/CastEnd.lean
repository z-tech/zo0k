import IOPKnowledge.Stages

/-! Library-side prototype: retarget a block's end claim along an equality. -/
namespace StageProgram.Block
variable {A B B' : Claim}

def castEnd (p : Block A B) (h : B = B') : Block A B' := h ▸ p

@[simp] theorem castEnd_rfl (p : Block A B) : p.castEnd rfl = p := rfl

theorem length_castEnd (p : Block A B) (h : B = B') : (p.castEnd h).length = p.length := by
  subst h; rfl

theorem certified_castEnd (p : Block A B) (h : B = B') : (p.castEnd h).Certified :=
  Block.certified _

end StageProgram.Block
