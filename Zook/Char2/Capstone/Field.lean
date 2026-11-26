import Mathlib.FieldTheory.Finite.GaloisField

/-! Paper-level field for the general-R1CS capstone. This reuses Mathlib's
finite-field construction; it does not choose Rust bytes or a polynomial basis. -/
namespace Zook.Char2.Capstone

abbrev Field128 := GaloisField 2 128

noncomputable instance field128Fintype : Fintype Field128 := Fintype.ofFinite _

theorem field128_card : Nat.card Field128 = 2 ^ 128 :=
  GaloisField.card 2 128 (by decide)

theorem field128_fintype_card : Fintype.card Field128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]
  exact field128_card

theorem field128_finrank : Module.finrank (ZMod 2) Field128 = 128 :=
  GaloisField.finrank 2 (by decide)

end Zook.Char2.Capstone
