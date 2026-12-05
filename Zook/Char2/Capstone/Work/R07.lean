import Zook.Char2.Capstone.Work.C00
import Zook.Char2.Capstone.TargetsRev2
import Zook.Char2.Capstone.Work.R01
import Zook.Char2.Capstone.Work.M01

/-!
# R07 — terminal algebra and hidden linear-claim linking

Task R07, against the FROZEN `Zook.Char2/Capstone/TargetsRev2.lean` rev 4 (namespace `G06R2.R07`).

Delivered (namespace `Zook.Char2.Capstone.R07`).

* `pair_placeLevel0` : for ANY matrix `V` and any `σ : ℕ → F`,
  `⟨V, placeLevel0 l0 σ 0⟩ = Σ_{n < m0(B0+C0)} msgCell l0 V n · σ n` — the ONE frozen LAY-DP index
  map (O11) pairs `σ1`'s placement with the decoded matrix through `msgCell`/`wpart`. No `0 < B0`
  premise (this is the frozen statement of `C09.pair0`).
* `msgCell_placeLevel0'` : the frozen `msgCell_placeLevel0` without its `0 < body` premise.
* `sum_sigma1` : with `Level0Adm`, `⟨V, σ1⟩ = λ⟨r_A,w⟩ + ηλ⟨r_B,w⟩ + η²λ²εE⟨r_C,w⟩ + η²λ²·M'(α)`
  for `w = wpart l0 q V`, `M' = frontMaskOf l0 q ℓ V` and EVERY (malicious) decoded `V`.
* `sum_sigma2Init` : `⟨f2, σ2^{(0)}⟩ = ρ1' + ηρ2' + η²εEπ' + η²εEλσ'` on the decoded aux cells.
* `eL3_eq_PhiLam` : the I5 identity at ANY public record whose `(T,U)` are honest.
* `I4_holds`, `comp_holds`, `termHonest_holds` (the conjuncts the capstone consumes).

Every identity is for arbitrary decoded data (padded and mask cells are not assumed honest) and
arbitrary challenges (zeros included). Reuse: R01 `rowComb` (I6), M01 `maskCoeffEq_holds`
and `Generic.sum_ite_val_eq`, frozen `layoutCol_of_body/carried`, `msgCell_placeLevel0`.

No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2 G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.R07

/-! ## 1. The level-0 layout pairing (frozen LAY-DP index map) -/

section Layout
variable {F : Type} [Field F]

theorem divNat_pack {m n : ℕ} (c : Fin m) (j : Fin n) : (finProdFinEquiv (c, j)).divNat = c :=
  congrArg Prod.fst ((finProdFinEquiv_symm_apply _).symm.trans (finProdFinEquiv.symm_apply_apply _))
theorem modNat_pack {m n : ℕ} (c : Fin m) (j : Fin n) : (finProdFinEquiv (c, j)).modNat = j :=
  congrArg Prod.snd ((finProdFinEquiv_symm_apply _).symm.trans (finProdFinEquiv.symm_apply_apply _))

/-- body cells: column-major message block `Fin m × Fin body ≃ Fin (m*body)` -/
theorem msgCell_bodyBlock (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (n : Fin (l0.m * l0.body)) :
    msgCell l0 V n = V n.divNat (bodyPos l0 n.modNat) := by
  have hB : 0 < l0.body := Nat.pos_of_ne_zero fun h => by have := n.isLt; simp [h] at this
  unfold msgCell; rw [dite_eq_left ⟨hB, n.isLt⟩]; rfl

theorem msgCell_carBlock (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (k : Fin (l0.m * l0.carried)) :
    msgCell l0 V (l0.m * l0.body + k) = V k.divNat (carriedPos l0 k.modNat) := by
  have hC : 0 < l0.carried := Nat.pos_of_ne_zero fun h => by have := k.isLt; simp [h] at this
  unfold msgCell
  rw [dite_eq_right (by omega), dite_eq_left ⟨hC, by simp⟩]
  congr <;> simp

theorem msgCell_placeLevel0' (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F)
    (i : ℕ) (hi : i < l0.m * (l0.body + l0.carried)) :
    msgCell l0 (placeLevel0 l0 msg1 pads) i = msg1 i := by
  rcases lt_or_ge i (l0.m * l0.body) with h | h
  · rw [show i = ((⟨i, h⟩ : Fin _) : ℕ) from rfl, msgCell_bodyBlock, placeLevel0,
      layoutCol_of_body _ _ _ _ _ _ (by
      simpa [bodyPos] using Nat.mod_lt i (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h))]
    simp [bodyPos, Fin.divNat, Fin.modNat, Nat.div_add_mod']
  · obtain ⟨k, rfl⟩ : ∃ k, i = l0.m * l0.body + k := ⟨i - l0.m * l0.body, by omega⟩
    rw [show k = ((⟨k, by rw [Nat.mul_add] at hi; omega⟩ : Fin (l0.m * l0.carried)) : ℕ) from rfl,
      msgCell_carBlock, placeLevel0, layoutCol_of_carried _ _ _ _ _ _ (by simp [carriedPos])]
    simp only [carriedPos, Fin.divNat, Fin.modNat]
    congr 1; have := Nat.div_add_mod' k l0.carried; omega

/-- Expand a row-major wire region into its row and column coordinates. -/
theorem sum_region {A : Type*} [AddCommMonoid A] (m n : ℕ) (f : ℕ → A) :
    ∑ i ∈ Finset.range (m*n), f i = ∑ row : Fin m, ∑ col : Fin n, f (row.val*n+col.val) := by
  rw [← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm, Nat.mul_comm]

/-- The pairing on the wire is the sum of the body and carried regions.
The entire padding region has zero coefficient. -/
theorem pair_placeLevel0 (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (σ : ℕ → F) :
    (∑ c, ∑ i, V c i * placeLevel0 l0 σ (fun _ _ => 0) c i) =
      ∑ n ∈ Finset.range (l0.m * (l0.body + l0.carried)), msgCell l0 V n * σ n := by
  rw [Nat.mul_add, Finset.sum_range_add, sum_region, sum_region, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearCodes.CoordinateSplit.sum_coords (C00.colLayout l0), Fintype.sum_sum_type]
  have hbody (j : Fin l0.body) :
      placeLevel0 l0 σ (fun _ _ => 0) c (bodyPos l0 j) = σ (c.val*l0.body+j.val) :=
    layoutCol_of_body _ _ _ _ _ _ j.isLt
  have hcar (j : Fin l0.carried) : placeLevel0 l0 σ (fun _ _ => 0) c (carriedPos l0 j) =
      σ (l0.m*l0.body+(c.val*l0.carried+j.val)) := by
    rw [placeLevel0, layoutCol_of_carried _ _ _ _ _ _ (by simp [carriedPos])]
    congr 2; simp only [carriedPos]; omega
  simp only [C00.layout_body, C00.layout_carried, C00.layout_pad, hbody, hcar,
    show ∀ j, placeLevel0 l0 σ (fun _ _ => 0) c (padPos l0 j) = 0 from fun _ => layoutCol_padPos _ _ _ _ _ _,
    mul_zero, Finset.sum_const_zero, add_zero]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
  · simpa only [divNat_pack, modNat_pack, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
      using (msgCell_bodyBlock l0 V (finProdFinEquiv (c, j))).symm
  · simpa only [divNat_pack, modNat_pack, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
      using (msgCell_carBlock l0 V (finProdFinEquiv (c, j))).symm

end Layout

/-! ## 2. The `σ1` / `σ2` pairings and the batched identities -/

section Front
variable {F : Type} [Field F] {p q : ℕ}

theorem sigma1Msg_of_ge (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (n : ℕ) (hn : N1 p q ≤ n) : sigma1Msg cs pub n = 0 := by
  simp only [N1, sigma1Msg] at hn ⊢
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sigma1Msg_wit (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (i : Fin q) :
    sigma1Msg cs pub i.val =
      pub.lam * rW cs .A pub.α i + pub.η * pub.lam * rW cs .B pub.α i +
        pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * rW cs .C pub.α i := by
  simp only [sigma1Msg, dite_eq_left i.isLt]

theorem sigma1Msg_mask (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (j : Fin (ell p q)) (e : ℕ) (he : e < 3) :
    sigma1Msg cs pub (q + (3 * j.val + e)) =
      pub.η ^ 2 * pub.lam ^ 2 * pub.α j ^ (e + 1) * suffixProd pub.α j.val := by
  unfold sigma1Msg
  rw [dite_eq_right (by omega), ite_eq_left (by omega),
    show (q + (3 * j.val + e) - q) / 3 = j.val by omega,
    show (q + (3 * j.val + e) - q) % 3 = e by omega]
  simp [thetaAt, j.isLt]

theorem sigma1Msg_tail (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) :
    sigma1Msg cs pub (q + 3 * ell p q) = pub.η ^ 2 * pub.lam ^ 2 := by
  unfold sigma1Msg
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem sum_range_three (g : ℕ → F) (ℓ : ℕ) :
    ∑ k ∈ Finset.range (3 * ℓ), g k = ∑ j : Fin ℓ, ∑ e : Fin 3, g (3 * j.val + e.val) := by
  simpa only [Nat.mul_comm] using sum_region ℓ 3 g

/-- **`⟨V, σ1⟩` for ANY decoded `W1` matrix** (frozen `σ1 = placeLevel0 …`, `wpart`, O11). -/
theorem sum_sigma1 (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (l0 : LevelShape) (hadm : Level0Adm (N1 p q) l0)
    (V : Fin l0.m → Fin l0.K → F) :
    (∑ c, ∑ i, V c i * sigma1 cs pub l0 c i) =
      pub.lam * (∑ i, rW cs .A pub.α i * wpart l0 q V i) +
        pub.η * pub.lam * (∑ i, rW cs .B pub.α i * wpart l0 q V i) +
        pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * (∑ i, rW cs .C pub.α i * wpart l0 q V i) +
        pub.η ^ 2 * pub.lam ^ 2 * frontMask (ell p q) (frontMaskOf l0 q (ell p q) V) pub.α := by
  unfold sigma1
  rw [pair_placeLevel0, ← Finset.sum_subset (Finset.range_subset_range.2 hadm)
    (fun n _ hn => by
      rw [sigma1Msg_of_ge cs pub n (Nat.not_lt.mp (fun h => hn (Finset.mem_range.2 h))), mul_zero])]
  rw [N1, Finset.sum_range_succ, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range
    (fun n => msgCell l0 V n * sigma1Msg cs pub n) q, sum_range_three, sigma1Msg_tail]
  have hW (i : Fin q) : msgCell l0 V i.val * sigma1Msg cs pub i.val =
      pub.lam * (rW cs .A pub.α i * wpart l0 q V i) +
        pub.η * pub.lam * (rW cs .B pub.α i * wpart l0 q V i) +
        pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * (rW cs .C pub.α i * wpart l0 q V i) := by
    rw [sigma1Msg_wit]
    simp only [wpart]
    ring
  rw [Finset.sum_congr rfl fun i _ => hW i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcoin (k : ℕ) (hk : k < 3 * ell p q + 1) :
      coin (frontMaskOf l0 q (ell p q) V) k = msgCell l0 V (q + k) := by
    simp [coin, frontMaskOf, hk]
  have hM : frontMask (ell p q) (frontMaskOf l0 q (ell p q) V) pub.α =
      msgCell l0 V (q + 3 * ell p q) +
        ∑ j : Fin (ell p q), ∑ e : Fin 3,
          msgCell l0 V (q + (3 * j.val + e.val)) * (pub.α j ^ (e.val + 1) * suffixProd pub.α j.val) := by
    rw [frontMask, hcoin _ (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).trans ?_
    exact Finset.sum_congr rfl fun e _ => by rw [hcoin _ (by omega)]; ring
  rw [hM]
  have hT (j : Fin (ell p q)) (e : Fin 3) :
      msgCell l0 V (q + (3 * j.val + e.val)) * sigma1Msg cs pub (q + (3 * j.val + e.val)) =
        pub.η ^ 2 * pub.lam ^ 2 *
          (msgCell l0 V (q + (3 * j.val + e.val)) * (pub.α j ^ (e.val + 1) * suffixProd pub.α j.val)) := by
    rw [sigma1Msg_mask cs pub j e.val e.isLt]
    ring
  simp only [hT, ← Finset.mul_sum]
  ring

/-- `⟨f2, σ2^{(0)}⟩` on the decoded aux cells, for ANY `f2` -/
theorem sum_sigma2Init (pub : FrontPub F p (ell p q)) (sh : Shape) (f2 : Fin sh.K2 → F) :
    (∑ i, f2 i * sigma2Init pub sh i) =
      (auxOf sh f2).1 + pub.η * (auxOf sh f2).2.1 +
        pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α * (auxOf sh f2).2.2.1 +
        pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α * pub.lam * (auxOf sh f2).2.2.2 := by
  have hs (i : Fin sh.K2) : f2 i * sigma2Init pub sh i =
      (if i.val = sh.aux.κ2 then f2 i else 0) + (if i.val = sh.aux.κ2 + 1 then f2 i else 0) * pub.η +
        (if i.val = sh.aux.κ2 + 2 then f2 i else 0) * (pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α) +
        (if i.val = sh.aux.κ2 + 3 then f2 i else 0) *
          (pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α * pub.lam) := by
    unfold sigma2Init
    split_ifs <;> first | omega | ring
  simp only [hs, Finset.sum_add_distrib, ← Finset.sum_mul,
    Zook.Char2.Capstone.M01.Generic.sum_ite_val_eq, auxOf, vecD]
  ring

variable [CharP F 2]

/-- **I5 at any record with honest `(T, U)`**: `e3 = Φ'(λ)` (char 2). -/
theorem eL3_eq_PhiLam (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (w : Fin q → F) (M : Fin (3 * ell p q + 1) → F)
    (aux : F × F × F × F) (hT : pub.T = aux.1 + pub.lam * zA cs pub w)
    (hU : pub.U = aux.2.1 + pub.lam * zB cs pub w) :
    eL3 cs pub w M aux = PhiLam cs pub w M aux := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [eL3, PhiLam]
  rw [hT, hU]
  linear_combination (pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * zC cs pub 0) * h2

/-- **R07.1 (I4)**: the batched identity for ARBITRARY decoded `f1, f2`. -/
theorem I4_holds (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) :
    G06R2.R07.I4 cs sh := by
  intro hadm pub f1 f2
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [sum_sigma1 cs pub sh.level0 hadm f1, sum_sigma2Init]
  simp only [eL1, eL2, eL3, muBatch, zA, zB, zC]
  -- I6 (R01 `rowComb`): `zM(w) = zM(0) + ⟨r_M, w⟩`
  rw [R01.rowComb cs pub.x (wpart sh.level0 q f1) .A pub.α,
    R01.rowComb cs pub.x (wpart sh.level0 q f1) .B pub.α,
    R01.rowComb cs pub.x (wpart sh.level0 q f1) .C pub.α]
  linear_combination (-(pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α *
    mleEval (rowTable cs pub.x 0 .C) pub.α)) * h2

/-- **R07.3 (L-COMP)**: the honest batched claim. -/
theorem comp_holds (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) :
    G06R2.R07.comp cs sh := by
  intro hadm pub w M pads f2 hπ hσ hT hU hR
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set f1 := placeLevel0 sh.level0 (G06R2.R07.msg1Of w M) pads with hf1
  have hcap : N1 p q ≤ sh.level0.m * (sh.level0.body + sh.level0.carried) := hadm
  have hw : wpart sh.level0 q f1 = w := by
    funext i
    simp only [wpart, hf1]
    rw [msgCell_placeLevel0' _ _ _ _ (by unfold N1 at hcap; omega)]
    simp [G06R2.R07.msg1Of]
  have hm : frontMaskOf sh.level0 q (ell p q) f1 = M := by
    funext i
    simp only [frontMaskOf, hf1]
    rw [msgCell_placeLevel0' _ _ _ _ (by unfold N1 at hcap; omega)]
    simp only [G06R2.R07.msg1Of, coin]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg M (Fin.ext (by simp))
  have h4 := I4_holds cs sh hadm pub f1 f2
  rw [hw, hm, eL3_eq_PhiLam cs pub w M (auxOf sh f2) hT hU] at h4
  simp only [eL1, eL2, PhiLam] at h4
  rw [hπ, hσ, hT, hU, hR] at h4
  simp only [Qfront, zA, zB, zC] at h4
  simp only [CharTwo.add_self_eq_zero, mul_zero, add_zero] at h4
  linear_combination h4 + (-(muBatch cs pub) + pub.η ^ 2 * pub.lam ^ 2 *
    (pub.ε * eqPoly pub.τ pub.α * (mleEval (rowTable cs pub.x w .A) pub.α *
      mleEval (rowTable cs pub.x w .B) pub.α + mleEval (rowTable cs pub.x w .C) pub.α) +
      frontMask (ell p q) M pub.α)) * h2

end Front

/-! ## 3. Stage end and honest terminal -/

section Back
variable {F : Type} [Field F]

/-- **R07.5 honest terminal identity**: `u = g + γv` passes the terminal linear check. -/
theorem termHonest_holds : G06R2.R07.termHonest (F := F) := by
  intro NS K2 ga v g2 f2 k' σ2 run γ h
  simp only [TermStmt.Check]
  rw [← h]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

end Back

end Zook.Char2.Capstone.R07
