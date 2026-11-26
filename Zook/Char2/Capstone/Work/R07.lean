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
  premise (this is the frozen statement of `C09.pair0`, proved here as `pair0_holds`).
* `msgCell_placeLevel0'` : the frozen `msgCell_placeLevel0` without its `0 < body` premise.
* `sum_sigma1` : with `Level0Adm`, `⟨V, σ1⟩ = λ⟨r_A,w⟩ + ηλ⟨r_B,w⟩ + η²λ²εE⟨r_C,w⟩ + η²λ²·M'(α)`
  for `w = wpart l0 q V`, `M' = frontMaskOf l0 q ℓ V` and EVERY (malicious) decoded `V`.
* `sum_sigma2Init` : `⟨f2, σ2^{(0)}⟩ = ρ1' + ηρ2' + η²εEπ' + η²εEλσ'` on the decoded aux cells.
* `eL3_eq_PhiLam` : the I5 identity at ANY public record whose `(T,U)` are honest.
* `I4_holds`, `I5_holds`, `comp_holds`, `stageEnd_holds`, `termHonest_holds`, and the closure
  `target : G06R2.R07.Target cs sh` (with its `[CharP F 2]`).

Every identity is for arbitrary decoded data (padded and mask cells are not assumed honest) and
arbitrary challenges (zeros included). Reuse: R01 `rowComb` (I6), M01 `maskCoeffEq_holds`
and `Generic.sum_ite_val_eq`, frozen `layoutCol_of_body/carried`, `msgCell_placeLevel0`.

No `sorry`, no `axiom`, no `native_decide`.
-/

open Zook.Char2.Bsm2
open G06R2
open scoped BigOperators

namespace Zook.Char2.Capstone.R07

/-! ## 1. The level-0 layout pairing (frozen LAY-DP index map) -/

section Layout
variable {F : Type} [Field F]

theorem div_mod_unique {B a a' j j' : ℕ} (hj : j < B) (hj' : j' < B)
    (h : a * B + j = a' * B + j') : a = a' ∧ j = j' := by
  have hB : 0 < B := by omega
  have e1 : (a * B + j) / B = a := by
    rw [show a * B + j = j + a * B by ring, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj,
      zero_add]
  have e2 : (a' * B + j') / B = a' := by
    rw [show a' * B + j' = j' + a' * B by ring, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj',
      zero_add]
  have ha : a = a' := by rw [← e1, ← e2, h]
  subst ha
  exact ⟨rfl, by omega⟩

theorem mul_add_lt {B m c j : ℕ} (hc : c < m) (hj : j < B) : c * B + j < m * B := by
  have h : (c + 1) * B ≤ m * B := Nat.mul_le_mul_right _ hc
  rw [Nat.succ_mul] at h
  linarith

theorem div_of_mul_add {B c j : ℕ} (hj : j < B) : (c * B + j) / B = c := by
  have hB : 0 < B := by omega
  rw [show c * B + j = j + c * B by ring, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj,
    zero_add]

theorem mod_of_mul_add {B c j : ℕ} (hj : j < B) : (c * B + j) % B = j := by
  rw [show c * B + j = j + c * B by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- `msgCell` on a body cell of column `c` -/
theorem msgCell_body (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (c : Fin l0.m) (j : ℕ)
    (hj : j < l0.body) :
    msgCell l0 V (c.val * l0.body + j) = V c ⟨j, by unfold LevelShape.K; omega⟩ := by
  have hB : 0 < l0.body := by omega
  have hlt : c.val * l0.body + j < l0.m * l0.body := mul_add_lt c.isLt hj
  unfold msgCell
  rw [dite_eq_left ⟨hB, hlt⟩]
  congr 1
  · exact Fin.ext (div_of_mul_add hj)
  · exact Fin.ext (by simp [bodyPos, mod_of_mul_add hj])

/-- `msgCell` on a carried cell of column `c` -/
theorem msgCell_car (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (c : Fin l0.m) (j : ℕ)
    (hj : j < l0.carried) :
    msgCell l0 V (l0.m * l0.body + (c.val * l0.carried + j)) =
      V c ⟨l0.body + l0.κ + j, by unfold LevelShape.K; omega⟩ := by
  have hC : 0 < l0.carried := by omega
  have hlt : c.val * l0.carried + j < l0.m * l0.carried := mul_add_lt c.isLt hj
  have e0 : l0.m * l0.body + (c.val * l0.carried + j) - l0.m * l0.body = c.val * l0.carried + j :=
    Nat.add_sub_cancel_left _ _
  unfold msgCell
  rw [dite_eq_right (fun h => absurd h.2 (Nat.not_lt.mpr (Nat.le_add_right _ _))),
    dite_eq_left ⟨hC, by rw [e0]; exact hlt⟩]
  congr 1
  · exact Fin.ext (by simp only [e0]; exact div_of_mul_add hj)
  · exact Fin.ext (by simp only [carriedPos, e0, mod_of_mul_add hj])

/-- the frozen `msgCell_placeLevel0` WITHOUT its `0 < body` premise -/
theorem msgCell_placeLevel0' (l0 : LevelShape) (msg1 : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F)
    (i : ℕ) (hi : i < l0.m * (l0.body + l0.carried)) :
    msgCell l0 (placeLevel0 l0 msg1 pads) i = msg1 i := by
  rcases Nat.eq_zero_or_pos l0.body with hB | hB
  · have hi' : i < l0.m * l0.carried := by rw [hB, zero_add] at hi; exact hi
    have hC : 0 < l0.carried := by
      rcases Nat.eq_zero_or_pos l0.carried with h | h
      · rw [h, mul_zero] at hi'; omega
      · exact h
    have hc : i / l0.carried < l0.m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi')
    have hj : i % l0.carried < l0.carried := Nat.mod_lt _ hC
    have key := msgCell_car l0 (placeLevel0 l0 msg1 pads) ⟨i / l0.carried, hc⟩ (i % l0.carried) hj
    have hidx : l0.m * l0.body + (i / l0.carried * l0.carried + i % l0.carried) = i := by
      rw [hB, mul_zero, zero_add, Nat.div_add_mod']
    simp only at key
    rw [hidx] at key
    rw [key]
    simp only [placeLevel0]
    rw [layoutCol_of_carried _ _ _ _ _ _ (by simp)]
    congr 1
    simp only [hB, mul_zero, zero_add]
    have := Nat.div_add_mod' i l0.carried
    omega
  · exact msgCell_placeLevel0 l0 msg1 pads hB i hi

omit [Field F] in
/-- placement value on a body cell -/
theorem place_body (l0 : LevelShape) (σ : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F) (c : Fin l0.m)
    (i : Fin l0.K) (h : i.val < l0.body) :
    placeLevel0 l0 σ pads c i = σ (c.val * l0.body + i.val) :=
  layoutCol_of_body _ _ _ _ _ _ h

omit [Field F] in
/-- placement value on a carried cell -/
theorem place_car (l0 : LevelShape) (σ : ℕ → F) (pads : Fin l0.m → Fin l0.κ → F) (c : Fin l0.m)
    (i : Fin l0.K) (h : l0.body + l0.κ ≤ i.val) :
    placeLevel0 l0 σ pads c i =
      σ (l0.m * l0.body + (c.val * l0.carried + (i.val - l0.body - l0.κ))) :=
  layoutCol_of_carried _ _ _ _ _ _ h

/-- zero pads: the pad block of the placement is zero -/
theorem place_pad (l0 : LevelShape) (σ : ℕ → F) (c : Fin l0.m) (i : Fin l0.K)
    (h1 : l0.body ≤ i.val) (h2 : i.val < l0.body + l0.κ) :
    placeLevel0 l0 σ (fun _ _ => 0) c i = 0 := by
  simp only [placeLevel0, layoutCol]
  rw [dite_eq_right (by omega), dite_eq_left h2]

/-- the (non-pad) message position of cell `(c, i)` -/
def pos (l0 : LevelShape) (a : Fin l0.m × Fin l0.K) : ℕ :=
  if a.2.val < l0.body then a.1.val * l0.body + a.2.val
  else l0.m * l0.body + (a.1.val * l0.carried + (a.2.val - l0.body - l0.κ))

theorem K_lt (l0 : LevelShape) (i : Fin l0.K) : i.val < l0.body + l0.κ + l0.carried := by
  have := i.isLt; unfold LevelShape.K at this; exact this

theorem place_pos (l0 : LevelShape) (σ : ℕ → F) (a : Fin l0.m × Fin l0.K)
    (h : a.2.val < l0.body ∨ l0.body + l0.κ ≤ a.2.val) :
    placeLevel0 l0 σ (fun _ _ => 0) a.1 a.2 = σ (pos l0 a) := by
  rcases h with h | h
  · rw [place_body _ _ _ _ _ h, pos, ite_eq_left h]
  · rw [place_car _ _ _ _ _ h, pos, ite_eq_right (by omega)]

theorem msgCell_pos (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (a : Fin l0.m × Fin l0.K)
    (h : a.2.val < l0.body ∨ l0.body + l0.κ ≤ a.2.val) :
    msgCell l0 V (pos l0 a) = V a.1 a.2 := by
  have hK := K_lt l0 a.2
  rcases h with h | h
  · rw [pos, ite_eq_left h, msgCell_body l0 V a.1 a.2.val h]
  · rw [pos, ite_eq_right (by omega), msgCell_car l0 V a.1 (a.2.val - l0.body - l0.κ) (by omega)]
    congr 1
    exact Fin.ext (by simp only; omega)

theorem pos_lt (l0 : LevelShape) (a : Fin l0.m × Fin l0.K)
    (h : a.2.val < l0.body ∨ l0.body + l0.κ ≤ a.2.val) :
    pos l0 a < l0.m * (l0.body + l0.carried) := by
  have hK := K_lt l0 a.2
  rw [Nat.mul_add]
  rcases h with h | h
  · rw [pos, ite_eq_left h]
    have := mul_add_lt a.1.isLt h
    omega
  · rw [pos, ite_eq_right (by omega)]
    have := mul_add_lt (j := a.2.val - l0.body - l0.κ) (B := l0.carried) a.1.isLt (by omega)
    omega

/-- **Pairing through the frozen index map** (`C09.pair0`): ANY matrix `V` against the
level-0 placement of `σ` with zero pads equals `Σ_n msgCell V n · σ n` over the message region. -/
theorem pair_placeLevel0 (l0 : LevelShape) (V : Fin l0.m → Fin l0.K → F) (σ : ℕ → F) :
    (∑ c, ∑ i, V c i * placeLevel0 l0 σ (fun _ _ => 0) c i) =
      ∑ n ∈ Finset.range (l0.m * (l0.body + l0.carried)), msgCell l0 V n * σ n := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun c i => V c i * placeLevel0 l0 σ (fun _ _ => 0) c i), Finset.univ_product_univ]
  have hnp : ∀ a : Fin l0.m × Fin l0.K,
      V a.1 a.2 * placeLevel0 l0 σ (fun _ _ => 0) a.1 a.2 ≠ 0 →
        a.2.val < l0.body ∨ l0.body + l0.κ ≤ a.2.val := by
    intro a ha
    by_contra hc
    push Not at hc
    exact ha (by rw [place_pad l0 σ a.1 a.2 hc.1 hc.2, mul_zero])
  have hval : ∀ a : Fin l0.m × Fin l0.K, (a.2.val < l0.body ∨ l0.body + l0.κ ≤ a.2.val) →
      V a.1 a.2 * placeLevel0 l0 σ (fun _ _ => 0) a.1 a.2 = msgCell l0 V (pos l0 a) * σ (pos l0 a) := by
    intro a h
    rw [place_pos l0 σ a h, msgCell_pos l0 V a h]
  refine Finset.sum_bij_ne_zero (fun a _ _ => pos l0 a) ?_ ?_ ?_ ?_
  · intro a _ h2
    exact Finset.mem_range.2 (pos_lt l0 a (hnp a h2))
  · intro a _ ha b _ hb hab
    have h1 := hnp a ha
    have h2 := hnp b hb
    have ka := K_lt l0 a.2
    have kb := K_lt l0 b.2
    simp only [pos] at hab
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [ite_eq_left h1, ite_eq_left h2] at hab
      obtain ⟨e1, e2⟩ := div_mod_unique h1 h2 hab
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
    · rw [ite_eq_left h1, ite_eq_right (by omega)] at hab
      have := mul_add_lt a.1.isLt h1
      omega
    · rw [ite_eq_right (by omega), ite_eq_left h2] at hab
      have := mul_add_lt b.1.isLt h2
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hab
      obtain ⟨e1, e2⟩ := div_mod_unique (B := l0.carried) (a := a.1.val) (a' := b.1.val)
        (j := a.2.val - l0.body - l0.κ)
        (j' := b.2.val - l0.body - l0.κ) (by omega) (by omega) (by omega)
      exact Prod.ext (Fin.ext e1) (Fin.ext (by omega))
  · intro n hn hg
    have hn' := Finset.mem_range.1 hn
    have hm : msgCell l0 V n ≠ 0 := fun h => hg (by rw [h, zero_mul])
    by_cases hb : 0 < l0.body ∧ n < l0.m * l0.body
    · have hc : n / l0.body < l0.m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb.2)
      have hj : n % l0.body < l0.body := Nat.mod_lt _ hb.1
      let a : Fin l0.m × Fin l0.K := (⟨n / l0.body, hc⟩, ⟨n % l0.body, by unfold LevelShape.K; omega⟩)
      have hpa : pos l0 a = n := by
        simp only [pos, a, ite_eq_left hj]
        exact Nat.div_add_mod' n l0.body
      refine ⟨a, Finset.mem_univ _, ?_, hpa⟩
      rw [hval a (Or.inl hj), hpa]
      exact hg
    · by_cases hcar : 0 < l0.carried ∧ n - l0.m * l0.body < l0.m * l0.carried
      · have hge : l0.m * l0.body ≤ n := by
          rcases Nat.eq_zero_or_pos l0.body with h0 | h0
          · rw [h0, mul_zero]; exact Nat.zero_le _
          · exact Nat.not_lt.mp (fun h => hb ⟨h0, h⟩)
        have hc : (n - l0.m * l0.body) / l0.carried < l0.m :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l0.carried l0.m]; exact hcar.2)
        have hj : (n - l0.m * l0.body) % l0.carried < l0.carried := Nat.mod_lt _ hcar.1
        let a : Fin l0.m × Fin l0.K := (⟨(n - l0.m * l0.body) / l0.carried, hc⟩,
          ⟨l0.body + l0.κ + (n - l0.m * l0.body) % l0.carried, by unfold LevelShape.K; omega⟩)
        have hpa : pos l0 a = n := by
          simp only [pos, a]
          rw [ite_eq_right (by omega)]
          have hd := Nat.div_add_mod' (n - l0.m * l0.body) l0.carried
          have : l0.body + l0.κ + (n - l0.m * l0.body) % l0.carried - l0.body - l0.κ =
              (n - l0.m * l0.body) % l0.carried := by omega
          rw [this, hd]
          omega
        refine ⟨a, Finset.mem_univ _, ?_, hpa⟩
        rw [hval a (Or.inr (by simp [a])), hpa]
        exact hg
      · exfalso
        apply hm
        unfold msgCell
        rw [dite_eq_right hb, dite_eq_right hcar]
  · intro a _ h2
    exact hval a (hnp a h2)

/-- the frozen `C09.pair0` -/
theorem pair0_holds : C09.pair0 (F := F) := fun l0 V σ => pair_placeLevel0 l0 V σ

end Layout

/-! ## 2. The `σ1` / `σ2` pairings and the batched identities -/

section Front
variable {F : Type} [Field F] {p q : ℕ}

theorem sigma1Msg_of_ge (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (n : ℕ) (hn : N1 p q ≤ n) : sigma1Msg cs pub n = 0 := by
  unfold N1 at hn
  unfold sigma1Msg
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sigma1Msg_wit (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (i : Fin q) :
    sigma1Msg cs pub i.val =
      pub.lam * rW cs .A pub.α i + pub.η * pub.lam * rW cs .B pub.α i +
        pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * rW cs .C pub.α i := by
  unfold sigma1Msg
  rw [dite_eq_left i.isLt]

theorem sigma1Msg_mask (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (j : Fin (ell p q)) (e : ℕ) (he : e < 3) :
    sigma1Msg cs pub (q + (3 * j.val + e)) =
      pub.η ^ 2 * pub.lam ^ 2 * pub.α j ^ (e + 1) * suffixProd pub.α j.val := by
  have hj := j.isLt
  unfold sigma1Msg
  rw [dite_eq_right (by omega), ite_eq_left (by omega)]
  have h1 : (q + (3 * j.val + e) - q) / 3 = j.val := by omega
  have h2 : (q + (3 * j.val + e) - q) % 3 = e := by omega
  rw [h1, h2]
  simp [thetaAt, hj]

theorem sigma1Msg_tail (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) :
    sigma1Msg cs pub (q + 3 * ell p q) = pub.η ^ 2 * pub.lam ^ 2 := by
  unfold sigma1Msg
  rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem sum_range_three (g : ℕ → F) (ℓ : ℕ) :
    ∑ k ∈ Finset.range (3 * ℓ), g k = ∑ j : Fin ℓ, ∑ e : Fin 3, g (3 * j.val + e.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ e : Fin 3, g (3 * j + e.val)) ℓ]
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
    ring_nf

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
  rw [pair_placeLevel0]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hadm)
    (fun n _ hn => by
      rw [sigma1Msg_of_ge cs pub n (Nat.not_lt.mp (fun h => hn (Finset.mem_range.2 h))), mul_zero])]
  unfold N1
  rw [Finset.sum_range_succ, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range
    (fun n => msgCell l0 V n * sigma1Msg cs pub n) q, sum_range_three, sigma1Msg_tail]
  have hW : ∀ i : Fin q, msgCell l0 V i.val * sigma1Msg cs pub i.val =
      pub.lam * (rW cs .A pub.α i * wpart l0 q V i) +
        pub.η * pub.lam * (rW cs .B pub.α i * wpart l0 q V i) +
        pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * (rW cs .C pub.α i * wpart l0 q V i) := by
    intro i
    rw [sigma1Msg_wit]
    simp only [wpart]
    ring
  rw [Finset.sum_congr rfl fun i _ => hW i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcoin : ∀ k, k < 3 * ell p q + 1 →
      coin (frontMaskOf l0 q (ell p q) V) k = msgCell l0 V (q + k) := by
    intro k hk
    simp [coin, frontMaskOf, hk]
  have hM : frontMask (ell p q) (frontMaskOf l0 q (ell p q) V) pub.α =
      msgCell l0 V (q + 3 * ell p q) +
        ∑ j : Fin (ell p q), ∑ e : Fin 3,
          msgCell l0 V (q + (3 * j.val + e.val)) * (pub.α j ^ (e.val + 1) * suffixProd pub.α j.val) := by
    unfold frontMask
    rw [hcoin _ (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := j.isLt
    have := e.isLt
    rw [hcoin _ (by omega)]
    ring
  rw [hM]
  have hT : ∀ j : Fin (ell p q), ∀ e : Fin 3,
      msgCell l0 V (q + (3 * j.val + e.val)) * sigma1Msg cs pub (q + (3 * j.val + e.val)) =
        pub.η ^ 2 * pub.lam ^ 2 *
          (msgCell l0 V (q + (3 * j.val + e.val)) * (pub.α j ^ (e.val + 1) * suffixProd pub.α j.val)) := by
    intro j e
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
  have hs : ∀ i : Fin sh.K2, f2 i * sigma2Init pub sh i =
      (if i.val = sh.aux.κ2 then f2 i else 0) + (if i.val = sh.aux.κ2 + 1 then f2 i else 0) * pub.η +
        (if i.val = sh.aux.κ2 + 2 then f2 i else 0) * (pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α) +
        (if i.val = sh.aux.κ2 + 3 then f2 i else 0) *
          (pub.η ^ 2 * pub.ε * eqPoly pub.τ pub.α * pub.lam) := by
    intro i
    unfold sigma2Init
    split_ifs <;> first | omega | ring
  rw [Finset.sum_congr rfl fun i _ => hs i]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
    Zook.Char2.Capstone.M01.Generic.sum_ite_val_eq]
  simp only [auxOf, vecD]
  ring

/-- I6 at the front record: `zM(w) = zM(0) + ⟨r_M, w⟩` (R01 `rowComb`) -/
theorem zA_split (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (w : Fin q → F) :
    zA cs pub w = zA cs pub 0 + ∑ i, rW cs .A pub.α i * w i :=
  Zook.Char2.Capstone.R01.rowComb cs pub.x w .A pub.α

theorem zB_split (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (w : Fin q → F) :
    zB cs pub w = zB cs pub 0 + ∑ i, rW cs .B pub.α i * w i :=
  Zook.Char2.Capstone.R01.rowComb cs pub.x w .B pub.α

theorem zC_split (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q)
    (pub : FrontPub F p (ell p q)) (w : Fin q → F) :
    zC cs pub w = zC cs pub 0 + ∑ i, rW cs .C pub.α i * w i :=
  Zook.Char2.Capstone.R01.rowComb cs pub.x w .C pub.α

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
  simp only [eL1, eL2, eL3, muBatch]
  rw [zA_split cs pub (wpart sh.level0 q f1), zB_split cs pub (wpart sh.level0 q f1),
    zC_split cs pub (wpart sh.level0 q f1)]
  linear_combination
    (-(pub.η ^ 2 * pub.lam ^ 2 * pub.ε * eqPoly pub.τ pub.α * zC cs pub 0)) * h2

/-- **R07.2 (I5)**: `e3(T*, U*) = Φ'(λ)`. -/
theorem I5_holds (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) : G06R2.R07.I5 cs := by
  intro pub w M aux
  exact eL3_eq_PhiLam cs _ w M aux rfl rfl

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
    have := i.isLt
    rw [msgCell_placeLevel0' _ _ _ _ (by unfold N1 at hcap; omega)]
    simp only [G06R2.R07.msg1Of, coin]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by simp)
  have h4 := I4_holds cs sh hadm pub f1 f2
  rw [hw, hm] at h4
  have h3 := eL3_eq_PhiLam cs pub w M (auxOf sh f2) hT hU
  rw [h3] at h4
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

/-- **R07.4 stage end**: `⟨f2, σ2^{(s+1)}⟩ = (∏θ)⟨f2, σ2^{(s)}⟩ + M'_s(θ)` for ANY `f2`, `σ2`, `θ`. -/
theorem stageEnd_holds : G06R2.R07.stageEnd (F := F) := by
  intro sh s μ f2 σ2 θ hle
  set off := sh.aux.κ2 + sh.maskOffset s with hoff
  rw [Zook.Char2.Capstone.M01.maskCoeffEq_holds]
  simp only [sigma2Next, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · symm
    refine Finset.sum_bij_ne_zero (fun (k : Fin (2 * μ)) _ _ => (⟨off + k.val, by omega⟩ : Fin sh.K2))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ _ b _ _ h
      exact Fin.ext (by have := congrArg Fin.val h; simp only at this; omega)
    · intro i _ hi
      by_cases h : off ≤ i.val ∧ i.val < off + 2 * μ
      · refine ⟨⟨i.val - off, by omega⟩, Finset.mem_univ _, ?_, Fin.ext (by simp only; omega)⟩
        intro h0
        apply hi
        have hi' : (⟨off + (i.val - off), by omega⟩ : Fin sh.K2) = i := Fin.ext (by simp only; omega)
        simp only [stageMaskOf, vecD] at h0
        rw [dite_eq_left (by omega : off + (i.val - off) < sh.K2)] at h0
        rw [dite_eq_left h]
        rw [hi'] at h0
        exact h0
      · exfalso
        apply hi
        rw [dite_eq_right h, mul_zero]
    · intro k _ _
      have hk := k.isLt
      have hin : off ≤ off + k.val ∧ off + k.val < off + 2 * μ := ⟨by omega, by omega⟩
      simp only [stageMaskOf, vecD]
      rw [dite_eq_left (by omega : off + k.val < sh.K2), dite_eq_left hin]
      congr 2
      exact Fin.ext (by simp only; omega)

/-- **R07.5 honest terminal identity**: `u = g + γv` passes the terminal linear check. -/
theorem termHonest_holds : G06R2.R07.termHonest (F := F) := by
  intro NS K2 ga v g2 f2 k' σ2 run γ h
  simp only [TermStmt.Check]
  rw [← h]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

end Back

/-- **R07 closure**: the frozen `G06R2.R07.Target` (with its explicit `[CharP F 2]`). -/
theorem target {F : Type} [Field F] {p q : ℕ} [CharP F 2]
    (cs : Zook.Char2.Capstone.Generic.ConstraintSystem F p q) (sh : Shape) :
    G06R2.R07.Target cs sh :=
  ⟨I4_holds cs sh, I5_holds cs, comp_holds cs sh, stageEnd_holds, termHonest_holds⟩

end Zook.Char2.Capstone.R07
