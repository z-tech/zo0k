import Mathlib

/-! G04_final scratch (EVIDENCE ONLY; not a repo module; PROVISIONAL). SPEC v3.2 §3.3 / §7.3 `wpart`
under the LAY-DP layout at level 0.

Column `c` of `W1` has coefficient vector `(body_c ∈ F^B ‖ κ pads ‖ carried_c ∈ F^C)`, `K = B + κ + C`, with
`body_c = msg1[c·B, (c+1)·B)` and `carried_c = msg1[m·B + c·C, m·B + (c+1)·C)` (`msg1` zero-extended).
SPEC §7.3: `msg1 := concat_c V_c[0,B) ‖ concat_c V_c[B+κ, K)`, `wpart V := msg1[0..q)`.

Checked here: `wpart` is a left inverse of the LAY-DP placement on the first `q ≤ m(B+C)` message cells,
for EVERY pad value (`wpartDP_layout`); hence `wpart` never reads a pad (`wpartDP_pad_independent`).
It plugs into `G04Final.extractCore` (NamedExtractor.lean) as its `wpart` argument with `n, m, K := n0, m0, K0`.
No sorry; axioms printed at the end. -/

namespace G04FinalDP

variable {F : Type}

/-- LAY-DP level-0 coefficient `i` of column `c` (ℕ-indexed model): body ‖ pads ‖ carried. -/
def layoutN (m B κ C : ℕ) (msg : ℕ → F) (pad : ℕ → ℕ → F) (c i : ℕ) : F :=
  if i < B then msg (c * B + i)
  else if i < B + κ then pad c (i - B)
  else msg (m * B + c * C + (i - B - κ))

/-- Position read by `wpart` for message cell `t`: `(column, coefficient index)`. -/
def wIdx (m B κ C t : ℕ) : ℕ × ℕ :=
  if t < m * B then (t / B, t % B) else ((t - m * B) / C, B + κ + (t - m * B) % C)

theorem layout_wIdx (m B κ C : ℕ) (msg : ℕ → F) (pad : ℕ → ℕ → F) (t : ℕ)
    (ht : t < m * (B + C)) :
    layoutN m B κ C msg pad (wIdx m B κ C t).1 (wIdx m B κ C t).2 = msg t := by
  unfold wIdx
  by_cases h : t < m * B
  · have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · simp [h0] at h
      · exact h0
    simp only [h, if_true, layoutN, Nat.mod_lt t hB]
    rw [Nat.div_add_mod']
  · simp only [h, if_false]
    have hu : t - m * B < m * C := by rw [Nat.mul_add] at ht; omega
    have hC : 0 < C := by
      rcases Nat.eq_zero_or_pos C with h0 | h0
      · simp [h0] at hu
      · exact h0
    have hr := Nat.mod_lt (t - m * B) hC
    have hdm := Nat.div_add_mod' (t - m * B) C
    unfold layoutN
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    omega

theorem wIdx_lt (m B κ C K t : ℕ) (hK : K = B + κ + C) (ht : t < m * (B + C)) :
    (wIdx m B κ C t).1 < m ∧ (wIdx m B κ C t).2 < K := by
  unfold wIdx
  by_cases h : t < m * B
  · have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · simp [h0] at h
      · exact h0
    simp only [h, if_true]
    exact ⟨(Nat.div_lt_iff_lt_mul hB).2 h, by have := Nat.mod_lt t hB; omega⟩
  · simp only [h, if_false]
    have hu : t - m * B < m * C := by rw [Nat.mul_add] at ht; omega
    have hC : 0 < C := by
      rcases Nat.eq_zero_or_pos C with h0 | h0
      · simp [h0] at hu
      · exact h0
    exact ⟨(Nat.div_lt_iff_lt_mul hC).2 hu, by have := Nat.mod_lt (t - m * B) hC; omega⟩

/-- SPEC v3.2 §7.3 `wpart` on a decoded level-0 message `V : Fin m → Fin K → F` (the type consumed by
`G04Final.extractCore`): bodies first, then the carried overflow, first `q` cells. -/
def wpartDP (m B κ C K q : ℕ) (hK : K = B + κ + C) (hq : q ≤ m * (B + C))
    (V : Fin m → Fin K → F) : Fin q → F :=
  fun t =>
    have h := wIdx_lt m B κ C K t.val hK (Nat.lt_of_lt_of_le t.isLt hq)
    V ⟨(wIdx m B κ C t.val).1, h.1⟩ ⟨(wIdx m B κ C t.val).2, h.2⟩

/-- **`wpart` inverts the LAY-DP placement** on the first `q` message cells, for every pad value. -/
theorem wpartDP_layout (m B κ C K q : ℕ) (hK : K = B + κ + C) (hq : q ≤ m * (B + C))
    (msg : ℕ → F) (pad : ℕ → ℕ → F) (V : Fin m → Fin K → F)
    (hV : ∀ (c : Fin m) (i : Fin K), V c i = layoutN m B κ C msg pad c.val i.val) (t : Fin q) :
    wpartDP m B κ C K q hK hq V t = msg t.val := by
  unfold wpartDP
  rw [hV]
  exact layout_wIdx m B κ C msg pad t.val (Nat.lt_of_lt_of_le t.isLt hq)

/-- **`wpart` never reads a pad:** two decoded messages that differ only in their pad blocks give the
same witness part. -/
theorem wpartDP_pad_independent (m B κ C K q : ℕ) (hK : K = B + κ + C) (hq : q ≤ m * (B + C))
    (msg : ℕ → F) (pad pad' : ℕ → ℕ → F) (V V' : Fin m → Fin K → F)
    (hV : ∀ (c : Fin m) (i : Fin K), V c i = layoutN m B κ C msg pad c.val i.val)
    (hV' : ∀ (c : Fin m) (i : Fin K), V' c i = layoutN m B κ C msg pad' c.val i.val) :
    wpartDP m B κ C K q hK hq V = wpartDP m B κ C K q hK hq V' := by
  funext t
  rw [wpartDP_layout m B κ C K q hK hq msg pad V hV, wpartDP_layout m B κ C K q hK hq msg pad' V' hV']

end G04FinalDP

#print axioms G04FinalDP.layout_wIdx
#print axioms G04FinalDP.wIdx_lt
#print axioms G04FinalDP.wpartDP_layout
#print axioms G04FinalDP.wpartDP_pad_independent
#check @G04FinalDP.wpartDP_layout
