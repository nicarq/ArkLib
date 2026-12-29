import Mathlib
import Roots

namespace AkitaOriginal.Stock

private def scale : ℤ := 2 ^ 100

private def flipBounds (b : ℤ × ℤ) : ℤ × ℤ := (-b.2, -b.1)

private def reflect (f : ℕ → ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  if i ≤ 64 then f i else flipBounds (f (128 - i))

private def halfAngle (z : ℤ) : ℤ := ((scale + z) * 2 ^ 99).toNat.sqrt

private def bounds : ℕ → ℕ → ℤ × ℤ
  | 0, i => if i = 0 then (scale, scale) else if i = 64 then (0, 0) else (0, scale)
  | d + 1, i =>
    let b := reflect (bounds d) (2 * i)
    (halfAngle b.1, halfAngle b.2 + 1)

private def entry (i : ℕ) : ℤ × ℤ :=
  reflect (bounds 6) (if i ≤ 128 then i else 256 - i)

private noncomputable def angle (i : ℕ) : ℝ := Real.pi * i / 128

private def valid (i : ℕ) (b : ℤ × ℤ) : Prop :=
  (b.1 : ℝ) ≤ scale * Real.cos (angle i) ∧ scale * Real.cos (angle i) ≤ (b.2 : ℝ)

private theorem reflect_valid {f : ℕ → ℤ × ℤ} (hf : ∀ i ≤ 64, valid i (f i))
    (i : ℕ) (hi : i ≤ 128) : valid i (reflect f i) := by
  rw [reflect]
  split
  next h => exact hf i h
  next h =>
    have he : angle i = Real.pi - angle (128 - i) := by
      unfold angle
      rw [Nat.cast_sub hi]
      push_cast
      ring
    have hv := hf (128 - i) (by omega)
    unfold valid at hv ⊢
    simp only [flipBounds, Int.cast_neg, he, Real.cos_pi_sub, mul_neg]
    exact ⟨neg_le_neg hv.2, neg_le_neg hv.1⟩

private theorem sqrt_limits (a : ℤ) :
    ((a.toNat.sqrt : ℝ) ^ 2 ≤ max (a : ℝ) 0) ∧
    (a : ℝ) ≤ ((a.toNat.sqrt : ℝ) + 1) ^ 2 := by
  have h : (a.toNat : ℝ) = max (a : ℝ) 0 := by
    by_cases ha : 0 ≤ a
    · rw [max_eq_left (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
      exact_mod_cast Int.toNat_of_nonneg ha
    · rw [max_eq_right (by exact_mod_cast le_of_not_ge ha : (a : ℝ) ≤ 0),
        Int.toNat_of_nonpos (le_of_not_ge ha), Nat.cast_zero]
  constructor
  · rw [← h, sq]
    exact_mod_cast Nat.sqrt_le a.toNat
  · refine (le_max_left (a : ℝ) 0).trans ?_
    rw [← h]
    exact_mod_cast (Nat.lt_succ_sqrt' a.toNat).le

private theorem half_valid (x : ℝ) (hx : 0 ≤ x) (a b : ℤ)
    (hl : (a : ℝ) ≤ scale * (2 * x ^ 2 - 1))
    (hu : (scale : ℝ) * (2 * x ^ 2 - 1) ≤ b) :
    (halfAngle a : ℝ) ≤ scale * x ∧ (scale : ℝ) * x ≤ ((halfAngle b + 1 : ℤ) : ℝ) := by
  have he : ((scale : ℝ) * x) ^ 2 =
      ((scale : ℝ) + scale * (2 * x ^ 2 - 1)) * 2 ^ 99 := by
    norm_num [scale]
    ring
  have hp : 0 ≤ (scale : ℝ) := by norm_num [scale]
  unfold halfAngle
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg hp hx)
    refine (sqrt_limits ((scale + a) * 2 ^ 99)).1.trans (max_le ?_ (sq_nonneg _))
    rw [he]
    push_cast
    linarith only [hl]
  · apply le_of_sq_le_sq _ (by positivity)
    refine le_trans ?_ (sqrt_limits ((scale + b) * 2 ^ 99)).2
    rw [he]
    push_cast
    linarith only [hu]

private theorem quadrant_nonneg (i : ℕ) (hi : i ≤ 64) : 0 ≤ Real.cos (angle i) := by
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · exact le_trans (by linarith [Real.pi_pos]) (show 0 ≤ angle i by unfold angle; positivity)
  · have h : (i : ℝ) ≤ 64 := by exact_mod_cast hi
    unfold angle
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

private theorem bounds_valid (d i : ℕ) (hi : i ≤ 64) : valid i (bounds d i) := by
  induction d generalizing i with
  | zero =>
    rw [bounds]
    split
    next h => simp [valid, angle, h]
    next =>
      split
      next h =>
        have he : angle 64 = Real.pi / 2 := by unfold angle; push_cast; ring
        simp [valid, h, he]
      next =>
        have hp : (0 : ℝ) ≤ scale := by norm_num [scale]
        exact ⟨by simpa using mul_nonneg hp (quadrant_nonneg i hi), mul_le_of_le_one_right hp (Real.cos_le_one _)⟩
  | succ d ih =>
    have h := reflect_valid (f := bounds d) ih (2 * i) (by omega)
    have he : angle (2 * i) = 2 * angle i := by unfold angle; push_cast; ring
    unfold valid at h
    rw [he, Real.cos_two_mul] at h
    rw [bounds]
    exact half_valid _ (quadrant_nonneg i hi) _ _ h.1 h.2

private theorem entry_valid (i : Fin 256) : valid i.val (entry i.val) := by
  rw [entry]
  split
  next h => exact reflect_valid (bounds_valid 6) i.val h
  next h =>
    have hv := reflect_valid (bounds_valid 6) (256 - i.val) (by omega)
    have he : angle (256 - i.val) = 2 * Real.pi - angle i.val := by
      unfold angle
      rw [Nat.cast_sub i.isLt.le]
      push_cast
      ring
    unfold valid at hv
    rw [he, Real.cos_two_pi_sub] at hv
    exact hv

private theorem certified : ∀ i : Fin 256,
    let z := (cosTable[i.val]?).getD 0
    (z - 1) * 2 ^ 52 ≤ (entry i.val).1 ∧ (entry i.val).2 ≤ (z + 1) * 2 ^ 52 := by
  decide +kernel

private theorem from_interval (x : ℝ) (z a b : ℤ)
    (hl : (z - 1) * 2 ^ 52 ≤ a) (hu : b ≤ (z + 1) * 2 ^ 52)
    (h : (a : ℝ) ≤ scale * x ∧ (scale : ℝ) * x ≤ b) :
    |(z : ℝ) - (2 : ℝ)^48 * x| ≤ 1 := by
  have hl' : ((z : ℝ) - 1) * 2 ^ 52 ≤ a := by exact_mod_cast hl
  have hu' : (b : ℝ) ≤ ((z : ℝ) + 1) * 2 ^ 52 := by exact_mod_cast hu
  norm_num [scale] at h
  rw [abs_le]
  constructor <;> linarith

theorem cosTable_error (i : Fin 256) :
    |(((cosTable[i.val]?).getD 0 : ℤ) : ℝ) - (2 : ℝ)^48 * Real.cos (Real.pi * i.val / 128)| ≤ 1 :=
  from_interval _ _ _ _ (certified i).1 (certified i).2 (entry_valid i)

end AkitaOriginal.Stock
