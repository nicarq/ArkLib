import Mathlib

open Finset

namespace AkitaMajorization

variable {n : ℕ} {x y a : ℕ → ℝ}

theorem sum_support (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ)
    (hprefix : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (nonneg : ∀ i < n, 0 ≤ s i) (decreasing : AntitoneOn s (Set.Iio n))
    (support : ∀ i < n, f i (x i) + (y i - x i) * s i ≤ f i (y i)) :
    ∑ i ∈ range n, f i (x i) ≤ ∑ i ∈ range n, f i (y i) := by
  let w (i : ℕ) := max 0 (s i)
  have hw : 0 ≤ w := fun i => le_max_left _ _
  have hw' : AntitoneOn w (Set.Iio n) := fun _ hi _ hj h =>
    max_le_max le_rfl (decreasing hi hj h)
  have hsum : 0 ≤ ∑ i ∈ range n, (y i - x i) * w i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (sum_mul_le_sum_mul_of_sum_range_le hprefix hw hw')
  refine (le_add_of_nonneg_right hsum).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  simpa only [w, max_eq_right (nonneg i (mem_range.mp hi))] using support i (mem_range.mp hi)

theorem sum_excess (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ)
    (hprefix : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (values : AntitoneOn (fun i => f i (x i)) (Set.Iio n))
    (nonneg : ∀ i < n, 0 ≤ s i) (decreasing : AntitoneOn s (Set.Iio n))
    (support : ∀ i < n, f i (x i) + (y i - x i) * s i ≤ f i (y i)) :
    ∑ i ∈ range n, max 0 (f i (x i) - 1) ≤ ∑ i ∈ range n, max 0 (f i (y i) - 1) := by
  let d (i : ℕ) := if 1 < f i (x i) then s i else 0
  refine sum_support (fun i t => max 0 (f i t - 1)) d hprefix ?_ ?_ ?_
  · intro i hi
    exact ite_nonneg (nonneg i hi) le_rfl
  · intro i hi j hj hij
    by_cases h : 1 < f j (x j)
    · have h' : 1 < f i (x i) := h.trans_le (values hi hj hij)
      simpa only [d, ite_eq_left h, ite_eq_left h'] using decreasing hi hj hij
    · rw [show d j = 0 from ite_eq_right h]
      exact ite_nonneg (nonneg i hi) le_rfl
  · intro i hi
    by_cases h : 1 < f i (x i)
    · rw [show d i = s i from ite_eq_left h, max_eq_right (sub_nonneg.mpr h.le)]
      exact (by linarith only [support i hi] : _ ≤ f i (y i) - 1).trans (le_max_right _ _)
    · rw [show d i = 0 from ite_eq_right h, max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),
        mul_zero, add_zero]
      exact le_max_left _ _

theorem fourth_support (u v : ℝ) : u ^ 4 + (v - u) * (4 * u ^ 3) ≤ v ^ 4 := by
  have h : 0 ≤ (v - u) ^ 2 * ((v + u) ^ 2 + 2 * u ^ 2) := by positivity
  linarith only [h]

theorem sum_fourth_excess
    (hprefix : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (ha : ∀ i < n, 0 ≤ a i) (hx : ∀ i < n, 0 ≤ x i)
    (da : AntitoneOn a (Set.Iio n)) (dx : AntitoneOn x (Set.Iio n)) :
    ∑ i ∈ range n, max 0 (a i * x i ^ 4 - 1) ≤ ∑ i ∈ range n, max 0 (a i * y i ^ 4 - 1) := by
  refine sum_excess (fun i t => a i * t ^ 4) (fun i => a i * (4 * x i ^ 3))
    hprefix ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    exact mul_le_mul (da hi hj hij) (pow_le_pow_left₀ (hx j hj) (dx hi hj hij) 4)
      (pow_nonneg (hx j hj) _) (ha i hi)
  · intro i hi
    exact mul_nonneg (ha i hi) (mul_nonneg (by norm_num) (pow_nonneg (hx i hi) _))
  · intro i hi j hj hij
    exact mul_le_mul (da hi hj hij)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx j hj) (dx hi hj hij) 3) (by norm_num))
      (mul_nonneg (by norm_num) (pow_nonneg (hx j hj) _)) (ha i hi)
  · intro i hi
    linarith only [mul_le_mul_of_nonneg_left (fourth_support (x i) (y i)) (ha i hi)]

theorem reciprocal_support {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u⁻¹ + (u - v) * (u⁻¹) ^ 2 ≤ v⁻¹ := by
  field_simp
  linarith only [sq_nonneg (u - v)]

theorem sum_reciprocal_fourth_excess {k : ℝ}
    (hprefix : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (ha : ∀ i < n, 0 ≤ a i) (hx : ∀ i < n, x i < k) (hy : ∀ i < n, y i < k)
    (da : AntitoneOn a (Set.Iio n)) (dx : AntitoneOn x (Set.Iio n)) :
    ∑ i ∈ range n, max 0 (a i / (k - x i) ^ 4 - 1) ≤
      ∑ i ∈ range n, max 0 (a i / (k - y i) ^ 4 - 1) := by
  have d : AntitoneOn (fun i => (k - x i)⁻¹) (Set.Iio n) := by
    intro i hi j hj hij
    exact inv_anti₀ (sub_pos.mpr (hx i hi)) (sub_le_sub_left (dx hi hj hij) k)
  have e : ∀ i < n, 0 ≤ (k - x i)⁻¹ := fun i hi => inv_nonneg.mpr (sub_nonneg.mpr (hx i hi).le)
  simp_rw [div_eq_mul_inv, ← inv_pow]
  refine sum_fourth_excess (x := fun i => (k - x i)⁻¹) (y := fun i => (k - y i)⁻¹)
    ?_ ha e da d
  intro m hm
  refine sum_support (fun _ t => (k - t)⁻¹) (fun i => ((k - x i)⁻¹) ^ 2)
    (fun t ht => hprefix t (ht.trans hm)) (fun i _ => sq_nonneg _) ?_ ?_
  · intro i hi j hj hij
    exact pow_le_pow_left₀ (e j (lt_of_lt_of_le hj hm))
      (d (lt_of_lt_of_le hi hm) (lt_of_lt_of_le hj hm) hij) _
  · intro i hi
    have hi' := hi.trans_le hm
    simpa only [sub_sub_sub_cancel_left] using
      reciprocal_support (sub_pos.mpr (hx i hi')) (sub_pos.mpr (hy i hi'))

theorem sum_ratio_fourth_excess {z w : ℕ → ℝ} {k : ℝ}
    (px : ∀ m ≤ n, ∑ i ∈ range m, x i ≤ ∑ i ∈ range m, y i)
    (pz : ∀ m ≤ n, ∑ i ∈ range m, z i ≤ ∑ i ∈ range m, w i)
    (ha : ∀ i < n, 0 ≤ a i) (hx : ∀ i < n, 0 ≤ x i) (hy : ∀ i < n, 0 ≤ y i)
    (hz : ∀ i < n, z i < k) (hw : ∀ i < n, w i < k)
    (da : AntitoneOn a (Set.Iio n)) (dx : AntitoneOn x (Set.Iio n))
    (dy : AntitoneOn y (Set.Iio n)) (dz : AntitoneOn z (Set.Iio n)) :
    ∑ i ∈ range n, max 0 (a i * (x i / (k - z i)) ^ 4 - 1) ≤
      ∑ i ∈ range n, max 0 (a i * (y i / (k - w i)) ^ 4 - 1) := by
  have left : AntitoneOn (fun i => a i / (k - z i) ^ 4) (Set.Iio n) := by
    intro i hi j hj hij
    have pos := sub_pos.mpr (hz i hi)
    exact div_le_div₀ (ha i hi) (da hi hj hij) (pow_pos pos _)
      (pow_le_pow_left₀ pos.le (sub_le_sub_left (dz hi hj hij) k) _)
  have right : AntitoneOn (fun i => a i * y i ^ 4) (Set.Iio n) := by
    intro i hi j hj hij
    exact mul_le_mul (da hi hj hij) (pow_le_pow_left₀ (hy j hj) (dy hi hj hij) 4)
      (pow_nonneg (hy j hj) _) (ha i hi)
  have num := sum_fourth_excess px (fun i hi =>
    div_nonneg (ha i hi) (pow_nonneg (sub_nonneg.mpr (hz i hi).le) 4)) hx left dx
  have den := sum_reciprocal_fourth_excess pz (fun i hi =>
    mul_nonneg (ha i hi) (pow_nonneg (hy i hi) 4)) hz hw right dz
  simp only [div_mul_eq_mul_div] at num
  simpa only [div_pow, ← mul_div_assoc] using num.trans den

theorem exchange {x X y Y : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) (hy : 0 ≤ y) (hY : y ≤ Y) :
    max 0 (X * y - 1) + max 0 (x * Y - 1) ≤
      max 0 (X * Y - 1) + max 0 (x * y - 1) := by
  by_cases h : X * y ≤ 1
  · rw [max_eq_left (sub_nonpos.mpr h), zero_add]
    exact (max_le_max le_rfl (sub_le_sub_right
      (mul_le_mul_of_nonneg_right hX (hy.trans hY)) 1)).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  by_cases g : x * Y ≤ 1
  · rw [max_eq_left (sub_nonpos.mpr g), add_zero]
    exact (max_le_max le_rfl (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hY (hx.trans hX)) 1)).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),
    max_eq_right (sub_nonneg.mpr (le_of_not_ge g))]
  refine le_trans ?_ (add_le_add (le_max_right (0 : ℝ) (X * Y - 1))
    (le_max_right 0 (x * y - 1)))
  linarith only [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]

end AkitaMajorization
