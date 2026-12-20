import Local

open Finset

namespace AkitaCollective

theorem column (v i b r : ℝ) (individual : v ≤ i*r) (pooled : v ≤ b*r) :
    v ≤ min i b * r := by
  rcases le_total i b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem conservation {ι : Type*} [Fintype ι] (i b : ι → ℝ) (m d z : ℝ)
    (budget : ∑ j, i j ≤ m + d + z) :
    ∑ j, min (i j) (b j) ≤ m + d + (z - ∑ j, max 0 (i j - b j)) := by
  have eq : ∑ j, min (i j) (b j) = ∑ j, (i j - max 0 (i j - b j)) := by
    refine sum_congr rfl (fun j _ => ?_)
    rcases le_total (i j) (b j) with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), sub_sub_cancel]
  rw [eq, sum_sub_distrib]
  linarith

theorem sourceMark {ι : Type*} [Fintype ι] (w r : ι → ℝ) (y k a b u : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hb : 0 ≤ b)
    (line : (k-a*(∑ j, w j))*y ≤ b*(∑ j, w j*r j)+u) :
    (k-a*(∑ j, w j))*y ≤ b*(∑ j, w j)+(b*(∑ j, w j*max 0 (r j-1))+u) := by
  have h : (∑ j, w j*r j) ≤ (∑ j, w j) + (∑ j, w j*max 0 (r j-1)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun j _ => ?_)
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (r j-1)) (hw j)]
  linarith only [line, mul_le_mul_of_nonneg_left h hb]

theorem increasing (p c x y : ℝ) (hc : 3/500 ≤ c)
    (hx : -(1/4) ≤ x) (hxy : x ≤ y) : cost p c x ≤ cost p c y := by
  have slope : 0 ≤ c*(1+8/3*x)+10*x^7 := by
    have low : -(1/4:ℝ)^7 ≤ x^7 := by
      rcases le_total 0 x with h|h
      · linarith only [show 0 ≤ x^7 by positivity]
      · linarith only [pow_le_pow_left₀ (neg_nonneg.mpr h) (show -x ≤ 1/4 by linarith) 7]
    linarith only [low, hc, mul_le_mul_of_nonneg_left hx (show 0 ≤ c by linarith)]
  unfold cost
  linarith only [mul_nonneg slope (sub_nonneg.mpr hxy),
    mul_nonneg (show 0 ≤ c by linarith) (sq_nonneg (y-x)), sq_nonneg (y^4-x^4),
    mul_nonneg (show 0 ≤ x^4 by positivity) (sq_nonneg (y^2-x^2)),
    mul_nonneg (show 0 ≤ x^6 by positivity) (sq_nonneg (y-x))]

theorem alternative (y known pool parts u : ℝ) (hk : 0 ≤ known) (hu : 0 ≤ u)
    (hy : y ≤ 1) (a : y ≤ known+pool+u) (b : y ≤ known+parts+u) :
    y ≤ known + min 1 (min pool parts) + u := by
  have h : y-known-u ≤ min 1 (min pool parts) :=
    le_min (by linarith) (le_min (by linarith) (by linarith))
  linarith

end AkitaCollective
