import Pool.BridgePrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace PooledCost.SparseResponse

open Independent EventPlanes

theorem tangent (z x : ℚ) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    z^6 + 6*z^5*(x-z) ≤ x^6 := by
  have h : 0 ≤ (x-z)^2 * (x^4 + 2*x^3*z + 3*x^2*z^2 + 4*x*z^3 + 5*z^4) := by
    positivity
  linarith only [h]

theorem split (x y t a c K : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (hu : t < 1) (ha : 0 ≤ a)
    (hc : a ≤ c * (1-t)^5) (hk : a ≤ K * t^5) :
    a*(x+y)^6 ≤ c*x^6 + K*y^6 := by
  have hs := sub_pos.mpr hu
  have left := tangent (x+y) (x/(1-t)) (add_nonneg hx hy) (div_nonneg hx hs.le)
  have right := tangent (x+y) (y/t) (add_nonneg hx hy) (div_nonneg hy ht.le)
  have lift : (x+y)^6 ≤ (1-t)*(x/(1-t))^6 + t*(y/t)^6 := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left left hs.le)
      (mul_le_mul_of_nonneg_left right ht.le))
    apply le_of_eq
    field_simp
    ring
  have term (v s k : ℚ) (hv : 0 < v) (h : a ≤ k*v^5) :
      a*(v*(s/v)^6) ≤ k*s^6 := by
    have h6 := mul_le_mul_of_nonneg_right h (show 0 ≤ s^6 by positivity)
    rw [show a*(v*(s/v)^6) = a*s^6/v^5 by field_simp]
    rw [div_le_iff₀ (pow_pos hv 5)]
    linarith only [h6]
  refine (mul_le_mul_of_nonneg_left lift ha).trans ?_
  rw [mul_add]
  exact add_le_add (term _ _ _ hs hc) (term _ _ _ ht hk)

theorem charged (l m h o x t a c K : ℚ) (ht : 0 < t) (hu : t < 1)
    (ha : 0 ≤ a) (hc : a ≤ c * (1-t)^5) (hk : a ≤ K * t^5) :
    a * max (l+m+h+o-19864) 0 ^ 6 ≤
    c * max (x+h+o-19864) 0 ^ 6 + K * max (l+m-x) 0 ^ 6 := by
  have hb : max (l+m+h+o-19864) 0 ≤ max (x+h+o-19864) 0 + max (l+m-x) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith only [le_max_left (x+h+o-19864) 0, le_max_left (l+m-x) 0]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hb 6) ha).trans
    (split _ _ _ _ _ _ (le_max_right _ _) (le_max_right _ _) ht hu ha hc hk)

theorem trim {n : ℕ} (w : Raw n) (z d : Fin n → ℚ) (p b : ℚ)
    (bound : p ≤ b + mean w (fun i => if d i ≤ 1 then z i else 1))
    (inside : ∀ i, d i ≤ 1 → z i ≤ d i) :
    p ≤ b + mean w (fun i => min 1 (d i)) := by
  refine bound.trans (add_le_add_right (average_le w ?_) _)
  intro i
  by_cases h : d i ≤ 1
  · rw [ite_eq_left h, min_eq_right h]
    exact inside i h
  rw [ite_eq_right h, min_eq_left (le_of_not_ge h)]

theorem occupied {n : ℕ} (u c : Fin n → ℚ) (total r : ℚ)
    (hr : 0 ≤ r) (lo : ∀ i, 0 ≤ u i) (hi : ∀ i, u i ≤ 1)
    (count : ∑ i, u i ≤ total) :
    ∑ i, c i * u i ≤ r * total + ∑ i, max (c i - r) 0 := by
  have cell (i : Fin n) : c i * u i ≤ r * u i + max (c i - r) 0 := by
    have d := mul_le_mul_of_nonneg_right (le_max_left (c i-r) 0) (lo i)
    have e := mul_le_mul_of_nonneg_left (hi i) (le_max_right (c i-r) 0)
    linarith only [d, e]
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => cell i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at b
  exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left count hr) _)

theorem budget (joint base image err : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + (base + 1000421/1000000 * err)
      + 841939/10^9 + image))
    (fees : 10^9 * (base + image) + 1000421000 * err ≤ 3122801) :
    joint ≤ 1/250 := by
  refine BridgePrice.sufficient joint (base + 1000421/1000000 * err)
    (841939/10^9) image bound (by norm_num) ?_
  linarith only [fees]

end PooledCost.SparseResponse
