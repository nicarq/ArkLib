import Pool.RetryGate

namespace PooledCost.SeparateRetry

open Independent EventPlanes

theorem chord (t a b c d k : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hab : a ≤ b) (hdc : d ≤ c) (hac : k ≤ a*c) (hbd : k ≤ b*d) :
    k ≤ ((1-t)*a+t*b)*((1-t)*c+t*d) := by
  have hz := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc))
  linarith only [hz, mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hbd h0]

theorem divide (p x g c d k : ℚ) (hp : p ≤ 1) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (hd : 0 < d) (hg : k ≤ g*d) (h : p*(d-c) ≤ k*x) :
    p ≤ x*g+c/d := by
  rw [add_comm (x*g), ← sub_le_iff_le_add, le_div_iff₀ hd]
  linarith only [h, mul_le_mul_of_nonneg_right hg hx, mul_le_mul_of_nonneg_right hp hc]

theorem split {n : ℕ} (w u price : Fin n → ℚ) (x g : ℚ)
    (hs : x = ∑ i, u i) (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, u i ≤ w i) :
    x*g ≤ (∑ i, u i * price i) + ∑ i, w i * max (g-price i) 0 := by
  rw [hs, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ht := mul_le_mul_of_nonneg_left (le_max_left (g-price i) 0) (hu i)
  have hh := mul_le_mul_of_nonneg_right (hw i) (le_max_right (g-price i) 0)
  linarith only [ht, hh]

theorem clip (p a b : ℚ) (hp : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : p ≤ a+b) : p ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h1|h1
  · rw [min_eq_left h1]
    exact hp.trans (le_add_of_nonneg_right (le_min (by norm_num) hb))
  rw [min_eq_right h1]
  rcases le_total 1 b with h2|h2
  · rw [min_eq_left h2]
    exact hp.trans (le_add_of_nonneg_left ha)
  rwa [min_eq_right h2]

theorem combine {n : ℕ} (w : Raw n) (p x y : Fin n → ℚ) (joint : ℚ)
    (earlier : joint ≤ 1/10^9 + 200/199 * (1/65536 + mean w p))
    (bounds : ∀ i, p i ≤ x i + y i) :
    joint ≤ 1/10^9 + 200/199 * (1/65536 + mean w x + mean w y) := by
  have a := average_le w bounds
  rw [mean_add] at a
  linarith only [a, earlier]

theorem sufficient (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (fee : 10^9 * (x+y) ≤ 3964740) : joint ≤ 1/250 := by
  linarith only [bound, fee]

theorem image (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1562236) (score : 10^9*y ≤ 2402504) : joint ≤ 1/250 :=
  sufficient joint x y bound (by linarith only [response, score])

theorem reference (joint x y : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + x + y))
    (response : 10^9*x ≤ 1562236) (score : 10^9*y ≤ 1526961) :
    10^9 * joint ≤ 3120058 := by
  linarith only [bound, response, score]

end PooledCost.SeparateRetry
