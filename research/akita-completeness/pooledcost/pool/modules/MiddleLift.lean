import Pool.ColexOffset

namespace PooledCost.MiddleLift

open Independent
variable {n m : ℕ}

def physical (i u j : ℕ) := 48 * ((16768+11*i+u)%256) + 16+j

theorem channel (i u j : ℕ) (hj : j < 16) :
    physical i u j < 12288 ∧ physical i u j / 16 % 3 = 1 ∧
    physical i u j % 1024 = 16 * ((3*(16768+11*i+u)+1)%64)+j := by
  unfold physical
  omega

theorem packing (x y : ℚ) :
    (2*max (x*y) 0) ≤ x^2+y^2 := by
  rcases le_total (x*y) 0 with h|h
  · rw [max_eq_right h]
    linarith only [sq_nonneg x, sq_nonneg y]
  · rw [max_eq_left h]
    nlinarith only [sq_nonneg (x-y)]

theorem weighted_hinge (w : Raw m) (x : Fin m → ℚ) (t : ℚ) :
    max (224 * mean w x - t) 0 ≤ mean w (fun i => max (224*x i - t) 0) := by
  have h : mean w (fun i => 224*x i + (-t)) = 224 * mean w x - t := by
    rw [mean_add,mean_scale,mean_const,sub_eq_add_neg]
  rw [← h]
  refine max_le (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by simpa only [sub_eq_add_neg] using (le_max_left (224*x i - t) 0)) (w.nonneg i)) ?_
  exact Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (le_max_right _ _)

theorem bridge (w : Raw n) (e u v z : Fin n → ℚ) (a b c d r U V Z : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ i, e i ≤ a + b * u i + c * v i + d * z i)
    (hu : mean w u ≤ U) (hv : mean w v ≤ V) (hz : mean w z ≤ Z)
    (selection : r ≤ (1003291/1000000) * mean w e) :
    r ≤ (1003291/1000000) * (a + b*U + c*V + d*Z) := by
  have h₁ : mean w e ≤ mean w (fun i => a + b * u i + c * v i + d * z i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)
  rw [mean_add,mean_add,mean_add,mean_const,mean_scale,mean_scale,mean_scale] at h₁
  linarith only [selection,h₁,mul_le_mul_of_nonneg_left hu hb,
    mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_left hz hd]

theorem one_slot (w : Raw n) (e u v z : Fin n → ℚ) (r : ℚ)
    (h : ∀ i, e i ≤ 4928 + 7168*u i + 1792*v i + 448*z i)
    (hu : mean w u ≤ 199532/10^6) (hv : mean w v ≤ 41406/10^6)
    (hz : mean w z ≤ 227627/10^6)
    (selection : r ≤ (1003291/1000000) * mean w e) :
    r ≤ 6556 :=
  (bridge w e u v z _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    h hu hv hz selection).trans (by norm_num)

theorem two_slots (w : Raw n) (e u v z : Fin n → ℚ) (r : ℚ)
    (h : ∀ i, e i ≤ 4928 + 7168*u i + 1792*v i + 448*z i)
    (hu : mean w u ≤ 56475/10^6) (hv : mean w v ≤ 9787/10^6)
    (hz : mean w z ≤ 168238/10^6)
    (selection : r ≤ (1003291/1000000) * mean w e) :
    r ≤ 5444 :=
  (bridge w e u v z _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    h hu hv hz selection).trans (by norm_num)

end PooledCost.MiddleLift
