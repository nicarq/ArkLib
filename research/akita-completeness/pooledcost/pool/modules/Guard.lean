import Pool.MaskComparison

namespace PooledCost.Mask

variable {n r : ℕ}

def tail (w : Raw r) (large : Fin r → Bool) : ℚ :=
  mean w (fun i => if large i then 1 else 0)

theorem two_levels (w : Raw r) (q : Fin r → ℚ) (large : Fin r → Bool)
    (u v : ℚ) (light : ∀ i, large i = false → q i ≤ u)
    (heavy : ∀ i, large i = true → q i ≤ v) :
    mean w q ≤ u + (v - u) * tail w large := by
  calc
    _ ≤ ∑ i, w.mass i * (u + (v - u) * (if large i then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
      cases e : large i with
      | true => simp only [ite_true, mul_one]; linarith [heavy i e]
      | false => simpa using light i e
    _ = _ := by
      unfold tail mean
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w.total, one_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem guard (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) (large : Fin r → Bool)
    (u : ℚ) (light : ∀ i, large i = false → q i ≤ u)
    (heavy : ∀ i, large i = true → q i ≤ scale - allowance h)
    (budget : u + (scale - allowance h - u) * tail w large ≤ credit h) :
    maskBill h w q = 0 := by
  have hq := (two_levels w q large u (scale - allowance h) light heavy).trans budget
  rw [maskBill, max_eq_right (sub_nonpos.mpr hq), mul_zero]

theorem common (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) (large : Fin r → Bool)
    (k rate v : ℚ) (hV : v ≤ V h) (hk : 0 ≤ k) (hk' : k ≤ beta)
    (hRate : 0 ≤ rate) (ht : tail w large ≤ rate)
    (value : k * v + (scale - (alpha + k) * v) * rate ≤ beta * v)
    (enabled : allowance h ≤ cutoff * scale)
    (light : ∀ i, large i = false → q i ≤ k * V h)
    (heavy : ∀ i, large i = true → q i ≤ scale - allowance h) :
    maskBill h w q = 0 := by
  apply guard h w q large _ light heavy
  have m := mul_le_mul_of_nonneg_left hV (show 0 ≤ beta - k by linarith)
  have t := mul_le_mul_of_nonneg_left hV (show 0 ≤ alpha + k by
    exact add_nonneg (by norm_num [alpha]) hk)
  have step := mul_le_mul_of_nonneg_right t hRate
  have ceiling : (alpha + k) * V h ≤ scale := by
    have cut := mul_le_mul_of_nonneg_right hk' (RawCost.V_nonneg h)
    norm_num [allowance, cutoff, gap, scale, alpha, beta] at enabled cut ⊢
    linarith only [enabled, cut]
  have bound := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ceiling)
  unfold credit allowance
  linarith only [value, bound, m, step]

end PooledCost.Mask
