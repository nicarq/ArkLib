import Pool.ColumnRetry

namespace PooledCost.HighPairAssembly

open Independent EventPlanes

variable {n : ℕ}

theorem split (x y a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (a*b)^3 * (x+y)^4 ≤ (a+b)^3 * (b^3 * x^4 + a^3 * y^4) := by
  have h : a*b * (x+y)^2 ≤ (a+b)*(b*x^2 + a*y^2) := by
    linarith only [sq_nonneg (b*x - a*y)]
  have k : a*b * (b*x^2 + a*y^2)^2 ≤ (a+b)*(b^3*x^4 + a^3*y^4) := by
    linarith only [sq_nonneg (b^2*x^2 - a^2*y^2)]
  have h2 := mul_self_le_mul_self (mul_nonneg (mul_pos ha hb).le (sq_nonneg _)) h
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_pos ha hb).le,
    mul_le_mul_of_nonneg_left k (sq_nonneg (a+b))]

theorem combine (w : Raw n) (X Y : Fin n → ℚ) {a b t u : ℚ}
    (ha : 0 < a) (hb : 0 < b)
    (hx : mean w (fun i => max (X i - t) 0 ^ 4) ≤ a^4)
    (hy : mean w (fun i => max (Y i - u) 0 ^ 4) ≤ b^4) :
    mean w (fun i => max (X i + Y i - (t+u)) 0 ^ 4) ≤ (a+b)^4 := by
  have bound (i : Fin n) :
      (a*b)^3 * max (X i + Y i - (t+u)) 0 ^ 4 ≤ (a+b)^3 *
        (b^3 * max (X i - t) 0 ^ 4 + a^3 * max (Y i - u) 0 ^ 4) := by
    have h : max (X i + Y i - (t+u)) 0 ≤ max (X i - t) 0 + max (Y i - u) 0 := by
      refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
      linarith only [le_max_left (X i - t) 0, le_max_left (Y i - u) 0]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) h 4)
      (pow_pos (mul_pos ha hb) 3).le).trans (split _ _ a b ha hb)
  have h := average_le w bound
  simp only [mean_scale, mean_add] at h
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ha hb) 3)
  have g := add_le_add (mul_le_mul_of_nonneg_left hx (pow_pos hb 3).le)
    (mul_le_mul_of_nonneg_left hy (pow_pos ha 3).le)
  linarith only [h, mul_le_mul_of_nonneg_left g (pow_pos (add_pos ha hb) 3).le]

theorem layouts (moment : ℚ)
    (cells : 512 * 10^4 * moment ≤
      64*3367^4 + 240*3426^4 + 24*3717^4 + 88*3403^4 +
      16*3483^4 + 16*3334^4 + 64*3252^4) :
    moment ≤ 341^4 := by linarith only [cells]

theorem column (w : Raw n) (d H : Fin n → ℚ)
    (high : mean w (fun j => max (H j - 900) 0 ^ 4) ≤ 341^4)
    (other : mean w (fun j => max (d j - 2100) 0 ^ 4) ≤ 864^4) :
    mean w (fun j => max (d j + H j - 3000) 0 ^ 4) ≤ 1205^4 := by
  rw [show (3000:ℚ) = 2100+900 by norm_num, show (1205:ℚ) = 864+341 by norm_num]
  exact combine w d H (a := 864) (b := 341) (by norm_num) (by norm_num) other high

end PooledCost.HighPairAssembly
