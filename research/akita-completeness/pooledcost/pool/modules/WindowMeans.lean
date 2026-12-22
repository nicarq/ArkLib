import Pool.ExhaustionMass

namespace PooledCost.WindowMeans

open Finset

theorem two (x h : ℚ) (pos : 0 < h) :
    x ≤ h / 2 + x^2 / (2*h) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*h)]
  linarith only [sq_nonneg (x-h)]

theorem four (x h : ℚ) (pos : 0 < h) :
    x ≤ 3*h / 4 + x^4 / (4*h^3) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*h^3)]
  linarith only [mul_nonneg (sq_nonneg (x-h)) (add_nonneg (sq_nonneg (x+h))
    (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (sq_nonneg h)))]

theorem adaptive {n k : ℕ} (w : Fin n → ℚ) (e : Fin n → Fin k → ℚ)
    (b : Fin k → ℚ) (z : Fin n → ℚ)
    (mass : ∀ i, 0 ≤ w i)
    (test : ∀ i, z i ≤ ∑ j, e i j)
    (control : ∀ j, ∑ i, w i * e i j ≤ b j) :
    ∑ i, w i * z i ≤ ∑ j, b j := by
  calc
    _ ≤ ∑ i, w i * ∑ j, e i j := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (test i) (mass i)
    _ = ∑ j, ∑ i, w i * e i j := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun j _ => control j

theorem residual (c y r t v : ℚ) (covered : c ≤ (157045/1000000)*v)
    (regular : y ≤ (20578655/1000000000)*v)
    (suffix : r ≤ (83961038/1000000000)*v)
    (opening : t ≤ (192600/1000000)*v) :
    c+y+r+t ≤ (454184693/1000000000)*v := by
  linarith

end PooledCost.WindowMeans
