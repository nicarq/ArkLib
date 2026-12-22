import Pool.PointBox

namespace PooledCost.AdaptiveCount

theorem branches (z T : ℚ) (hz : 0 ≤ z) (ht : 1 ≤ T)
    (balance : 3*(z*T+1) ≤ (1+2*z)*T)
    (W : ℕ → ℕ → ℚ)
    (done : ∀ d, W 0 d ≤ 1)
    (constant : ∀ n, W (n+1) 0 ≤ (1+2*z)*W n 0)
    (step : ∀ n d, W (n+1) (d+1) ≤
      max ((1+2*z)*W n (d+1)) (3*(z*W n (d+1)+W n d))) (n d : ℕ) :
    W n d ≤ T^d * (1+2*z)^n := by
  have t := le_trans (show (0 : ℚ) ≤ 1 from zero_le_one) ht
  have a : 0 ≤ 1+2*z := by linarith only [hz]
  induction n generalizing d with
  | zero =>
    rw [pow_zero,mul_one]
    exact (done d).trans (one_le_pow₀ ht)
  | succ n ih =>
    cases d with
    | zero =>
      refine (constant n).trans ?_
      calc
        _ ≤ (1+2*z)*(T^0 * (1+2*z)^n) := mul_le_mul_of_nonneg_left (ih 0) a
        _ = _ := by ring
    | succ d =>
      refine (step n d).trans (max_le ?_ ?_)
      · refine (mul_le_mul_of_nonneg_left (ih (d+1)) a).trans_eq ?_
        ring
      · calc
          _ ≤ 3*(z*(T^(d+1) * (1+2*z)^n) + T^d * (1+2*z)^n) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left (ih (d+1)) hz) (ih d)) (by norm_num)
          _ = (3*(z*T+1))*(T^d*(1+2*z)^n) := by ring
          _ ≤ ((1+2*z)*T)*(T^d*(1+2*z)^n) :=
            mul_le_mul_of_nonneg_right balance (mul_nonneg (pow_nonneg t _) (pow_nonneg a _))
          _ = _ := by ring

theorem seed (W : ℕ → ℕ → ℚ)
    (done : ∀ d, W 0 d ≤ 1)
    (constant : ∀ n, W (n+1) 0 ≤ (1+2*(9/100))*W n 0)
    (step : ∀ n d, W (n+1) (d+1) ≤
      max ((1+2*(9/100))*W n (d+1)) (3*(9/100*W n (d+1)+W n d))) :
    W 4816 251 ≤ (300/91)^251 * (1+2*(9/100))^4816 := by
  exact branches (9/100) (300/91) (by norm_num) (by norm_num)
    (by norm_num) W done constant step 4816 251

theorem erasures (n r : ℕ) (active : 2960 ≤ n) (deleted : r ≤ 66440) :
    1000*14003 + 3000*n + 61*r ≤ 9100*n := by
  omega

theorem pair (a b : ℕ) (first : a ≤ 26) (second : b + (a-14) < 40) :
    199 ≤ (126-max a 14)+(126-max b 14) := by
  omega

end PooledCost.AdaptiveCount
