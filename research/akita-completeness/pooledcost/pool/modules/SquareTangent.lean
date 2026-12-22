import Pool.PriceScale

namespace PooledCost.SquareTangent

open Independent EventPlanes

def cubic (a b c d x : ℚ) : ℚ := a+b*x+c*x^2+d*x^3

theorem tangent (a b c d x t m : ℚ)
    (value : 0 < cubic a b c d t) (pos : 0 < m) (hd : 0 ≤ d)
    (slope : m * cubic a b c d t = 40*(b+2*c*t+3*d*t^2))
    (curve : 0 ≤ c+d*(3*t-20/m)) :
    1 + m*((x-t)/20) ≤ (cubic a b c d x / cubic a b c d t)^2 := by
  by_cases left : x ≤ t-20/m
  · refine le_trans ?_ (sq_nonneg _)
    have h : x-t ≤ -(20/m) := by linarith only [left]
    have y := mul_le_mul_of_nonneg_left h pos.le
    rw [mul_neg, mul_div_cancel₀ _ pos.ne'] at y
    linarith only [y]
  have lo : 0 ≤ c+d*(x+2*t) := by
    linarith only [curve, mul_le_mul_of_nonneg_left (le_of_not_ge left) hd]
  have tail : 0 ≤ cubic a b c d x-cubic a b c d t-(b+2*c*t+3*d*t^2)*(x-t) := by
    unfold cubic
    linarith only [mul_nonneg (sq_nonneg (x-t)) lo]
  rw [div_pow, le_div_iff₀ (pow_pos value 2)]
  linarith only [sq_nonneg (cubic a b c d x - cubic a b c d t), mul_nonneg value.le tail,
    congrArg (fun z => z * cubic a b c d t * (x-t)) slope]

theorem covered {n : ℕ} (w v e f : Fin n → ℚ) (m c C p : ℚ)
    (lo : 0 ≤ m) (hi : m ≤ 44) (mass : (∑ i, w i) ≤ 1)
    (base : 1-m*c ≤ p) (estimate : C ≤ ∑ i, (v i + e i))
    (positive : ∀ i, 0 ≤ e i)
    (prices : ∀ i, w i * (1-m*c) + m*v i ≤ f i) (large : c ≤ C) :
    1 ≤ p*(1-∑ i, w i) + ∑ i, (f i+44*e i) := by
  have b := BridgePrice.support w v e f 1 m (-c) 1 0 0 C p (m*c) lo hi mass
    (by linarith only [base]) estimate positive (fun i => by linarith only [prices i])
    (by linarith)
  linarith only [b, mul_le_mul_of_nonneg_left large lo]

theorem restrict {n : ℕ} (w : Raw n) (z u y : Fin n → ℚ) (r δ : ℚ)
    (positive : ∀ i, 0 ≤ u i)
    (survival : δ < mean w u → r * mean w u < mean w (fun i => u i*z i))
    (bound : mean w (fun i => u i*z i) ≤ mean w (fun i => u i*y i))
    (small : ∀ i, 0 < u i → y i ≤ r) :
    mean w u ≤ δ := by
  apply le_of_not_gt
  intro h
  have a : mean w (fun i => u i*y i) ≤ mean w (fun i => r*u i) := by
    apply average_le w
    intro i
    rw [mul_comm r]
    rcases (positive i).eq_or_lt with eq | lt
    · rw [← eq, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (small i lt) (positive i)
  rw [mean_scale] at a
  exact (survival h).not_ge (bound.trans a)

theorem joint (joint k : ℚ) (fee : 10^9*k ≤ 466044)
    (bound : joint ≤ 2307/10^9+k+200/199*(1/65536)) :
    10^9*joint ≤ 483687 := by
  linarith only [bound, fee]

theorem sufficient (joint k z : ℚ) (fee : 10^9*k ≤ 466044)
    (bound : joint ≤ 2307/10^9+k+200/199*(1/65536+1000421/10^6*z))
    (remaining : 10^9*z ≤ 3497259) :
    joint ≤ 1/250 := by
  linarith only [fee, bound, remaining]

end PooledCost.SquareTangent
