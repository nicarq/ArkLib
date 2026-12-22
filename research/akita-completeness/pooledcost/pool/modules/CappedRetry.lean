import Pool.ColumnRetry

namespace PooledCost.CappedRetry

open Independent EventPlanes

variable {n m : ℕ}

def lowRate : ℚ := 1345^3 / (632^3 * 5362^4)
def highRate : ℚ := 1345^3 / (713^3 * 5362^4)

theorem split (x y : ℚ) :
    (x + y)^4 / 5362^4 ≤ lowRate * x^4 + highRate * y^4 := by
  have a : (x + y)^2 ≤ 1345 * (x^2 / 632 + y^2 / 713) := by
    nlinarith only [sq_nonneg (713 * x - 632 * y)]
  have b : (x^2 / 632 + y^2 / 713)^2 ≤ 1345 * (x^4 / 632^3 + y^4 / 713^3) := by
    nlinarith only [sq_nonneg (713^2 * x^2 - 632^2 * y^2)]
  have c := mul_self_le_mul_self (sq_nonneg _) a
  unfold lowRate highRate
  linarith only [b, c]

def offer (w : Raw n) (d : Fin n → ℚ) :=
  min 1 (lowRate * mean w (fun j => max (d j - 2034) 0 ^ 4))

theorem mask (w : Raw n) (d H z : Fin n → ℚ) (p : ℚ) (hp : p ≤ 1)
    (hz : ∀ j, 0 ≤ z j) (hH : ∀ j, H j ≤ 966 + z j)
    (price : p ≤ 1/65536 + mean w (fun j => max (d j + H j - 3000) 0 ^ 4) / 5362^4) :
    p ≤ 1/65536 + offer w d + highRate * mean w (fun j => z j ^ 4) := by
  have pt (j : Fin n) : max (d j + H j - 3000) 0 ≤ max (d j - 2034) 0 + z j := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (hz j))
    linarith only [hH j, le_max_left (d j - 2034) 0]
  have point (j : Fin n) :
      (1/5362^4) * max (d j + H j - 3000) 0 ^ 4 ≤
        lowRate * max (d j - 2034) 0 ^ 4 + highRate * z j ^ 4 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_right _ _) (pt j) 4) (by norm_num)).trans
      (split _ _)
  have main := average_le w point
  rw [mean_scale, mean_add, mean_scale, mean_scale] at main
  have nonneg := (mean_const w 0).symm.le.trans
    (average_le w (g := fun j => z j ^ 4) fun j => pow_nonneg (hz j) 4)
  unfold offer highRate
  rcases le_total 1 (lowRate * mean w (fun j => max (d j - 2034) 0 ^ 4)) with h|h
  · rw [min_eq_left h]
    linarith only [hp, nonneg]
  · rw [min_eq_right h]
    unfold highRate at main
    linarith only [main, price]

theorem charge (w : Raw m) (law : Fin m → Raw n) (d z : Fin m → Fin n → ℚ)
    (p : Fin m → ℚ) (joint : ℚ)
    (transfer : joint ≤ 205/10^12 + 1000421/995000 * mean w p)
    (prices : ∀ a, p a ≤ 1/65536 + offer (law a) (d a) +
      highRate * mean (law a) (fun j => z a j ^ 4))
    (high : mean w (fun a => mean (law a) (fun j => z a j ^ 4)) ≤ 713^4) :
    joint ≤ 205/10^12 + 1000421/995000 * (1/65536 +
      mean w (fun a => offer (law a) (d a)) + 1345^3 * 713 / 5362^4) := by
  have h := average_le w prices
  rw [mean_add, mean_add, mean_const, mean_scale] at h
  unfold highRate at h
  linarith only [transfer, high, h]

theorem threshold (joint raw : ℚ)
    (bound : joint ≤ 205/10^12 + 1000421/995000 * (1/65536 + raw + 1345^3 * 713 / 5362^4))
    (test : 10^9 * raw ≤ 1864372) : joint ≤ 1/250 := by
  linarith only [bound, test]

theorem subevent (joint : ℚ)
    (bound : joint ≤ 205/10^12 + 1000421/995000 * (1/65536 + 1/500)) :
    10^9 * joint ≤ 2026239 := by
  linarith only [bound]

theorem remainder (joint raw : ℚ)
    (bound : joint ≤ 205/10^12 + 1000421/995000 * (1/65536 + 1/500 + raw))
    (test : 10^9 * raw ≤ 1963066) : joint ≤ 1/250 := by
  linarith only [bound, test]

end PooledCost.CappedRetry
