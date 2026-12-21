import Pool.RawCost

namespace PooledCost.ClimbA

theorem discriminant (a m : ℚ) (ha : 0 < a) (lo : a / 500 ≤ m)
    (hi : m ≤ 97 / 1000 * a) :
    let t : ℚ := 225199389 / 10 ^ 9
    let c : ℚ := 37 / 15000
    (m * (a - m + t * m) - c * a * (a - m)) ^ 2 ≤ 4 * t * m ^ 2 * a * (a - m) := by
  intro t c
  let r : ℚ := 945204963 / 10 ^ 10
  let d := -(1 - t) ^ 2
  let e := -4 * t + 2 * (1 + c) * (1 - t) + 2 * r * d
  let f := 4 * t - (1 + c) ^ 2 - 2 * c * (1 - t) + 2 * r * e - r ^ 2 * d
  have hm : 0 ≤ m := by linarith
  have h1 : 0 ≤ d * m + (e - 2 / 5) * a := by
    dsimp [e, d, c, t, r]
    linarith only [hi, ha]
  have h2 : 0 ≤ 2 / 5 * m + f * a := by
    dsimp [f, e, d, c, t, r]
    linarith only [lo, ha]
  have h3 := mul_nonneg (sq_nonneg (m - r * a))
    (add_nonneg (mul_nonneg hm h1) (mul_nonneg ha.le h2))
  dsimp [f, e, d, r, t, c] at h3 ⊢
  linarith only [h3, mul_nonneg hm (pow_nonneg ha.le 3), pow_nonneg ha.le 4]

end PooledCost.ClimbA
