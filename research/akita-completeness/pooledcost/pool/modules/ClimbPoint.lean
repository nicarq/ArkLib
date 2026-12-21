import Pool.ClimbDiscriminant

namespace PooledCost.ClimbA

theorem pointwise (a m x : ℚ) (hm : 0 < m) (hi : m ≤ 97 / 1000 * a) (hx : 0 ≤ x) :
    let t : ℚ := 225199389 / 10 ^ 9
    let c : ℚ := 37 / 15000
    m * (a - m) * max (x - a) 0 ≤
      t * m * x ^ 2 + (c * a * (a - m) - t * m ^ 2) * x := by
  intro t c
  have ha : 0 < a := by linarith
  have ht : 0 < t * m := mul_pos (by norm_num [t]) hm
  have hb : 0 ≤ c * a * (a - m) - t * m ^ 2 := by
    dsimp [c, t]
    linarith only [mul_le_mul_of_nonneg_left hi hm.le, mul_le_mul_of_nonneg_left hi ha.le,
      sq_nonneg a]
  rcases le_total x a with hx' | hx'
  · rw [max_eq_right (sub_nonpos.mpr hx'), mul_zero]
    exact add_nonneg (mul_nonneg ht.le (sq_nonneg _)) (mul_nonneg hb hx)
  rw [max_eq_left (sub_nonneg.mpr hx')]
  let A := m * (a - m + t * m) - c * a * (a - m)
  have line : A * x ≤ t * m * x ^ 2 + m * a * (a - m) := by
    rcases le_total m (a / 500) with lo | lo
    · have hA : A ≤ 0 := by
        dsimp [A, t, c]
        linarith only [mul_le_mul_of_nonneg_left lo ha.le, sq_nonneg a, sq_nonneg m]
      exact (mul_nonpos_of_nonpos_of_nonneg hA hx).trans (add_nonneg
        (mul_nonneg ht.le (sq_nonneg _)) (mul_nonneg (mul_pos hm ha).le (by linarith)))
    · have hd : A ^ 2 ≤ 4 * t * m ^ 2 * a * (a - m) := discriminant a m ha lo hi
      apply le_of_mul_le_mul_left _ ht
      linarith only [hd, sq_nonneg (2 * t * m * x - A)]
  dsimp [A] at line
  linarith only [line]

end PooledCost.ClimbA
