import Pool.CenteredMajorant

namespace PooledCost.ClimbB

theorem bound_225199400 : Goal 225199400 := by
  apply centered_majorant
  intro μ d hμ hd
  let K : ℚ := 225199400 / 10 ^ 9
  let A : ℚ := 497267 / 10 ^ 7
  let B : ℚ := 117 / 10 ^ 5
  let T : ℚ := 113 / 1000
  let c : ℚ := 37 / 15000
  let ν := min μ (T * d)
  let L := A * d - B * ν
  have hν : 0 ≤ ν := le_min hμ (mul_nonneg (by norm_num [T]) hd.le)
  have upper : 0 ≤ T * d - ν := sub_nonneg.mpr (min_le_right _ _)
  have lower : 0 ≤ μ - ν := sub_nonneg.mpr (min_le_left _ _)
  refine ⟨L, ?_⟩
  intro x hx
  change d * max (x - d) 0 ≤ K * x ^ 2 + L * x + c * (μ + d) * d
  rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
  refine max_le ?_ ?_
  · have sq := sq_nonneg (2 * K * x + L - d)
    have slack := mul_nonneg hν upper
    have room := mul_nonneg hd.le upper
    dsimp [L, K, A, B, c, T] at sq slack room ⊢
    linarith only [sq, slack, room, sq_nonneg d, mul_nonneg lower hd.le]
  · rcases le_total μ (T * d) with small | large
    · have eq : ν = μ := min_eq_left small
      rcases le_total x 0 with neg | pos
      · have factor : 0 ≤ c * d - B * x := by
          dsimp [c, B]
          linarith only [hd, neg]
        have slack := mul_nonneg hx factor
        have sq := sq_nonneg (2 * (K + B) * x + (A - c) * d)
        dsimp [L, K, A, B, c] at sq slack ⊢
        rw [eq]
        linarith only [sq, slack, sq_nonneg d]
      · have hL : 0 ≤ L := by
          dsimp [L, A, B, T] at upper ⊢
          linarith only [upper, hd]
        exact add_nonneg (add_nonneg (mul_nonneg (by norm_num [K]) (sq_nonneg x))
          (mul_nonneg hL pos))
          (mul_nonneg (mul_nonneg (by norm_num [c]) (add_nonneg hμ hd.le)) hd.le)
    · have eq : ν = T * d := min_eq_right large
      have sq := sq_nonneg (2 * K * x + L)
      have slack := mul_nonneg (sub_nonneg.mpr large) hd.le
      unfold L at sq ⊢
      rw [eq] at sq ⊢
      dsimp [K, A, B, T, c] at sq slack ⊢
      linarith only [sq, slack, sq_nonneg d]

end PooledCost.ClimbB
