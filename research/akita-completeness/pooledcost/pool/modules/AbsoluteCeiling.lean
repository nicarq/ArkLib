import Pool.AbsoluteResponse

namespace PooledCost.Absolute

theorem ceiling : Ceiling 12374771870 := by
  intro m n d hv
  let cap := gamma / gap * 5 * (scale - (alpha + beta) * 7726610880)
  have hcap : expected d ≤ cap := calc
    _ ≤ ∑ j, d.mass j * cap :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (response_cap _ (hv j)) (d.nonneg j)
    _ = (∑ j, d.mass j) * cap := (Finset.sum_mul ..).symm
    _ ≤ 1 * cap := mul_le_mul_of_nonneg_right d.total
      (by norm_num [cap, scale, gap, gamma, alpha, beta])
    _ = cap := one_mul _
  exact (mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℚ) ≤ 10 ^ 9)).trans
    (by norm_num [cap, scale, gap, gamma, alpha, beta])

end PooledCost.Absolute
