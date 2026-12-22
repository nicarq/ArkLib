import Pool.BridgePrice
import Mathlib.Tactic.FieldSimp

namespace PooledCost.AdaptiveResponse

open Independent EventPlanes

theorem allocate {n : ℕ} (v b h f : Fin n → ℚ)
    (a m r : ℚ) (hr : r ≤ ∑ j, v j)
    (budget : ∀ j, v j ≤ a * b j + (a/m) * h j + f j) :
    r ≤ a * (∑ j, b j) + (a/m) * (∑ j, h j) + ∑ j, f j := by
  have h := hr.trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => budget j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at h
  exact h

theorem interval (p y image score high r a m u cost : ℚ)
    (hy : p ≤ y) (hi : 0 ≤ image) (hh : 0 ≤ high)
    (ha : 0 < a) (hm : 0 < m)
    (line : y + m * (score - u) ≤ image)
    (budget : r ≤ a * score + a / m * high + cost) :
    p ≤ image + high + min y (max 0 ((m/a) * (cost - r + a*u))) := by
  have step := mul_le_mul_of_nonneg_left budget (div_pos hm ha).le
  rw [show m/a * (a * score + a/m * high + cost) =
      m * score + high + m/a * cost by field_simp] at step
  have bound : p ≤ image + high + (m/a) * (cost - r + a*u) := by
    rw [show m/a * (cost - r + a*u) = m/a * cost - m/a * r + m*u by field_simp]
    linarith only [line, hy, step]
  rw [← sub_le_iff_le_add']
  refine le_min ?_ (le_max_of_le_right ?_)
  · linarith only [hy, hi, hh]
  linarith only [bound]

theorem peak (image high fee p : ℚ) (hp : p ≤ 1) (hi : 0 ≤ image)
    (hh : 0 ≤ high) (hf : 0 ≤ fee) (h : p ≤ image + high + fee) :
    p ≤ min 1 image + high + min 1 fee := by
  have t := SeparateRetry.clip p image (high+fee) hp hi (add_nonneg hh hf)
    (by linarith only [h])
  have cap : min 1 (high+fee) ≤ high + min 1 fee := by
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith only [min_le_left 1 (high+fee), hh])
      (by linarith only [min_le_right 1 (high+fee)])
  linarith only [t, cap]

theorem increase (orig extra covered residual paid amount : ℚ)
    (ho : orig ≤ covered + residual) (hc : 0 ≤ covered)
    (hr : 0 ≤ residual) (he : 0 ≤ extra)
    (h : paid ≤ orig + 44 * extra)
    (limit : amount = min 1 paid) :
    amount ≤ min 1 covered + residual + min 1 (44 * extra) := by
  rw [limit]
  exact peak covered residual (44 * extra) _ (min_le_left _ _) hc hr
    (mul_nonneg (by norm_num) he) ((min_le_right _ _).trans (by linarith only [h, ho]))


theorem sufficient (joint lift high masks residual : ℚ)
    (bound : joint ≤ 1/10^9 + 200/199 * (1/65536 + 841939/10^9 + lift + residual +
      1000421/1000000 * (high + masks)))
    (budget : 10^9 * (lift + residual) + 1000421000 * (high + masks) ≤ 3122801) :
    joint ≤ 1/250 := by
  linarith only [bound, budget]

end PooledCost.AdaptiveResponse
