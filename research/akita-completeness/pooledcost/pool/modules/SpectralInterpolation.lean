import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.SpectralInterpolation

theorem sixth (u r t c : ℝ) (hu : 0 ≤ u) (hl : u ≤ r) (hr : r ≤ 8 * u)
    (hc : 0 ≤ c) (budget : u ^ 6 ≤ t ^ 4 * u ^ 2 + c) :
    r ^ 6 ≤ u ^ 6 + 4161 * t ^ 4 * (r ^ 2 - u ^ 2) + 262143 * c := by
  have hr₀ : 0 ≤ r := hu.trans hl
  have h₁ : u ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hu hl 2
  have h₂ : r ^ 2 ≤ 64 * u ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hr₀ hr 2]
  have h₄ : r ^ 4 ≤ 4096 * u ^ 4 := by
    nlinarith only [pow_le_pow_left₀ hr₀ hr 4]
  have bound : r ^ 4 + r ^ 2 * u ^ 2 + u ^ 4 ≤ 4161 * u ^ 4 := by
    nlinarith only [h₄, mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]
  have gap : (u ^ 4 - t ^ 4) * (r ^ 2 - u ^ 2) ≤ 63 * c := by
    rcases le_total (u ^ 4) (t ^ 4) with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (sub_nonneg.mpr h₁)).trans (mul_nonneg (by norm_num) hc)
    have s : r ^ 2 - u ^ 2 ≤ 63 * u ^ 2 := by linarith only [h₂]
    nlinarith only [budget, mul_le_mul_of_nonneg_left s (sub_nonneg.mpr h)]
  calc
    r ^ 6 = u ^ 6 + (r ^ 4 + r ^ 2 * u ^ 2 + u ^ 4) * (r ^ 2 - u ^ 2) := by ring
    _ ≤ u ^ 6 + 4161 * u ^ 4 * (r ^ 2 - u ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr h₁)) _
    _ ≤ _ := by linarith only [gap]

end PooledCost.SpectralInterpolation
