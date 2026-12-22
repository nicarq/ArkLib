import Pool.MissingEnergy

namespace PooledCost.VaryingDigit

open Finset Independent EventPlanes

variable {n : ℕ}

theorem offDiagonal (w : Raw n) (p cost : Fin n → ℚ) (b e : ℚ)
    (hb : 0 ≤ b) (he : 0 < e)
    (nonnegative : ∀ i, 0 ≤ cost i)
    (collision : ∀ i, p i ^ 2 ≤ b * p i + cost i)
    (budget : mean w cost ≤ e ^ 2) :
    mean w p ≤ b + e := by
  have h : mean w (fun i => 2 * e * p i) ≤
      mean w (fun i => cost i + (2 * e * b + e ^ 2)) := by
    apply average_le
    intro i
    rcases le_total (p i) b with lo | hi
    · have k := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2 * e by linarith only [he])
      linarith only [k, nonnegative i, sq_nonneg e]
    · have k := mul_nonneg hb (sub_nonneg.mpr hi)
      nlinarith only [k, collision i, sq_nonneg (p i - b - e)]
  rw [mean_scale, mean_add, mean_const] at h
  apply le_of_mul_le_mul_left _ he
  linarith only [h,budget]

theorem consistency (w : Raw n) (hard gain : Fin n → ℚ)
    (pay : ∀ i, 6990 * (80 - hard i) ≤ 80 * gain i)
    (cost : mean w hard ≤ 10844 / 1000) :
    6042 ≤ mean w gain := by
  have h : mean w (fun i => 6990 * (80 + (-1) * hard i)) ≤
      mean w (fun i => 80 * gain i) := by
    apply average_le
    intro i
    linarith only [pay i]
  rw [mean_scale, mean_add, mean_const, mean_scale, mean_scale] at h
  linarith only [h,cost]

end PooledCost.VaryingDigit
