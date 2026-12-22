import Pool.PooledColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PooledCost.CarryBudget

variable {m n : ℕ}

theorem affine (d : Reached m n) (e : Fin m → ℚ) (s b : ℚ) (hs : 3 ≤ s)
    (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ s * V h - 62000000000 + e j)
    (budget : ∑ j, d.mass j * e j ≤ b) :
    expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta) * ((scale + 62000000000) / s) +
        (alpha + beta) * (b/s)) := by
  have hp : 0 < s := by linarith only [hs]
  apply PooledColumns.integrate d (1/2) s _ _ (fun j => e j / s)
  · norm_num
  · norm_num
  · norm_num [alpha,beta]
    linarith only [hs]
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    norm_num [alpha,scale]
    linarith only [hs]
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    norm_num [alpha,beta,scale]
    linarith only [hs]
  · exact fun j => div_nonneg (he j) hp.le
  · intro j
    refine (price j).trans (le_of_eq ?_)
    field_simp
    ring
  · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right budget (inv_nonneg.mpr hp.le)

theorem uniform (d : Reached m n) (e : Fin m → ℚ) (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 6 * V h - 62000000000 + e j)
    (budget : ∑ j, d.mass j * e j ≤
      (5000000001/5000000000) * (196750041897+62000000000) +
      (scale+62000000000) * (220/10^12)) :
    10^9 * expected d ≤ 11717307265 := by
  have h := affine d e 6 _ (by norm_num) he price budget
  exact (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 10^9 by norm_num)).trans
    (by norm_num [alpha,beta,gamma,gap,scale])

end PooledCost.CarryBudget
