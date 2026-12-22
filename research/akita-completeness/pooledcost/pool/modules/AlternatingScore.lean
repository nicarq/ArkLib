import Pool.ProposalSeries
import Mathlib.Basic.Real.Basic

namespace PooledCost.AlternatingScore

theorem separation {n : ℕ} (w q f : Fin n → ℝ) (e : ℝ)
    (hbalance : ∑ i, w i = 0)
    (htotal : ∑ i, |w i| = 1)
    (hzero : ∑ i, w i * q i = 0)
    (hlo : ∀ i, f i ≤ q i)
    (hhi : ∀ i, q i ≤ f i + e) :
    -2 * (∑ i, w i * f i) ≤ e := by
  have bound : ∀ i, w i * (q i - f i - e / 2) ≤ |w i| * (e / 2) := by
    intro i
    have h : |q i - f i - e / 2| ≤ e / 2 := by
      rw [abs_le]
      constructor <;> linarith [hlo i, hhi i]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hbalance, hzero, htotal] at h
  linarith

end PooledCost.AlternatingScore
