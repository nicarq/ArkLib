import Pool.PointBox
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

namespace PooledCost.OpeningPairs

variable {A B W : Type} [Fintype A] [Fintype B] [Fintype W]

theorem factor (p : A ≃ B × B) (f g : B → ℝ) :
    ∑ i, (f (p i).1 * g (p i).2)^2 =
      (∑ j, f j ^ 2) * ∑ k, g k ^ 2 := by
  rw [Equiv.sum_comp p (fun z => (f z.1 * g z.2)^2), Fintype.sum_prod_type]
  simp only [mul_pow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem joint (p q : A ≃ B × B) (f g u v : B → ℝ) :
    (∑ i, (f (p i).1 * g (p i).2) * (u (q i).1 * v (q i).2)) ^ 2 ≤
      ((∑ j, f j ^ 2) * ∑ k, g k ^ 2) * ((∑ j, u j ^ 2) * ∑ k, v k ^ 2) := by
  rw [← factor p f g, ← factor q u v]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem transfer (p q : A → W → ℝ) (w : A → ℝ) (value : A → W → ℂ) (h : ℝ)
    (weight : ∀ i, 0 ≤ w i)
    (density : ∀ i z, p i z ≤ h * q i z) :
    ∑ i, w i * ∑ z, p i z * PrefixPhase.power (value i z) ≤
      h * ∑ i, w i * ∑ z, q i z * PrefixPhase.power (value i z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight i)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (density i z) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem intact (rows d rank : ℕ)
    (choice : d = 0 ∨ 2*d + rank < 14)
    (triples : d = 3 → 3 ≤ rows → 8 ≤ rank)
    (shifts : 4 ≤ d → 3 ≤ rows → 24 ≤ 3*rank + 2*d)
    (cells : rows ≤ d) : rows ≤ 2 := by
  omega

end PooledCost.OpeningPairs
