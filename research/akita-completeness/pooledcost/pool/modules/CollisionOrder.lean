import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace PooledCost.CollisionOrder

theorem compensate (x y : ℚ) (hx : 1 ≤ x) (hy : 0 < y)
    (a b : ℕ) :
    x^b / (x/y)^a ≤
      y^a + y^a * ∑ j ∈ Finset.range (b-a), (x^(j+1) - x^j) := by
  have h : 0 < x := by linarith
  rw [Finset.sum_range_sub]
  rw [pow_zero, div_pow, div_div_eq_mul_div]
  apply (div_le_iff₀ (pow_pos h a)).2
  have upper : x^b ≤ x^(a+(b-a)) := pow_le_pow_right₀ hx (by omega)
  rw [pow_add] at upper
  exact (mul_le_mul_of_nonneg_right upper (pow_nonneg hy.le a)).trans_eq (by ring)

theorem threshold {ι : Type} (s : Finset ι) (x y : ℚ) (hy : 0 < y)
    (h : y ≤ x) (hx : 1 ≤ x) (a b : ι → ℕ) (c d : ℕ)
    (ha : ∑ i ∈ s, a i ≤ c) (hb : d < ∑ i ∈ s, b i) :
    x^(d+1) ≤ (x/y)^c * ∏ i ∈ s, (x^(b i) / (x/y)^(a i)) := by
  have x0 : 0 < x := by linarith
  have r : 1 ≤ x/y := (one_le_div hy).mpr h
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]
  have lower := pow_le_pow_right₀ hx (show d+1 ≤ ∑ i ∈ s, b i from hb)
  refine lower.trans ?_
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (div_pos x0 hy) _)).2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r ha) (pow_nonneg x0.le _)

end PooledCost.CollisionOrder
