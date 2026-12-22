import Pool.TaperPrice

namespace PooledCost.SparseTaps

open Finset

theorem weighted {ι : Type} (s : Finset ι) (w g : ι → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * g i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (g i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * g i)
  have h₀ : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (positive i hi))
  have h₁ : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * g i) =
      ∑ i ∈ s, w i * g i := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [← mul_assoc, ← sq, Real.sq_sqrt (positive i hi)]
  have h₂ : ∑ i ∈ s, (Real.sqrt (w i) * g i)^2 =
      ∑ i ∈ s, w i * (g i)^2 := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [mul_pow, Real.sq_sqrt (positive i hi)]
  rwa [h₀,h₁,h₂] at h

theorem parity (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (odd : x ≤ 2046/1000) (even : y ≤ 827/1000) :
    (x+y)*x ≤ 8*(736/1000) ∧ (x+y)*y ≤ 4*(736/1000) := by
  have a := add_le_add odd even
  constructor
  · exact (mul_le_mul a odd hx (by norm_num)).trans (by norm_num)
  · exact (mul_le_mul a even hy (by norm_num)).trans (by norm_num)

theorem lifted {ι : Type} (s : Finset ι) (w b : ι → ℝ) (m : ℕ)
    (u L : ℝ) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (positive : ∀ i ∈ s, 0 ≤ w i)
    (loss : ∀ i ∈ s, b i ≤ u)
    (cost : L * (∑ i ∈ s, w i) ≤ (736/1000)^m * s.card) :
    L * (∑ i ∈ s, w i * b i) ≤ (736/1000)^m * s.card * u := by
  have le : ∑ i ∈ s, w i * b i ≤ (∑ i ∈ s, w i) * u := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (loss i hi) (positive i hi)
  apply (mul_le_mul_of_nonneg_left le hL).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right cost hu

end PooledCost.SparseTaps
