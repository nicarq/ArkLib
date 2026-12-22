import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring

namespace PooledCost.PacketAverage

theorem simultaneous {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (w : ι → ℝ) (k : κ → ℝ) (x : κ → ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hunit : ∑ i ∈ s, w i = 1)
    (hk : ∀ a ∈ u, 0 ≤ k a) (hx : ∀ a ∈ u, ∀ i ∈ s, 0 ≤ x a i)
    (h : ∀ i ∈ s, ∑ a ∈ u, k a * (x a i) ^ (w i)⁻¹ ≤ b) :
    ∑ a ∈ u, k a * ∏ i ∈ s, x a i ≤ b := by
  have step (a : κ) (ha : a ∈ u) :
      ∏ i ∈ s, x a i ≤ ∑ i ∈ s, w i * (x a i) ^ (w i)⁻¹ := by
    have v := Real.geom_mean_le_arith_mean_weighted s w
      (fun i => (x a i) ^ (w i)⁻¹) (fun i hi => (hw i hi).le) hunit
      (fun i hi => Real.rpow_nonneg (hx a ha i hi) _)
    refine le_trans (le_of_eq ?_) v
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hx a ha i hi), inv_mul_cancel₀ (hw i hi).ne', Real.rpow_one]
  calc
    _ ≤ ∑ a ∈ u, k a * ∑ i ∈ s, w i * (x a i) ^ (w i)⁻¹ :=
      Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (step a ha) (hk a ha))
    _ = ∑ i ∈ s, w i * ∑ a ∈ u, k a * (x a i) ^ (w i)⁻¹ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ i ∈ s, w i * b := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (hw i hi).le)
    _ = b := by rw [← Finset.sum_mul, hunit, one_mul]

end PooledCost.PacketAverage
