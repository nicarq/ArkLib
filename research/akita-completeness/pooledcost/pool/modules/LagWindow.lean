import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.LagWindow

theorem window {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (E B : ℝ)
    (h₁ : ∑ i ∈ s, (x i + y i) ^ 2 ≤ E + B)
    (h₂ : ∑ i ∈ s, (x i - y i) ^ 2 ≤ E - B) :
    2 * (∑ i ∈ s, x i ^ 2) ≤ E + Real.sqrt (E ^ 2 - B ^ 2) := by
  have h₃ : ∑ i ∈ s, (x i + y i) * (x i - y i) ≤ Real.sqrt (E ^ 2 - B ^ 2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => x i + y i)
      (fun i => x i - y i)).trans ?_
    have hpos : 0 ≤ ∑ i ∈ s, (x i + y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [← Real.sqrt_mul hpos, show E ^ 2 - B ^ 2 = (E + B) * (E - B) by ring]
    exact Real.sqrt_le_sqrt (mul_le_mul h₁ h₂
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hpos.trans h₁))
  have he : 4 * (∑ i ∈ s, x i ^ 2) = (∑ i ∈ s, (x i + y i) ^ 2) +
      (∑ i ∈ s, (x i - y i) ^ 2) + 2 * (∑ i ∈ s, (x i + y i) * (x i - y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith

end PooledCost.LagWindow
