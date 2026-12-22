import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Pool.RetryGate

namespace PooledCost.RotationRows

theorem joint {I : Type} [Fintype I] [DecidableEq I]
    (rows : Finset I) (f g : I → ℚ) (z u : ℚ)
    (hz : 0 ≤ z) (hne : ∀ i, 0 ≤ f i)
    (plain : ∀ i ∉ rows, f i ≤ g i)
    (special : ∀ i ∈ rows, f i ≤ z * g i)
    (full : ∏ i, g i ≤ u) :
    ∏ i, f i ≤ z^rows.card * u := by
  calc
    _ ≤ ∏ i, ((if i ∈ rows then z else 1) * g i) := by
      apply Finset.prod_le_prod₀ (fun i _ => hne i)
      intro i _
      split
      · exact special i ‹_›
      · rw [one_mul]
        exact plain i ‹_›
    _ = z^rows.card * ∏ i, g i := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left full (pow_nonneg hz _)

theorem lifted (energy : ℕ) (h : 4816 ≤ energy) :
    (energy - 4816 + 49) / 50 ≤ (energy + 49) / 50 - 96 := by
  omega

theorem exhaustion (loss tail actual : ℚ)
    (h₁ : loss ≤ (712+200+100000+1)/10^9)
    (h₂ : tail ≤ 12/3125)
    (transfer : actual ≤ 204/10^12 + 4610/10^9 + (1000421/995000)*(loss+tail)) :
    actual ≤ 3966995/10^9 := by
  linarith only [h₁,h₂,transfer]

end PooledCost.RotationRows
