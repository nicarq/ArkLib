import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.OrdinaryAtom

variable {n : ℕ}

theorem endpoint (z f g τ : ℚ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1 - z) * f + z * g ≤ max f (g - τ) + τ * z := by
  have h₀ := mul_le_mul_of_nonneg_left (le_max_left f (g - τ)) (sub_nonneg.mpr hz')
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right f (g - τ)) hz
  linarith

theorem compare (w : Raw n) (z f g : Fin n → ℚ) (τ q : ℚ) (hτ : 0 ≤ τ)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ 1) (hm : mean w z ≤ q) :
    mean w (fun i => (1 - z i) * f i + z i * g i) ≤
      mean w (fun i => max (f i) (g i - τ)) + τ * q := by
  calc
    _ ≤ mean w (fun i => max (f i) (g i - τ) + τ * z i) := by
      unfold mean
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (endpoint _ _ _ _ (hz i) (hz' i)) (w.nonneg i))
    _ = mean w (fun i => max (f i) (g i - τ)) + τ * mean w z := by
      unfold mean
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hm hτ) _

end PooledCost.OrdinaryAtom
