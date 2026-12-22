import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace PooledCost.SuffixPivot

theorem path (I : Type) (s : Finset I) (g e d : I → ℕ) (H t D : ℕ)
    (sumG : 2*t ≤ ∑ i ∈ s, g i) (sumD : ∑ i ∈ s, d i ≤ D)
    (paid : ∀ i ∈ s, H * g i ≤ 2 * e i + 10 * d i) :
    t * H ≤ (∑ i ∈ s, e i) + 5*D := by
  have h := Finset.sum_le_sum paid
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hl := Nat.mul_le_mul_left H sumG
  nlinarith

theorem rebate (I : Type) (s : Finset I) (d a e : I → ℕ)
    (u v B D : ℕ)
    (cost : ∀ i ∈ s, v * d i ≤ a i + u * (e i - B))
    (rank : D ≤ ∑ i ∈ s, d i)
    (enough : (∑ i ∈ s, a i) + u * B < v * D) :
    B < ∑ i ∈ s, (e i - B) := by
  have h := Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  by_contra! hf
  have hr := Nat.mul_le_mul_left v rank
  have he := Nat.mul_le_mul_left u hf
  omega

end PooledCost.SuffixPivot
