import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace PooledCost.SuffixFrequency

theorem orbit (width : Fin 16 → ℕ) (gains : Fin 16 → Fin 64 → ℕ)
    (p c r : ℕ) (expense : ∑ i, width i ≤ c)
    (localBound : ∀ i, 16 * p ≤ 4 * p * width i + ∑ j, gains i j)
    (globalBound : ∀ j, ∑ i, gains i j ≤ r) :
    64 * p ≤ p * c + 16 * r := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => localBound i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ width (4*p), Finset.sum_comm] at h
  have h' := Finset.sum_le_sum (s := Finset.univ) fun j _ => globalBound j
  have hc := Nat.mul_le_mul_left (4*p) expense
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h h'
  nlinarith

theorem pairs (p w : ℕ) (inside gain : Fin p → ℕ)
    (rank : ∀ i, 2 * inside i ≤ w)
    (blocks : ∀ i, 16 ≤ 8 * inside i + gain i) :
    16 * p ≤ 4 * p * w + ∑ i, gain i := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => blocks i
  have d := Finset.sum_le_sum (s := Finset.univ) fun i _ => rank i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [← Finset.mul_sum] at d
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h d
  nlinarith

end PooledCost.SuffixFrequency
