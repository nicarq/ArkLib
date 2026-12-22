import Pool.IndicatorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PooledCost.OrbitDistance

variable {n : ℕ}

def dot (a b : Fin 60 → ℚ) : ℚ := ∑ j, a j * b j

theorem nonnegative (v : Fin n → Fin 60 → ℚ) :
    0 ≤ ∑ a, ∑ b, dot (v a) (v b) := by
  unfold dot
  conv_rhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro j _
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

theorem sixteen (v : Fin n → Fin 60 → ℚ)
    (diag : ∀ a, dot (v a) (v a) = 60)
    (off : ∀ a b, a ≠ b → dot (v a) (v b) ≤ -4) :
    (n : ℚ) ≤ 16 := by
  have row (a : Fin n) : ∑ b, dot (v a) (v b) ≤ 64 - 4 * n := by
    calc
      _ ≤ ∑ b, ((if a = b then (64:ℚ) else 0) - 4) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases h : a = b
        · subst b
          rw [ite_eq_left rfl, diag]
          norm_num
        · rw [ite_eq_right h, zero_sub]
          exact off a b h
      _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]
  have h : (0 : ℚ) ≤ ∑ _ : Fin n, (64 - 4 * (n : ℚ)) :=
    (nonnegative v).trans (Finset.sum_le_sum fun a _ => row a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  by_contra! hn
  have h' : (0:ℚ) < n := by linarith
  have h'' : (64 - 4 * (n:ℚ)) < 0 := by linarith
  exact (not_lt.mpr h) (mul_neg_of_pos_of_neg h' h'')

end PooledCost.OrbitDistance
