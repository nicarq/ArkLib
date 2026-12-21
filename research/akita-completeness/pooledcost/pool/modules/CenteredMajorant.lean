import Pool.Integrate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace PooledCost.ClimbB

theorem centered_majorant (k : ℕ)
    (certificate : ∀ μ d : ℚ, 0 ≤ μ → 0 < d → ∃ L : ℚ,
      ∀ x : ℚ, 0 ≤ x + μ →
        d * max (x - d) 0 ≤
          (k : ℚ) / 10 ^ 9 * x ^ 2 + L * x + 37 / 15000 * (μ + d) * d) :
    Goal k := by
  apply Direct.integrate
  intro n w z a hz ha
  let μ := mean w z
  let d := a - μ
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (hz i)
  have hd : 0 < d := sub_pos.mpr ha
  obtain ⟨L, bound⟩ := certificate μ d hμ hd
  refine max_le ?_ (div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) (by norm_num))
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (sq_nonneg _))) hd.le)
  have centered : ∑ i, w.mass i * (z i - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, one_mul]
    exact sub_self μ
  let K := (k : ℚ) / 10 ^ 9
  have local_bound (i : Fin n) :
      d * (w.mass i * max (z i - a) 0) ≤
        K * (w.mass i * (z i - μ) ^ 2) + L * (w.mass i * (z i - μ)) +
          w.mass i * (37 / 15000 * a * d) := by
    have hi := bound (z i - μ) (by simpa using hz i)
    rw [show z i - μ - d = z i - a by unfold d; ring,
      show μ + d = a by unfold d; ring] at hi
    rw [mul_left_comm d, mul_left_comm K, mul_left_comm L, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hi (w.nonneg i)
  have avg := Finset.sum_le_sum (s := Finset.univ) fun i _ => local_bound i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    centered, w.total, mul_zero, add_zero, one_mul] at avg
  apply (le_div_iff₀ hd).mpr
  rw [sub_mul, sub_le_iff_le_add, mul_comm _ d]
  exact avg

end PooledCost.ClimbB
