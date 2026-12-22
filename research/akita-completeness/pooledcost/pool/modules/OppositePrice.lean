import Pool.CarryBudget

namespace PooledCost.OppositePrice

variable {m n : ℕ}

def priced (d : Reached m n) (s raw : ℚ) : Prop :=
  ∃ e : Fin m → ℚ, (∀ j, 0 ≤ e j) ∧
    (∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ s * V h - 62000000000 + e j) ∧
    ∑ j, d.mass j * e j ≤
      (5000000001 / 5000000000) * (raw + 62000000000) +
      (scale + 62000000000) * (220 / 10^12)

theorem price (d : Reached m n) (s raw : ℚ) (hs : 3 ≤ s) (h : priced d s raw) :
    10^9 * expected d ≤ 10^9 * (gamma / gap * 5 *
      (scale - (alpha + beta) * ((scale + 62000000000) / s) +
        (alpha + beta) * (((5000000001 / 5000000000) * (raw + 62000000000) +
          (scale + 62000000000) * (220 / 10^12)) / s))) := by
  obtain ⟨e, he, bound, budget⟩ := h
  exact mul_le_mul_of_nonneg_left (CarryBudget.affine d e s _ hs he bound budget)
    (by norm_num)

theorem bound (d : Reached m n) (h : priced d 5 193704689984) :
    10^9 * expected d ≤ 11554208067 := by
  exact (price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

theorem single (d : Reached m n) (h : priced d 4 137427906602) :
    10^9 * expected d ≤ 11114324728 := by
  exact (price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

theorem selector (d : Reached m n) (h : priced d 3 134549985452) :
    10^9 * expected d ≤ 10642317323 := by
  exact (price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.OppositePrice
