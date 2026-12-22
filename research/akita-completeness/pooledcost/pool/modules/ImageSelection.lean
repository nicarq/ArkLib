import Pool.NarrowEnergy
import Pool.IndicatorAverage

namespace PooledCost.ImageSelection

variable {m n t : ℕ}

theorem normalized (p : Raw t) (pass cost : Fin t → ℚ) (b : ℚ)
    (hpass : ∀ i, 0 ≤ pass i) (hmass : 0 < mean p pass)
    (hcost : ∀ i, 0 < pass i → cost i ≤ b) :
    mean p (fun i => pass i * cost i) / mean p pass ≤ b := by
  rw [div_le_iff₀ hmass, ← Independent.mean_scale]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  change pass i * cost i ≤ b * pass i
  rw [mul_comm b]
  rcases (hpass i).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (hcost i h) (hpass i)

theorem transfer (p : Raw t) (pass cost : Fin t → ℚ)
    (hpass : ∀ i, 0 ≤ pass i) (hmass : 0 < mean p pass)
    (hcost : ∀ i, 0 < pass i → cost i ≤ 154111910501 + 7813954196) :
    mean p (fun i => pass i * cost i) / mean p pass / (1 - 15 / 10^10) +
      (scale + 7813954196) * (123016351 / 10^12) ≤ 161989810556 := by
  have h := normalized p pass cost _ hpass hmass hcost
  refine (add_le_add (div_le_div_of_nonneg_right h (by norm_num :
    (0 : ℚ) ≤ 1 - 15 / 10^10)) le_rfl).trans ?_
  norm_num [scale]

theorem response (d : Reached m n) (e : Fin m → ℚ)
    (he : ∀ j, 0 ≤ e j)
    (hp : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + e j)
    (hb : ∑ j, d.mass j * e j ≤ 161989810556) :
    expected d ≤ 11831938243 / 1000000000 := by
  have hm : ∑ j, d.mass j * multiplier (d.history j).xD ≤ 5 := by
    calc
      _ ≤ ∑ j, d.mass j * 5 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (RawCost.mult_limits _).2 (d.nonneg j)
      _ ≤ 5 := by
        rw [← Finset.sum_mul]
        linarith only [d.total]
  refine (NarrowEnergy.joint d e _ _ he hp hm hb).trans ?_
  norm_num [NarrowEnergy.base, gamma, gap, scale, alpha, beta]

end PooledCost.ImageSelection
