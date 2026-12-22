import Pool.AbsoluteResponse
import Mathlib.Tactic.Ring

namespace PooledCost.PriceDual

variable {n : ℕ}

def remainder (b f : Fin 512 → ℚ) (z : ℚ) : ℚ :=
  ∑ j, b j * max (f j - (beta + z)) 0

theorem columns (h : Prefix n) (b f : Fin 512 → ℚ) (z : ℚ)
    (upper : ∀ j, (h.W j : ℚ) ≤ b j) :
    (∑ j, (h.W j : ℚ) * f j) ≤ (beta + z) * V h + remainder b f z := by
  unfold V remainder
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ (h.W j : ℚ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (f j - (beta + z)) 0) h0
  have h2 := mul_le_mul_of_nonneg_right (upper j) (le_max_right (f j - (beta + z)) 0)
  linarith only [h1, h2]

theorem bound (h : Prefix n) (b f : Fin 512 → ℚ) (z : ℚ) (hz : 0 ≤ z)
    (upper : ∀ j, (h.W j : ℚ) ≤ b j)
    (price : mean h.raw (proposal h) ≤ ∑ j, (h.W j : ℚ) * f j) :
    response h ≤ gamma / gap * 5 *
      ((z * scale + (alpha + beta) * remainder b f z) / (alpha + beta + z)) := by
  have hd : 0 < alpha + beta := by norm_num [alpha, beta]
  have hn : 0 ≤ remainder b f z := by
    unfold remainder
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (le_trans (by positivity) (upper j)) (le_max_right _ _)
  have hp := add_pos_of_pos_of_nonneg hd hz
  have hnum := add_nonneg (mul_nonneg hz (by norm_num [scale] : 0 ≤ scale))
    (mul_nonneg hd.le hn)
  have hc := div_nonneg hnum hp.le
  apply mul_le_mul (mul_le_mul_of_nonneg_left (RawCost.mult_limits h.xD).2
    (by norm_num [gamma, gap, scale, alpha])) _ (le_max_right _ _)
    (by norm_num [gamma, gap, scale, alpha])
  refine max_le ?_ hc
  have hcap := Absolute.mean_cap h
  rcases le_max_iff.mp hcap with h1 | h1
  · have h2 := price.trans (columns h b f z upper)
    have h3 := mul_le_mul_of_nonneg_left h1 hz
    have h4 := mul_le_mul_of_nonneg_left h2 hd.le
    rw [le_div_iff₀ hp]
    unfold allowance at h3
    unfold credit
    linarith only [h3, h4]
  · exact le_trans (sub_nonpos.mpr (h1.trans (mul_nonneg
      (by norm_num [beta]) (RawCost.V_nonneg h)))) hc

end PooledCost.PriceDual
