import Pool.AbsoluteResponse
import Mathlib.Tactic.Ring

namespace PooledCost.PhysicalCap

variable {n : ℕ}

theorem after_credit (h : Prefix n) :
    max (mean h.raw (proposal h) - credit h) 0 ≤ max (scale - (alpha + beta) * V h) 0 := by
  have hb := mul_nonneg (by norm_num [beta] : 0 ≤ beta) (RawCost.V_nonneg h)
  refine max_le ?_ (le_max_right _ _)
  rw [sub_le_iff_le_add]
  apply (Absolute.mean_cap h).trans
  unfold allowance credit
  have hu := le_max_left (scale - (alpha + beta) * V h) 0
  have hl := le_max_right (scale - (alpha + beta) * V h) 0
  exact max_le (by linarith only [hu]) (by linarith only [hl, hb])

theorem scaled (h : Prefix n) (k s e : ℚ)
    (he : 0 ≤ e) (hs : 0 ≤ s) (hc : 0 ≤ scale - (alpha + beta) * k)
    (slope : alpha + beta ≤ 5 * (scale - (alpha + beta) * k) * s)
    (line : h.xD ≤ 4 / 5 + s * (V h + e - k)) :
    response h ≤ gamma / gap * 5 * (scale - (alpha + beta) * k + (alpha + beta) * e) := by
  let d := alpha + beta
  let u := scale - d * k
  have hp : 0 ≤ d := by norm_num [d, alpha, beta]
  have hl : 0 ≤ u + d * e := add_nonneg hc (mul_nonneg hp he)
  refine (mul_le_mul_of_nonneg_left (after_credit h) (RawCost.factor_nonneg h.xD)).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma, gap, scale, alpha])
  change multiplier h.xD * max (scale - d * V h) 0 ≤ 5 * (u + d * e)
  rcases le_total k (V h + e) with above | below
  · have hv := mul_le_mul_of_nonneg_left above hp
    apply mul_le_mul (RawCost.mult_limits _).2 _ (le_max_right _ _) (by norm_num)
    exact max_le (by unfold u; linarith only [hv]) hl
  have hsmall := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr below)
  have hx : h.xD ≤ 4 / 5 := by linarith only [hsmall, line]
  have hcut : ¬ (99 : ℚ) / 100 ≤ h.xD := by linarith only [hx]
  rw [multiplier, ite_eq_right hcut, ite_eq_left hx, one_div, inv_mul_le_iff₀ (by linarith only [hx])]
  have hm := mul_le_mul_of_nonneg_left line (show 0 ≤ 5 * u by exact mul_nonneg (by norm_num) hc)
  have hd := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr below)
  have hb := mul_nonneg (sub_nonneg.mpr (show h.xD ≤ 4 / 5 from hx)) (mul_nonneg hp he)
  apply max_le
  · unfold u d at *
    linarith only [hm, hd, hb]
  · exact mul_nonneg (by linarith only [hx]) (mul_nonneg (by norm_num) hl)

end PooledCost.PhysicalCap
