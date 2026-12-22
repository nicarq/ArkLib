import Pool.PhysicalCap
import Mathlib.Tactic.Ring

namespace PooledCost.ImageReserve

variable {m n : ℕ}

def baseline : ℚ := gamma * beta * 509958579976 / gap
def rate : ℚ := gamma * beta * scale / (alpha * gap)

def Covered (x a : ℚ) : Prop :=
  0 ≤ a ∧ (x ≤ 4 / 5 → rate * x ≤ (1 - x) * (a - baseline)) ∧
   (4 / 5 < x → x < 99 / 100 → baseline + 4 * rate ≤ a)

theorem rate_positive : 0 < rate := by
  norm_num [rate, scale, gamma, beta, alpha, gap]

theorem baseline_le : baseline ≤ rate := by
  norm_num [baseline, rate, scale, gamma, beta, alpha, gap]

theorem clipped {x a : ℚ} (ha : Covered x a) :
    Covered x (min 1 a) := by
  have h : baseline + 4 * rate ≤ 1 := by
    norm_num [baseline, rate, scale, gamma, beta, alpha, gap]
  rcases le_total a 1 with hlo | hhi
  · rwa [min_eq_right hlo]
  rw [min_eq_left hhi]
  refine ⟨by norm_num, ?_, fun _ _ => h⟩
  intro hx
  have hnon : 0 ≤ 1 - x := by linarith only [hx]
  have h1 := mul_le_mul_of_nonneg_left hx rate_positive.le
  have h2 := mul_le_mul_of_nonneg_left h hnon
  linarith only [h1, h2]

theorem price (x a : ℚ) (ha : Covered x a) :
    rate * multiplier x ≤ rate - baseline + min (baseline + 4 * rate) a := by
  rw [← min_add_add_left]
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (RawCost.mult_limits x).2 rate_positive.le]
  rw [multiplier]
  split
  · linarith only [baseline_le, ha.1]
  · rename_i hx
    split
    · rename_i hx'
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith only [hx'])]
      linarith only [ha.2.1 hx']
    · rename_i hx'
      linarith only [ha.2.2 (lt_of_not_ge hx') (lt_of_not_ge hx)]

theorem weighted (d : Reached m n) (a t : Fin m → ℚ)
    (hta : ∀ j, Covered (d.history j).xD (a j))
    (htt : ∀ j, 0 ≤ t j) :
    rate * ∑ j, d.mass j * (multiplier (d.history j).xD * t j) ≤
      (rate - baseline) * ∑ j, d.mass j * t j +
        ∑ j, d.mass j * (min (baseline + 4 * rate) (a j) * t j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (price _ _ (hta j)) (htt j)) (d.nonneg j)
  linarith only [h]

theorem reached (d : Reached m n) (a : Fin m → ℚ)
    (hta : ∀ j, Covered (d.history j).xD (a j)) :
    rate * ∑ j, d.mass j * multiplier (d.history j).xD ≤
      rate - baseline + ∑ j, d.mass j * a j := by
  have h := weighted d a (fun _ => 1) hta (fun _ => by norm_num)
  simp only [mul_one] at h
  refine h.trans (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr baseline_le) d.total) ?_)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (d.nonneg j)

theorem diagnostic (d : Reached m n) (a : Fin m → ℚ)
    (hta : ∀ j, Covered (d.history j).xD (a j))
    (budget : ∑ j, d.mass j * a j ≤ 4 / 1000) :
    ∑ j, d.mass j * multiplier (d.history j).xD ≤ 1052 / 1000 := by
  apply le_of_mul_le_mul_left _ rate_positive
  refine (reached d a hta).trans ((add_le_add (le_refl _) budget).trans ?_)
  norm_num [baseline, rate, scale, gamma, beta, alpha, gap]

theorem response (d : Reached m n) (a : Fin m → ℚ)
    (hta : ∀ j, Covered (d.history j).xD (a j))
    (floor : ∀ j, 7726610880 ≤ V (d.history j)) :
    rate * expected d ≤ gamma / gap * (scale - (alpha + beta) * 7726610880) *
      (rate - baseline + ∑ j, d.mass j * a j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reached d a hta)
    (by norm_num [scale, alpha, beta, gamma, gap]))
  rw [expected, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let h := d.history j
  have cap := PhysicalCap.after_credit h
  have hx : max (scale - (alpha + beta) * V h) 0 ≤
      scale - (alpha + beta) * 7726610880 := by
    apply max_le _ (by norm_num [scale, alpha, beta])
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (floor j) (by norm_num [alpha, beta])) _
  have hres := mul_le_mul_of_nonneg_left (cap.trans hx) (RawCost.factor_nonneg h.xD)
  have hr := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hres (d.nonneg j)) rate_positive.le
  change rate * (d.mass j * PooledCost.response h) ≤
    gamma / gap * (scale - (alpha + beta) * 7726610880) * (rate * (d.mass j * multiplier h.xD))
  exact hr.trans (le_of_eq (by ring))

end PooledCost.ImageReserve
