import Pool.IndicatorAverage

namespace PooledCost.DigitLaw

theorem capped_chord {n : ℕ} (w : Raw n) (charge loss : Fin n → ℚ)
    (a b r d : ℚ) (hab : a ≤ b) (hr : 0 < r) (budget : mean w loss ≤ d)
    (chord : ∀ i, loss i ≤ r → r * charge i ≤ (r - loss i) * a + loss i * b)
    (cap : ∀ i, r < loss i → charge i ≤ b) :
    mean w charge ≤ a + (b - a) * d / r := by
  have h : mean w (fun i => r * charge i) ≤
      mean w (fun i => r * a + (b - a) * loss i) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    rcases le_or_gt (loss i) r with hi | hi
    · linarith only [chord i hi]
    · have hc := mul_le_mul_of_nonneg_left (cap i hi) hr.le
      have hl := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hi.le)
      linarith only [hc, hl]
  rw [Independent.mean_scale, Independent.mean_add, Independent.mean_const,
      Independent.mean_scale] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  linarith only [h, mul_le_mul_of_nonneg_left budget (sub_nonneg.mpr hab)]

end PooledCost.DigitLaw
