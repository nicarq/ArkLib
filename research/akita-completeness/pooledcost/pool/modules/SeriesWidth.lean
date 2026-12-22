import Pool.ProposalSeries

namespace PooledCost.ProposalSeries

def topRate : ℚ := 4135 / 2616660774

def waveRate : ℚ := 467017 / 948753000

theorem envelope (v w : ℚ) (hv : 0 ≤ v)
    (hw : w^2 ≤ 4 * beta * v * (scale - (alpha + beta) * v) + 1) :
    topRate * (scale - alpha * v) + waveRate * w ≤ 12913860 := by
  let E : ℚ := 230998480631090733803881 / 267457562741807776406250000000000
  let x : ℚ := 95144837065599587827262500000000000 / 230998480631090733803881
  have sq : (waveRate * w)^2 ≤ (12913860 - topRate * (scale - alpha * v))^2 := by
    have h := mul_nonneg (show 0 ≤ E by norm_num [E]) (sq_nonneg (v - x))
    have h' := mul_le_mul_of_nonneg_left hw (sq_nonneg waveRate)
    unfold waveRate topRate scale beta alpha at *
    unfold E x at h
    linarith only [h, h']
  have h : 0 ≤ 12913860 - topRate * (scale - alpha * v) := by
    unfold topRate scale alpha
    linarith
  by_contra! hbad
  have h₁ : 0 < waveRate * w - (12913860 - topRate * (scale - alpha * v)) := by linarith
  have h₂ : 0 < waveRate * w + (12913860 - topRate * (scale - alpha * v)) := by linarith
  linarith only [mul_pos h₁ h₂, sq]

theorem degree1377 (v w x err : ℚ) (hv : 0 ≤ v)
    (hw : w^2 ≤ 4 * beta * v * (scale - (alpha + beta) * v) + 1)
    (tail : err ≤ 106 / 333 *
      ((1 / (1377 * 1378) + 2 / (1377 * 1379)) * (scale - alpha * v) +
      ((2 * 1377 + 1) / (2 * 1377 * 1378) + 356 / (1000 * 1377)) / 2 * w) +
      2 / 1377^2) :
    gamma / gap * multiplier x * err ≤ 100264 / 10^9 := by
  have hw' := envelope v w hv hw
  have hh : err ≤ 106 / 333 * 12913860 + 2 / 1377^2 := by
    dsimp only [topRate, waveRate] at hw'
    linarith only [hw', tail]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (RawCost.mult_limits x).2
      (show 0 ≤ gamma / gap by norm_num [gamma, gap, scale, alpha]))
    (show (0:ℚ) ≤ 106 / 333 * 12913860 + 2 / 1377^2 by norm_num)
  exact ((mul_le_mul_of_nonneg_left hh (RawCost.factor_nonneg x)).trans hm).trans
    (by norm_num [gamma, gap, scale, alpha])

end PooledCost.ProposalSeries
