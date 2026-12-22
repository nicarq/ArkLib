import Pool.GridSupport
import Mathlib.Tactic.Linarith

namespace PooledCost.GridExisting

open GridSupport ImageReserve

theorem full (v a : ℚ) (ha : 0 ≤ a)
    (low : v ≤ 4/5 → rate*v ≤ (1-v)*(a-baseline))
    (mid : 4/5 ≤ v → v ≤ 1 → rising v ≤ a)
    (top : 1.0081273562128126 + 6.7253729909625*(v-99/100) ≤ a) :
    Offers v a := by
  have upper' : upper v ≤ a := by
    unfold upper
    rcases le_total v 0 with h | h
    · linarith only [ha,h]
    linarith only [top,h]
  refine ⟨ha, low, ?_, upper'⟩
  rcases le_total v (4/5) with h | h
  · exact low_rising v a h (low h)
  rcases le_total v 1 with h' | h'
  · exact mid h h'
  have h1 : 5*(1-baseline)+5*rate ≤ 5013/1000 := by
    norm_num [baseline, rate, scale, gamma, beta, alpha, gap]
  have h2 : 5*baseline-4 ≤ -7963/2000 := by
    norm_num [baseline, scale, gamma, beta, alpha, gap]
  unfold rising
  unfold upper at upper'
  linarith only [h', upper', h2, mul_le_mul_of_nonneg_right h1 (show 0 ≤ v by linarith only [h])]

theorem empty : Offers 0 baseline := by
  unfold Offers rising upper
  norm_num [baseline, rate, scale, gamma, beta, alpha, gap]

end PooledCost.GridExisting
