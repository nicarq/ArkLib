import Pool.GridExisting
import Mathlib.Tactic.Linarith

namespace PooledCost.ResidualCubic

open GridSupport ImageReserve

def old (v e : ℚ) := baseline + rate*(v+4/3*v^2) + e

def revised (v e : ℚ) := baseline + rate*(v+20/17*v^2+32/51*v^3) + e

theorem reciprocal (v e : ℚ) (lo : -9/8 ≤ v) (hi : v ≤ 1/4) (he : 0 ≤ e) :
    rate*v ≤ (1-v)*(revised v e-baseline) := by
  unfold revised
  linarith only [mul_nonneg (show 0 ≤ 1-v by linarith only [hi]) he,
    mul_nonneg rate_positive.le (mul_nonneg (sq_nonneg v)
      (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)))]

theorem cubic (v e : ℚ) (lo : -9/8 ≤ v) (he : 0 ≤ e) (h : Offers v (old v e)) :
    Offers v (revised v e) := by
  rcases le_total v (1/4) with small | high
  · have hr := reciprocal v e lo small he
    have hp : 9/17*rate ≤ baseline := by
      norm_num [baseline, rate, scale, gamma, beta, alpha, gap]
    have hx : 0 < 1-v := by linarith only [small]
    have pos : 0 ≤ revised v e := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [hr,mul_le_mul_of_nonneg_left hp hx.le,
        mul_nonneg rate_positive.le (sub_nonneg.mpr lo)]
    refine ⟨pos,fun _ => hr,low_rising v _ (by linarith only [small]) hr,?_⟩
    unfold upper
    linarith only [small,pos]
  have lift : old v e ≤ revised v e := by
    unfold old revised
    linarith only [mul_nonneg rate_positive.le
      (mul_nonneg (sq_nonneg v) (sub_nonneg.mpr high))]
  refine ⟨h.1.trans lift,?_,h.2.2.1.trans lift,h.2.2.2.trans lift⟩
  intro small
  exact (h.2.1 small).trans (mul_le_mul_of_nonneg_left (sub_le_sub lift (le_refl baseline))
    (by linarith only [small]))

end PooledCost.ResidualCubic
