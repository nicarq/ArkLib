import Pool.ResidualCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.TiltedResidual

open GridSupport ImageReserve ResidualCubic

def linear (l t : ℚ) := 2*l*t+(1+l)*t^2
def constant (l t : ℚ) := l*t^2
def tilt (l t v : ℚ) := v^2-linear l t*v-constant l t
def amount (l t u v e : ℚ) := old v e + rate*u*(v-1/4)*tilt l t v

theorem identity (l t u v e : ℚ) (hs : u*((1+l)*(1+t)^2)=4/3) :
    (1-v)*(amount l t u v e-baseline)-rate*v =
      (1-v)*e+rate*u*(v+l)*(1/4-v)*(v+t)^2 := by
  unfold amount old tilt linear constant
  linarith only [congrArg (fun z : ℚ => rate*(v-1/4)*v^2*z) hs]

theorem comparison (l t u v e : ℚ)
    (hs : u*((1+l)*(1+t)^2)=4/3) (hu : 0 ≤ u)
    (hl : l ≤ 9/8) (lo : -l ≤ v) (he : 0 ≤ e)
    (vertex : linear l t ≤ 1/2) (edge : 0 ≤ tilt l t (1/4))
    (prior : Offers v (old v e)) :
    Offers v (amount l t u v e) := by
  rcases le_total v (1/4) with small | high
  · have hx : 0 < 1-v := by linarith only [small]
    have hr : rate*v ≤ (1-v)*(amount l t u v e-baseline) := by
      have m : 0 ≤ rate*u*(v+l)*(1/4-v)*(v+t)^2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg rate_positive.le hu)
          (by linarith only [lo])) (sub_nonneg.mpr small)) (sq_nonneg _)
      linarith only [identity l t u v e hs,m,mul_nonneg hx.le he]
    have hp : 9/17*rate ≤ baseline := by
      norm_num [baseline, rate, scale, gamma, beta, alpha, gap]
    have pos : 0 ≤ amount l t u v e := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [hr,mul_le_mul_of_nonneg_left hp hx.le,
        mul_nonneg rate_positive.le (show 0 ≤ v+9/8 by linarith only [lo,hl])]
    refine ⟨pos,fun _ => hr,low_rising v _ (by linarith only [small]) hr,?_⟩
    unfold upper
    linarith only [small,pos]
  have lift : old v e ≤ amount l t u v e := by
    unfold amount
    apply le_add_of_nonneg_right
    apply mul_nonneg (mul_nonneg (mul_nonneg rate_positive.le hu) (sub_nonneg.mpr high))
    unfold tilt at *
    linarith only [edge,mul_nonneg (sub_nonneg.mpr high)
      (show 0 ≤ v+1/4-linear l t by linarith only [high,vertex])]
  refine ⟨prior.1.trans lift,?_,prior.2.2.1.trans lift,prior.2.2.2.trans lift⟩
  intro small
  exact (prior.2.1 small).trans (mul_le_mul_of_nonneg_left (sub_le_sub lift (le_refl baseline))
    (by linarith only [small]))

end PooledCost.TiltedResidual
