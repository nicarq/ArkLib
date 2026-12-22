import Pool.ResidualProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.ShiftedReserve

theorem segment (x r h t : ℚ) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (start : x ≤ 4/5 → 1 ≤ (1-x)*h)
    (upper : 4/5 ≤ x → 5 ≤ h) (finish : 5 ≤ h + t*(4/5-x)) :
    multiplier (x+r) ≤ h + t * max r 0 := by
  have hr := mul_nonneg ht (le_max_right r 0)
  have hr' := mul_le_mul_of_nonneg_left (le_max_left r 0) ht
  by_cases past : 4/5 ≤ x
  · linarith only [upper past, hr, (RawCost.mult_limits (x+r)).2]
  have hx : x ≤ 4/5 := (lt_of_not_ge past).le
  unfold multiplier
  split
  · linarith only [hh,hr]
  split
  · rename_i hlow
    have hp : 0 < 1-(x+r) := by linarith only [hlow]
    rw [div_le_iff₀ hp]
    rcases le_total r 0 with neg | pos
    · linarith only [start hx, mul_nonneg hp.le hr, mul_nonpos_of_nonpos_of_nonneg neg hh]
    rw [max_eq_left pos]
    rcases le_total h (t/5) with slope | slope
    · linarith only [start hx, mul_nonneg pos (sub_nonneg.mpr slope),
        mul_nonneg (mul_nonneg pos ht) (sub_nonneg.mpr hlow)]
    · linarith only [finish, mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr slope),
        mul_nonneg (mul_nonneg pos ht) (sub_nonneg.mpr hlow)]
  · rename_i high
    linarith only [finish,hr', mul_nonneg ht (sub_nonneg.mpr (lt_of_not_ge high).le)]

theorem tail (x a b c : ℚ) (hc : 0 < c) (disc : b^2 ≤ 4*c*a) :
    0 ≤ a + b*x + c*x^2 := by
  have h : 0 ≤ 4*c*(a+b*x+c*x^2) := by
    linarith only [disc,sq_nonneg (2*c*x+b)]
  exact nonneg_of_mul_nonneg_right h (by linarith only [hc])

theorem quadratic (x r a b c t : ℚ)
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 5 ≤ c) (ht : 0 ≤ t)
    (left : (b-1)^2 ≤ 4*(c-1)*a)
    (right : (b-t)^2 ≤ 4*c*(a+4*t/5-4)) :
    multiplier (x+r) ≤ 1+a+b*x+c*x^2+t*max r 0 := by
  have hlo : 1+x+x^2 ≤ 1+a+b*x+c*x^2 := by
    linarith only [tail x a (b-1) (c-1) (by linarith only [hc]) left]
  have hhi (pos : 0 ≤ x) : 1+x+5*x^2 ≤ 1+a+b*x+c*x^2 := by
    linarith only [ha,mul_le_mul_of_nonneg_right hb pos,mul_le_mul_of_nonneg_right hc (sq_nonneg x)]
  refine segment x r _ t ht (by linarith only [hlo,sq_nonneg (x+1/2)]) ?_ ?_ ?_
  · intro hx
    have hp : 0 ≤ 1-x := by linarith only [hx]
    rcases le_total x 0 with neg | pos
    · linarith only [mul_le_mul_of_nonneg_left hlo hp,
        mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg x)]
    · linarith only [mul_le_mul_of_nonneg_left (hhi pos) hp,
        mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  · intro hx
    have pos : 0 ≤ x := by linarith only [hx]
    linarith only [hhi pos,hx,mul_le_mul_of_nonneg_left hx pos]
  · linarith only [tail x (a+4*t/5-4) (b-t) c (by linarith only [hc]) right]

theorem average {I : Type} [Fintype I] (u s a : I → ℚ)
    (hs : ∀ i, 0 < s i) (h : ∀ i, (u i)^2 ≤ s i * a i)
    (pos : 0 < ∑ i, s i) :
    (∑ i, u i)^2 ≤ (∑ i, s i) * ∑ i, a i := by
  let z := ∑ i, u i
  let w := ∑ i, s i
  have each (i : I) : 2*w*z*u i ≤ z^2*s i + w^2*a i := by
    apply le_of_mul_le_mul_left _ (hs i)
    linarith only [sq_nonneg (z*s i-w*u i),
      mul_le_mul_of_nonneg_left (h i) (sq_nonneg w)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at total
  apply le_of_mul_le_mul_left _ pos
  dsimp [z,w] at total
  linarith only [total]

end PooledCost.ShiftedReserve
