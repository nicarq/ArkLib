import Mathlib

namespace Harmonic

theorem pinch (x y z : ℝ) : 2*x*y*z^2 ≤ (x^2+y^2)*z^2 := by
  linarith only [mul_nonneg (sq_nonneg (x-y)) (sq_nonneg z)]

theorem removeDiagonal (d r : ℝ) : -4*r^2 + 6*d^2*r - 3*d^4 ≤ 0 := by
  linarith only [sq_nonneg (4*r-3*d^2),sq_nonneg (d^2)]

theorem hollowTrace (t a b c d r : ℝ)
    (ha : r ≤ a) (hb : c ≤ b) (hd : -4*r+6*b-3*d ≤ 0) :
    t-4*a+4*b+2*c-3*d ≤ t := by
  linarith

theorem cycleError (p x : ℝ) (lo : 68 ≤ 100*p) (hi : 100*p ≤ 94) :
    100*p*x ≤ 81*x+13*|x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right hi h]
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_right lo h]

theorem oppositeProducts (a b c : ℝ) :
    |a*b|+|a*c|+|b*c| ≤ a^2+b^2+c^2 := by
  simp only [abs_mul]
  linarith only [sq_nonneg (|a|-|b|),sq_nonneg (|b|-|c|),sq_nonneg (|c|-|a|),
    sq_abs a,sq_abs b,sq_abs c]

theorem cycleBound (b u sum signed : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (h : 100*sum ≤ 81*signed+13*b) (hs : signed ≤ 2*u) :
    6*(94/100)*b+24*sum ≤ 9*b+39*u := by
  linarith

theorem rawFourth (a b d s t u q : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (h : s ≤ 2*t) (id : s^2 = d+2*a+2*b) (hadj : d+2*a ≤ 16*u)
    (hcost : 256*q ≤ 16*d+24*a+9*b+39*u) :
    256*q ≤ 18*t^2+232*u := by
  linarith only [ha,hu,id,hadj,hcost,pow_le_pow_left₀ hs h 2]

theorem scaledMoment (t u q v k : ℝ) (ht : 0 < t) (hv : k^2*t ≤ 8*v)
    (h : 256*q ≤ 18*t^2+232*u) (hu : 0 ≤ u) :
    k^4*q ≤ (18*t^2+232*u)*v^2/(4*t^2) := by
  rw [le_div_iff₀ (by positivity : 0 < 4*t^2)]
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ k^4*t^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hv 2) (show 0 ≤ 18*t^2+232*u by positivity)
  linarith only [h₁,h₂]

end Harmonic
