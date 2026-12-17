import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace AkitaRaw

theorem productCos (a b : ℝ) :
    (1+a*b)^2 ≤ (1+a^2)*(1+b^2) := by
  nlinarith [sq_nonneg (a-b)]

theorem fourResidues (a b c d : ℝ) :
    (a+2*b+2*c+2*d)^2 ≤ 13*(a^2+b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (2*a-b), sq_nonneg (2*a-c), sq_nonneg (2*a-d),
    sq_nonneg (2*b-2*c), sq_nonneg (2*b-2*d), sq_nonneg (2*c-2*d)]

theorem largeTraceCore (p : ℝ)
    (hp : (1-p-6674/1000000)*(856959040-752500000)^2 ≤ 67152936^2) :
    58/100 < p := by linarith

theorem largeTraceSix (p : ℝ)
    (hp : (1-p-6674/1000000)*(1111956608-996000000)^2 ≤ 72103818^2) :
    606/1000 < p := by linarith

theorem quarticNonpos (x : ℝ) (hx : x ≤ 0) :
    -x^4+3*x^2+2*x ≤ 0 := by
  have h : -x^4+3*x^2+2*x=x*(2-x)*(1+x)^2 := by ring
  rw [h]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hx (by linarith)) (sq_nonneg _)

theorem quarticCap (x : ℝ) :
    -x^4+3*x^2+2*x ≤ 97/20 := by
  nlinarith only [sq_nonneg (x^2-28/15), sq_nonneg (x-15/11)]

theorem positivePart (p m : ℝ) (h : m ≤ 15/100) (hc : 3/10-m ≤ 97/20*p) :
    3/97 ≤ p := by linarith

theorem firstRaw (p r h : ℝ) (hp : 606/1000 ≤ p) (hr : 3*p/97 ≤ r)
    (he : r-h ≤ 1/2^182) : 187/10000 < h := by linarith

theorem flatHigh (u h w : ℝ) (hu : u ≤ 3483648) (hh : h ≤ 860952)
    (hw : w ≤ 17*u+17*64*h) : w ≤ 996000000 := by linarith

theorem responseSum (z u h : ℝ) (hz : z=32*h+u) :
    1024*(u^2+h^2)=1025*u^2+z^2+z+2*(-z*(u+1/2)) := by
  rw [hz]
  ring

theorem crossTangent (x y a : ℝ) (ha : 0 < a) :
    2*x*y ≤ a*x^2+y^2/a := by
  apply (mul_le_mul_iff_of_pos_left ha).mp
  rw [mul_add, mul_div_cancel₀ _ (ne_of_gt ha)]
  nlinarith only [sq_nonneg (a*x-y)]

theorem penaltyFactor (x a : ℝ) :
    (1+4*a*x)+(1+x+2*a*x^2)*(2*a*x-1)=x*(6*a-1+4*a^2*x^2) := by ring

theorem combo (p y c d : ℝ) (hd : p ≤ d) (hc : 0 ≤ c) :
    p*(1+y+c*y^2) ≤ p+y+(p-1)*y+d*c*y^2 := by
  have h := mul_le_mul_of_nonneg_right hd (mul_nonneg hc (sq_nonneg y))
  linarith only [h]

theorem conditionalRaw (w v : ℝ) (hw : w ≤ 860311425)
    (hv : v ≤ 24050000+989*w/1000000) : v+49152 ≤ 24950000 := by linarith

#print axioms productCos
#print axioms fourResidues
#print axioms largeTraceCore
#print axioms largeTraceSix
#print axioms quarticNonpos
#print axioms quarticCap
#print axioms positivePart
#print axioms flatHigh
#print axioms firstRaw
#print axioms responseSum
#print axioms crossTangent
#print axioms penaltyFactor
#print axioms combo
#print axioms conditionalRaw
end AkitaRaw
