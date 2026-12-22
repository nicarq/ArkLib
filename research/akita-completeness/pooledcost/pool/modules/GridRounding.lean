import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PooledCost.GridRounding

def factor (p x : ℚ) := 1 + p * x * (1 - x)

theorem single (p h x a b c upper : ℚ) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hac : a ≤ c) (hb : 2 * b ≤ a + c)
    (grid : 4/5 * p * h^2 * upper ≤
      a + c - 2*b - p*h*(c-a) - p*h^2*(c+a)) :
    4/5 * p * h^2 * upper ≤
      factor p (x-h) * a + factor p (x+h) * c - 2 * factor p x * b := by
  have ha := mul_nonneg (mul_nonneg (mul_nonneg hp hx) (sub_nonneg.mpr hx'))
    (sub_nonneg.mpr hb)
  have hc := mul_nonneg (mul_nonneg (mul_nonneg hp hh) (sub_nonneg.mpr hx'))
    (sub_nonneg.mpr hac)
  unfold factor
  linarith only [grid, ha, hc]

theorem paired (p h x y : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    -(4*p + 3*p^2)*h^2 ≤ factor p (x-h) * factor p (y+h) +
      factor p (x+h) * factor p (y-h) - 2 * factor p x * factor p y := by
  have hxy : 0 ≤ 1 - (1 - 2*x)*(1 - 2*y) := by
    linarith only [mul_nonneg hx (sub_nonneg.mpr hy'), mul_nonneg hy (sub_nonneg.mpr hx')]
  have hsq : 0 ≤ p^2*h^2 := by positivity
  have hfour : 0 ≤ p^2*h^4 := by positivity
  unfold factor
  linarith only [mul_nonneg hsq hxy, mul_nonneg hsq (sq_nonneg (x-1/2)),
    mul_nonneg hsq (sq_nonneg (y-1/2)), hfour]

theorem move {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (w : ι → κ → ℚ) (g : ι → ℚ) (f : κ → ℚ)
    (hw : ∀ i j, 0 ≤ w i j) (inflow : ∀ i, ∑ j ∈ t, w i j = 1)
    (load : ∀ j, ∑ i ∈ s, w i j ≤ 23/59)
    (hf : ∀ j, 0 ≤ f j) (price : ∀ i j, 0 < w i j → g i ≤ f j) :
    ∑ i ∈ s, g i ≤ 23/59 * ∑ j ∈ t, f j := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, w i j * g i := by simp only [← Finset.sum_mul, inflow, one_mul]
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, w i j * f j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases (hw i j).eq_or_lt with hz | hz
      · rw [← hz, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (price i j hz) hz.le
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (load j) (hf j)

theorem aggregate (p h z left right total : ℚ) (hp : 0 ≤ p) (hsmall : p ≤ 1/50)
    (hz : 0 ≤ z) (hl : 4/5 * p * h^2 * z ≤ 23/59 * left)
    (hr : 4/5 * p * h^2 * z ≤ 23/59 * right)
    (hc : -(4*p + 3*p^2) * h^2 * z ≤ total) :
    0 ≤ left + right + total := by
  have hpos : 0 ≤ p*h^2*z := by positivity
  linarith only [hl, hr, hc, hpos, mul_le_mul_of_nonneg_right hsmall hpos]

end PooledCost.GridRounding
