import Mathlib

open Finset Real

namespace Harmonic

def pairCost (a b x y : ℝ) : ℝ :=
  a*(x^2+y^2+6*x*y)-8*b*(x+y)^4

theorem quartic (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (x^2-y^2)]

theorem pairLoss (a b x y z t : ℝ) (hb : 0 ≤ b) :
    pairCost a b x y + pairCost a b z t + pairCost a b x z +
    pairCost a b y t + pairCost a b x t + pairCost a b y z ≤
    3*(a*(x+y+z+t)^2-b*(x+y+z+t)^4) := by
  unfold pairCost
  linarith only [mul_le_mul_of_nonneg_left (quartic (x+y) (z+t)) hb,
    mul_le_mul_of_nonneg_left (quartic (x+z) (y+t)) hb,
    mul_le_mul_of_nonneg_left (quartic (x+t) (y+z)) hb]

theorem supportingExp (x r : ℝ) : exp (-r)*(r-x+1) ≤ exp (-x) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (r-x)) (exp_pos (-r)).le
  rwa [← exp_add, show -r+(r-x) = -x by ring] at h

theorem matchingExp (loss x y z : ℝ) (h : x+y+z ≤ 3*loss) :
    3*exp (-loss) ≤ exp (-x)+exp (-y)+exp (-z) := by
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (-loss)).le,
    supportingExp x loss, supportingExp y loss, supportingExp z loss]

theorem cubicSaving (energy gamma first : ℝ) (hg : 0 ≤ gamma) (h : gamma ≤ first)
    (he : (261/10:ℝ)^2 ≤ energy) :
    844000*gamma ≤ 3/2*energy*(832-4)*first := by
  have ha : 844000 ≤ 3/2*energy*(832-4) := by linarith
  exact mul_le_mul ha h hg (by linarith)

theorem shiftSecond (s first second gamma v : ℝ) (hs : 0 ≤ s)
    (h : first ≤ -gamma) (hv : second ≤ v) :
    second + 2*s*first + s^2 ≤ v + s^2 - 2*s*gamma := by
  linarith only [mul_le_mul_of_nonneg_left h hs,hv]

theorem shiftFourth (s first second third fourth gamma v q : ℝ) (hs : 0 ≤ s)
    (h : first ≤ -gamma) (hv : second ≤ v) (ht : third ≤ -844000*gamma)
    (hq : fourth ≤ q) :
    fourth + 4*s*third + 6*s^2*second + 4*s^3*first + s^4 ≤
    q + s^4 - 4*s^3*gamma + 6*s^2*v - 4*s*844000*gamma := by
  linarith only [hq,mul_le_mul_of_nonneg_left ht hs,
    mul_le_mul_of_nonneg_left hv (sq_nonneg s),mul_le_mul_of_nonneg_left h (pow_nonneg hs 3)]

theorem mixedCubic {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i^3*y i)^2 ≤ (∑ i ∈ s, x i^4)*(∑ i ∈ s, x i^2*y i^2) := by
  convert sum_mul_sq_le_sq_mul_sq s (fun i ↦ x i^2) (fun i ↦ x i*y i) using 1
  · congr 1
    apply sum_congr rfl
    intros
    ring
  · congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem distanceGap (x y z l m : ℝ) (hx : l ≤ x) (hy : y ≤ m)
    (hz : 0 ≤ z) (h : x ≤ z+y) : (max 0 (l-m))^2 ≤ z^2 := by
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le hz (by linarith)) 2

theorem remainderFourth (x : ℝ) (h : x^2 ≤ 282*448^2) :
    x^4 ≤ 282*448^2*x^2 := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

end Harmonic
