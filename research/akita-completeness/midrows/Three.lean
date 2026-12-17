import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace AkitaThree

theorem cubic (x y s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) :
    3*s*y*x ≤ x^3 + s*y^2 + s^2*y := by
  by_cases h : 3*x ≤ s
  · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ s*y by positivity)
    nlinarith only [h', show 0 ≤ x^3 by positivity, show 0 ≤ s*y^2 by positivity]
  · apply le_of_mul_le_mul_left _ (show 0 < 4*s by positivity)
    have hr : 0 ≤ 4*x-s := by linarith
    nlinarith only [sq_nonneg (2*s*y+s^2-3*s*x),
      show 0 ≤ s*(x-s)^2*(4*x-s) from
        mul_nonneg (mul_nonneg hs.le (sq_nonneg _)) hr]

theorem tripleMoment {I : Type*} (t : Finset I) (f p : I → ℝ)
    (hf : ∀ i ∈ t, 0 ≤ f i) (hp : ∀ i ∈ t, 0 ≤ p i)
    (sumP : ∑ i ∈ t, p i = 1) {r v : ℝ}
    (sumR : ∑ i ∈ t, (p i)^2 = r) (hr : 0 < r)
    (sumV : ∑ i ∈ t, p i*f i = v) (hv : 0 < v) :
    v^3 ≤ r * ∑ i ∈ t, (f i)^3 := by
  have hh : ∀ i ∈ t, 3*v*(v/r)*(p i*f i) ≤
      (f i)^3 + v*(v/r)^2*(p i)^2 + (v^2*(v/r))*p i := by
    intro i hi
    have h := cubic (f i) (v/r*p i) v (hf i hi)
      (mul_nonneg (by positivity) (hp i hi)) hv
    convert h using 1 <;> ring
  have g := Finset.sum_le_sum hh
  rw [← mul_sum, sumV, sum_add_distrib, sum_add_distrib,
    ← mul_sum, sumR, ← mul_sum, sumP] at g
  field_simp at g
  nlinarith

theorem recoverTap {K : Type*} [Field K] (x y u v i : K)
    (h : x+i*y = u+i*v) (hy : y=v) : x=u := by
  rw [hy] at h
  exact add_right_cancel h

theorem kernelCoordinate {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (F : G →+ H) (sectionFn : H → G) (hs : ∀ x, F (sectionFn x) = x)
    (a b : G) (ha : F a = F b)
    (hk : a - sectionFn (F a) = b - sectionFn (F b)) :
    F (a - sectionFn (F a)) = 0 ∧ a=b := by
  constructor
  · rw [map_sub, hs, sub_self]
  · rw [ha] at hk
    rw [sub_eq_add_neg, sub_eq_add_neg] at hk
    exact add_right_cancel hk

theorem budget (x h c v : ℕ) (hx : x ≤ 21010000) (hh : h ≤ 1300000)
    (hc : c ≤ 49152) (hv : v ≤ 2590848) : x+h+c+v ≤ 24950000 := by omega

#print axioms cubic
#print axioms tripleMoment
#print axioms recoverTap
#print axioms kernelCoordinate
#print axioms budget
end AkitaThree
