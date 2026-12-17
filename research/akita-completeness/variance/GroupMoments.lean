import Mathlib

open Finset

namespace ImageVariance

variable {ι : Type*} [Fintype ι]

theorem weightedCS (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i*x i*y i)^2 ≤ (∑ i, w i*x i^2)*(∑ i, w i*y i^2) := by
  have L (z : ι → ℝ) : ∑ i, (Real.sqrt (w i)*z i)^2 = ∑ i, w i*z i^2 := by
    exact sum_congr rfl fun i _ ↦ by rw [mul_pow,Real.sq_sqrt (hw i)]
  have e := sum_mul_sq_le_sq_mul_sq univ (fun i ↦ Real.sqrt (w i)*x i)
    (fun i ↦ Real.sqrt (w i)*y i)
  rw [L,L] at e
  refine le_trans (le_of_eq ?_) e
  congr 1
  apply sum_congr rfl
  intro i _
  linear_combination -x i*y i*Real.sq_sqrt (hw i)

theorem densitySquare (w r : ι → ℝ) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hd : ∀ i, r i ≤ d)
    (norm : ∑ i, w i = 1) (mean : ∑ i, w i*r i = 1) :
    ∑ i, w i*(r i-1)^2 ≤ d-1 := by
  calc
    _ ≤ ∑ i, ((d-2)*(w i*r i)+w i) := by
      refine sum_le_sum fun i _ ↦ ?_
      linarith only [mul_nonneg (mul_nonneg (hw i) (hr i)) (sub_nonneg.mpr (hd i))]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, mean, norm]; ring

theorem densityDeviation (w r f : ι → ℝ) (d : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∑ i, w i*(r i-1)^2 ≤ d-1) :
    ((∑ i, w i*r i*f i)-(∑ i, w i*f i))^2 ≤ (d-1)*(∑ i, w i*f i^2) := by
  have h := weightedCS w (fun i ↦ r i-1) f hw
  rw [← sum_sub_distrib]
  have e : ∑ i, (w i*r i*f i-w i*f i) = ∑ i, w i*(r i-1)*f i :=
    sum_congr rfl fun i _ ↦ by ring
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_right hd (sum_nonneg fun i _ ↦
    mul_nonneg (hw i) (sq_nonneg _)))

theorem compareVariance (w r f : ι → ℝ) (d m : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, r i ≤ d) (hn : ∑ i, w i*r i = 1)
    (hm : ∑ i, w i*r i*f i = m) :
    (∑ i, w i*r i*(f i-m)^2)+m^2 ≤ d*∑ i, w i*f i^2 := by
  have e : (∑ i, w i*r i*(f i-m)^2) =
      (∑ i, w i*r i*f i^2)-2*m*(∑ i, w i*r i*f i)+m^2*(∑ i, w i*r i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h : ∑ i, w i*r i*f i^2 ≤ d*∑ i, w i*f i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    linarith only [mul_nonneg (mul_nonneg (hw i) (sq_nonneg (f i))) (sub_nonneg.mpr (hd i))]
  rw [hn,hm] at e
  linarith only [e,h]

theorem lowerVariance (v q a b t d : ℝ) (ha : a^2 ≤ (d-1)*v)
    (hb : (b-v)^2 ≤ (d-1)*q) (ht : (d-1)*q ≤ t^2) (ht' : 0 ≤ t) :
    (2-d)*v-t ≤ b-a^2 := by
  have h : -(b-v) ≤ t := by nlinarith only [hb,ht,ht',sq_nonneg (b-v+t)]
  linarith only [ha,h]

omit [Fintype ι] in
theorem zeroCovariance (s : Finset ι) (x y : ι → ℝ)
    (h : ∑ i ∈ s, x i*y i = 0) :
    ∑ i ∈ s, (x i+y i)^2 = (∑ i ∈ s, x i^2)+(∑ i ∈ s, y i^2) := by
  calc
    _ = ∑ i ∈ s, (x i^2+y i^2+2*(x i*y i)) := sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,← mul_sum,h]; ring

theorem mixedFourth (f g : ι → ℝ) (h₁ : ∑ i, f i^3*g i = 0)
    (h₂ : ∑ i, f i*g i^3 = 0) :
    ∑ i, (f i+g i)^4 = (∑ i, f i^4)+(∑ i, g i^4)+6*(∑ i, f i^2*g i^2) := by
  calc
    _ = ∑ i, (f i^4+g i^4+6*(f i^2*g i^2)+4*(f i^3*g i)+4*(f i*g i^3)) :=
      sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by simp only [sum_add_distrib,← mul_sum,h₁,h₂]; ring

end ImageVariance
