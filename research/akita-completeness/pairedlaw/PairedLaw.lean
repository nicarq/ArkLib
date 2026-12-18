import Mathlib

open Finset

namespace AkitaPairedLaw

noncomputable def gate (r x : ℝ) : ℝ := 1-r/4+r/4*Real.cos (2*x)

noncomputable def mass (r : ℝ) : Fin 3 → ℝ := ![1-r/4, r/8, r/8]

def phase (x : ℝ) : Fin 3 → ℝ := ![0, 2*x, -(2*x)]

theorem expLower (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1-t+t^2/2 := by
  have h : 0 ≤ 1-t+t^2/2 := by nlinarith [sq_nonneg (t-1)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg ht) h)
  nlinarith [sq_nonneg (t^2)]

theorem gateUpper (r x : ℝ) :
    gate r x ≤ Real.exp (-(r*((1-|Real.cos x|)*(2-(1-|Real.cos x|))/2))) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold gate
  rw [Real.cos_two_mul]
  nlinarith only [show r*|Real.cos x|^2 = r*(Real.cos x)^2 by rw [sq_abs]]

theorem gateLower (r x : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Real.exp (-(r*(1-|Real.cos x|))) ≤ gate r x := by
  have ha : 0 ≤ 1-|Real.cos x| := sub_nonneg.mpr (Real.abs_cos_le_one x)
  refine (expLower _ (mul_nonneg hr ha)).trans ?_
  unfold gate
  rw [Real.cos_two_mul]
  have b := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (1-|Real.cos x|))
  nlinarith only [b,show r*|Real.cos x|^2 = r*(Real.cos x)^2 by rw [sq_abs]]

theorem massLaw (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∑ j, mass r j)=1 ∧ ∀ j, 0 ≤ mass r j := by
  constructor
  · simp [Fin.sum_univ_succ, mass]
    ring
  · intro j
    fin_cases j <;> simp [mass] <;> linarith

theorem localFourier (r x : ℝ) :
    (gate r x : ℂ) =
      ∑ j, (mass r j : ℂ)*Complex.exp ((phase x j : ℂ)*Complex.I) := by
  simp [gate,mass,phase,Fin.sum_univ_succ,Complex.exp_mul_I,Complex.ofReal_cos]
  ring

theorem productFourier {ι : Type*} [Fintype ι] [DecidableEq ι] (r x : ι → ℝ) :
    (∏ i, (gate (r i) (x i) : ℂ)) =
      ∑ f : ι → Fin 3, (∏ i, (mass (r i) (f i) : ℂ)) *
        Complex.exp (∑ i, (phase (x i) (f i) : ℂ)*Complex.I) := by
  simp_rw [localFourier]
  rw [Fintype.prod_sum]
  refine sum_congr rfl ?_
  intro f _
  rw [prod_mul_distrib,Complex.exp_sum]

theorem phaseSum {ι : Type*} [Fintype ι] (f : ι → ℝ) (j : Fin 3) :
    phase (∑ i, f i) j = ∑ i, phase (f i) j := by
  fin_cases j <;> simp [phase, Finset.mul_sum, Finset.sum_neg_distrib]

theorem separateTerms {S T A : Type*} [Fintype S] [Fintype T] [Fintype A]
    [DecidableEq S] [DecidableEq T] (r : S → ℝ) (w : T → A → ℂ)
    (v : T → A → S → ℝ) :
    (∑ x : T → A, (∏ j, w j (x j)) *
      ∏ s, (gate (r s) (∑ j, v j (x j) s) : ℂ)) =
    ∑ y : S → Fin 3, (∏ s, (mass (r s) (y s) : ℂ)) *
      ∏ j, ∑ i, w j i *
        Complex.exp (∑ s, (phase (v j i s) (y s) : ℂ)*Complex.I) := by
  simp_rw [productFourier, Fintype.prod_sum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  refine sum_congr rfl ?_
  intro x _
  rw [prod_mul_distrib, ← Complex.exp_sum]
  simp_rw [phaseSum, Complex.ofReal_sum, Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset S)) (t := (univ : Finset T))]
  ring

theorem signAverage (x : ℂ) :
    (Complex.exp (x*Complex.I)+Complex.exp (-x*Complex.I))/2 = Complex.cos x := by
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

theorem twoSides (x y : ℝ) (p : ℕ) :
    |(x+y)/2|^p ≤ (|x|^p+|y|^p)/2 := by
  have h : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x^p) := convexOn_pow p
  have a := h.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (abs_nonneg y))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at a
  have b : |(x+y)/2| ≤ 1/2*|x|+1/2*|y| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le x y]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) b p) (by linarith)

theorem thirdMoment {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |f i|^3)^2 ≤
    (∑ i ∈ s, w i * |f i|^2)*(∑ i ∈ s, w i * |f i|^4) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    exact mul_nonneg (hw i hi) (by positivity)
  · intro i hi
    exact mul_nonneg (hw i hi) (by positivity)
  · intro i _
    exact le_of_eq (by ring)

theorem siteCharge {ι : Type*} (s : Finset ι) (w y n : ι → ℝ)
    (a b m : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, a-b*n i ≤ y i) (ht : ∑ i ∈ s, w i = 6119/200)
    (hs : ∑ i ∈ s, w i*n i ≤ 32*m*(49/200)) :
    a*(6119/200)-32*m*(49/200)*b ≤ ∑ i ∈ s, w i*y i := by
  have h' := sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi))
  simp_rw [mul_sub, mul_left_comm (w _) b, sum_sub_distrib, ← sum_mul, ← mul_sum, ht] at h'
  nlinarith only [h',mul_le_mul_of_nonneg_left hs hb]

theorem fixedMask {K : Type*} [Field K] {α : Type*} (f : α → K)
    (hf : Function.Injective f) (m z : K) (hm : m ≠ 0) (u v : α)
    (hu : m*f u+z=0) (hv : m*f v+z=0) : u=v := by
  exact hf (mul_left_cancel₀ hm (add_right_cancel (hu.trans hv.symm)))

theorem entirePacket (x : ℕ) :
    (256*x+256)/6-(256*x+5)/6=42 := by omega

theorem missingTail (n r : ℕ) (hr : 2006 ≤ 2*r) (h : 42*n+r ≤ 1152) :
    n ≤ 3 := by omega

theorem sameColumn (x c j : ℕ) (h : 6*c+2=256*x+j) :
    6*(c+171)=256*(x+4)+j := by omega

theorem balancedCopy (x : ℤ) (hx : -2 ≤ x) (hx' : x ≤ 2) :
    (64*x+4)%8-4=0 ∧ (8*x+4)%8-4=0 ∧ (x+4)%8-4=x := by omega

theorem noWrap : (51:ℕ)*1024*64 < 4294967197/2 ∧ (2:ℕ)*127^2 < 4294967197 := by
  norm_num

theorem traceScale : (9:ℝ)*52 ≤ (126976*(170374/1000000000))^2 := by norm_num

theorem exceptionBudget : (57:ℚ)/2^128+96/2^128 < 1/2^120 := by norm_num

end AkitaPairedLaw
