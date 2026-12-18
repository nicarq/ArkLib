import Mathlib

open Finset

namespace AkitaRotation

theorem phaseNorm (x y : ℤ) : (x + y)^2 + (y - x)^2 = 2*(x^2 + y^2) := by ring

theorem repetitions (x : ℤ) : |x| ≤ x^2 := by
  rw [abs_le]
  constructor
  · rcases le_or_gt 0 x with h | h
    · nlinarith [sq_nonneg x]
    · have : x ≤ -1 := by omega
      nlinarith
  · rcases le_or_gt x 0 with h | h
    · exact h.trans (sq_nonneg _)
    · have : 1 ≤ x := by omega
      nlinarith

theorem circulantProduct (a b c : ℤ) :
    (a+b+c)*(a^2+b^2+c^2-a*b-b*c-c*a) = a^3+b^3+c^3-3*a*b*c := by ring

theorem zeroSumReadout (a b c d e f : ℤ) (h : a+c+e = 0) (k : b+d+f = 0) :
    3 ∣ a + 8*b + 8^2*c + 8^3*d + 8^4*e + 8^5*f := by omega

theorem equalReadout (a b : ℤ) :
    3 ∣ a + 8*b + 8^2*a + 8^3*b + 8^4*a + 8^5*b := by omega

theorem signUnique (s t w : ℤ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hw : w = 1 ∨ w = 2) (h : 3 ∣ w*s-w*t) : s = t := by
  rcases hw with rfl|rfl <;> omega

theorem mixedHolder {ι : Type*} (s : Finset ι) (v p r : ι → ℝ)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hv : ∑ i ∈ s, v i ^ 2 ≤ a^2)
    (hp : ∑ i ∈ s, p i ^ 4 ≤ b^4)
    (hr : ∑ i ∈ s, r i ^ 4 ≤ c^4) :
    ∑ i ∈ s, v i * (p i * r i) ≤ a * (b*c) := by
  have h : (∑ i ∈ s, (p i*r i)^2)^2 ≤ (b^2*c^2)^2 := by
    have h₁ := sum_mul_sq_le_sq_mul_sq s (fun i => p i ^ 2) (fun i => r i ^ 2)
    simp only [← pow_mul] at h₁
    simp_rw [mul_pow (p _) (r _)]
    have hr₀ : 0 ≤ ∑ i ∈ s, r i ^ 4 := by
      apply sum_nonneg
      intro i _
      exact Even.pow_nonneg (by decide : Even 4) _
    have hb₀ : 0 ≤ b ^ 4 := pow_nonneg hb _
    convert h₁.trans (mul_le_mul hp hr hr₀ hb₀) using 1
    ring
  have h₂ : (∑ i ∈ s, (p i*r i)^2) ≤ b^2*c^2 := by
    nlinarith [show 0 ≤ b^2*c^2 by positivity]
  have h₃ := (sum_mul_sq_le_sq_mul_sq s v (fun i => p i*r i)).trans
    (mul_le_mul hv h₂ (sum_nonneg fun i _ => sq_nonneg _) (by positivity))
  nlinarith [show 0 ≤ a*(b*c) by positivity]

theorem highSecond (x s h : ℝ) (hs : 0 < s) (hh : 0 ≤ h) :
    (x+h)^2 ≤ (s+h)/s*(x^2+h*s) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  nlinarith only [mul_nonneg hh (sq_nonneg (x-s))]

theorem highFourth (x t h : ℝ) (ht : 0 < t) (hh : 0 ≤ h) :
    (x+h)^4 ≤ ((t+h)/t)^3*(x^4+h*t^3) := by
  have h₁ := pow_le_pow_left₀ (sq_nonneg (x+h)) (highSecond x t h ht hh) 2
  have h₂ : (x^2+h*t)^2 ≤ (t+h)/t*(x^4+h*t^3) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    nlinarith only [mul_nonneg hh (sq_nonneg (x^2-t^2))]
  rw [mul_pow] at h₁
  convert h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) using 1 <;> ring

theorem cubicCorrection (x u : ℝ) (hu : 0 < u) :
    4*x^3 ≤ 3/u*x^4+u^3 := by
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hu]
  nlinarith only [mul_nonneg (sq_nonneg (x-u))
    (show 0 ≤ 3*x^2+2*x*u+u^2 by nlinarith [sq_nonneg (x+u),sq_nonneg x])]

theorem normalize (a b k w m p e c : ℝ) (ha : 0 < a) (hg : 0 < k-a*m)
    (h : (k-a*w)*p ≤ c*b*w+e) :
    (1-a*(w-m)/(k-a*m))*(p-c*b*m/(k-a*m)) ≤
      c*b*k/(a*(k-a*m))*(a*(w-m)/(k-a*m))+e/(k-a*m) := by
  have hg' := ne_of_gt hg
  have ha' := ne_of_gt ha
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h hg.le]

theorem baselineNonnegative (p c z : ℝ) (hc : 0 ≤ c) (hp : c/12 ≤ p) :
    0 ≤ p+c*(z+10/3*z^2) := by
  nlinarith only [hp,hc,mul_nonneg hc (sq_nonneg (z+3/20))]

theorem reciprocal (p c x e z : ℝ) (hc : 0 ≤ c) (hz : z ≤ 7/10)
    (h : (1-z)*(x-p) ≤ c*z+e) :
    x ≤ p+c*(z+10/3*z^2)+e/(1-z) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (show 0 < 1-z by linarith)]
  nlinarith only [h,mul_nonneg (mul_nonneg hc (sq_nonneg z))
    (show 0 ≤ 7/10-z by linarith)]

theorem largePrice (z : ℝ) (hz : 7/10 ≤ z) : 1 ≤ (z/(7/10))^6 := by
  exact one_le_pow₀ (by linarith)

theorem inverseMajorantPositive (z : ℝ) :
    0 ≤ 1+4*z+20*z^2+1000*z^6 := by
  nlinarith only [sq_nonneg (z+1/10),show 0 ≤ z^6 by positivity]

theorem fallbackPointwise (r a b : ℝ) (h : r ≤ a) : r ≤ b+max 0 (a-b) := by
  linarith only [h,le_max_right (0:ℝ) (a-b)]

theorem conditionalSplit (p g r t d : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : t*g ≤ d^2) (hr : t*r ≤ d^2) :
    t*(p*g+(1-p)*r) ≤ d^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left hg hp,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp')]

end AkitaRotation
