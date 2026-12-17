import Mathlib

open Finset Real

namespace ResponsePowers

variable {ι : Type*}

theorem chord (s : Finset ι) (p a b : ι → ℝ) (u v t : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (l : ∑ i ∈ s, p i*exp (a i*u+b i) ≤ 1)
    (r : ∑ i ∈ s, p i*exp (a i*v+b i) ≤ 1) :
    ∑ i ∈ s, p i*exp (a i*((1-t)*u+t*v)+b i) ≤ 1 := by
  have e : ∑ i ∈ s, p i*exp (a i*((1-t)*u+t*v)+b i) ≤
      (1-t)*(∑ i ∈ s, p i*exp (a i*u+b i))+t*(∑ i ∈ s, p i*exp (a i*v+b i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := convexOn_exp.2 (Set.mem_univ (a i*u+b i)) (Set.mem_univ (a i*v+b i))
      (sub_nonneg.mpr ht') ht (by ring)
    simp only [smul_eq_mul] at h
    rw [show a i*((1-t)*u+t*v)+b i = (1-t)*(a i*u+b i)+t*(a i*v+b i) by ring]
    exact (mul_le_mul_of_nonneg_left h (hp i hi)).trans_eq (by ring)
  linarith only [e,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left r ht]

theorem retainedLoss (front extra missing active weight : ℝ)
    (he : extra ≤ 5*active) (hm : missing ≤ 2*active)
    (h : weight = front+extra+missing) :
    245*weight-765*active ≤ 245*front+190*extra := by
  linarith

theorem fourVertices (p q r w : ℝ) (hw : 0 ≤ w) (bound : w ≤ 1/256) :
    w*(6*(p^2+q^2+r^2)+24*(p*q+p*r+q*r)) ≤ 2/16*(p^2+q^2+r^2) := by
  have h : 6*(p^2+q^2+r^2)+24*(p*q+p*r+q*r) ≤ 30*(p^2+q^2+r^2) := by
    linarith only [sq_nonneg (p-q),sq_nonneg (p-r),sq_nonneg (q-r)]
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_right bound (show 0 ≤ p^2+q^2+r^2 by positivity),
    sq_nonneg p, sq_nonneg q, sq_nonneg r]

theorem threeVertices (p q w : ℝ) (bound : w ≤ 1/64) :
    w*(6*p^2*q^2) ≤ 2/16*(p^2*q^2) := by
  linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ p^2*q^2 by positivity),
    show 0 ≤ p^2*q^2 by positivity]

theorem twoVertices (p w : ℝ) (bound : w ≤ 1/16) :
    w*p^4 ≤ 1/16*p^4 := mul_le_mul_of_nonneg_right bound (by positivity)

theorem rawMoment (z d a b v : ℝ)
    (h : z ≤ 1/16*d + 2/16*a + 2/16*b) (s : d+2*a+2*b ≤ (16*v)^2) :
    z ≤ 16*v^2 := by linarith

theorem gramBound (s : Finset ι) (p q : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : ∑ i ∈ s, (p i)^2 ≤ a^2)
    (hq : ∑ i ∈ s, (q i)^2 ≤ b^2) :
    ∑ i ∈ s, (p i+q i)^2 ≤ (a+b)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s p q
  have hq' : 0 ≤ ∑ i ∈ s, (q i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have c := h.trans (mul_le_mul hp hq hq' (sq_nonneg a))
  have e : ∑ i ∈ s, p i*q i ≤ a*b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact c
  simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith only [hp,hq,e]

theorem uniformFourth (u w a t : ℝ)
    (h : a ≤ 3*u^2) (m : t ≤ 3*w^2) :
    a+6*u*w+t ≤ 3*(u+w)^2 := by linarith

theorem weightedFourth (s : Finset ι) (w x y : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∑ i ∈ s, w i*(x i)^4 ≤ a^4)
    (hy : ∑ i ∈ s, w i*(y i)^4 ≤ b^4) :
    ∑ i ∈ s, w i*(x i+y i)^4 ≤ (a+b)^4 := by
  have bound (i : ι) : (x i+y i)^4 ≤
      (a+b)^3/a^3*(x i)^4+(a+b)^3/b^3*(y i)^4 := by
    have cv := (Even.convexOn_pow (show Even 4 from by decide) (𝕜 := ℝ)).2
      (Set.mem_univ (x i/a)) (Set.mem_univ (y i/b))
      (show 0 ≤ a/(a+b) by positivity) (show 0 ≤ b/(a+b) by positivity)
      (by field_simp)
    simp only [smul_eq_mul] at cv
    have e : a/(a+b)*(x i/a)+b/(a+b)*(y i/b)=(x i+y i)/(a+b) := by field_simp
    rw [e,div_pow,div_le_iff₀ (by positivity)] at cv
    exact cv.trans_eq (by field_simp)
  have h : ∑ i ∈ s, w i*(x i+y i)^4 ≤
      (a+b)^3/a^3*(∑ i ∈ s,w i*(x i)^4)+(a+b)^3/b^3*(∑ i ∈ s,w i*(y i)^4) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (bound i) (hw i hi)).trans_eq (by ring)
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hy (by positivity))).trans_eq (by field_simp))

end ResponsePowers
