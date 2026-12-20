import Pooling

open Finset

namespace AkitaCollective

theorem trial (k a b r y u : ℝ) (hr : 0 < r)
    (line : (k-a)*y ≤ b+u) (budget : a+b/r < k) (hb : 0 ≤ b) :
    y ≤ r + u/(k-a) := by
  have h : 0 < k-a := by linarith only [budget, div_nonneg hb hr.le]
  apply le_of_mul_le_mul_left _ h
  rw [mul_add, mul_div_cancel₀ _ h.ne']
  linarith only [line,(div_lt_iff₀ hr).mp (show b/r < k-a by linarith)]

theorem piece (a b x v m r : ℝ) (hb : 0 ≤ b)
    (line : v ≤ a+b*x) (moment : x ≤ m/r) :
    v ≤ a+(b*m)/r := by
  rw [mul_div_assoc]
  exact line.trans (by gcongr)

theorem poolMoments {ι : Type*} [Fintype ι] (w d : ι → ℝ) (a c p l f s e : ℝ)
    (mass : ∑ i, w i ≤ 1) (ha : 0 ≤ a) (hl : 0 < l)
    (hc : 0 ≤ c) (hp : 0 ≤ p)
    (mean : ∑ i, w i * d i ≤ f) (second : ∑ i, w i * d i ^ 2 ≤ s)
    (eighth : ∑ i, w i * d i ^ 8 ≤ e) :
    ∑ i, w i * (l*cost p c (a*d i/l)) ≤
      l*p + c*a*f + (4/3*c*a^2/l)*s + (5/4*a^8/l^7)*e := by
  have point (i : ι) : w i * (l*cost p c (a*d i/l)) =
      l*p*w i + c*a*(w i*d i) + (4/3*c*a^2/l)*(w i*d i^2) +
        (5/4*a^8/l^7)*(w i*d i^8) := by
    unfold cost
    field_simp
    ring
  simp_rw [point, sum_add_distrib, ← mul_sum]
  have t := mul_le_mul_of_nonneg_left mass (show 0 ≤ l*p by positivity)
  rw [mul_one] at t
  exact add_le_add (add_le_add (add_le_add t (mul_le_mul_of_nonneg_left mean (by positivity)))
    (mul_le_mul_of_nonneg_left second (by positivity)))
    (mul_le_mul_of_nonneg_left eighth (by positivity))

theorem clipped (a c p l d : ℝ) (ha : 0 ≤ a) (hl : 0 < l) (hc : 3/500 ≤ c)
    (hp : 0 ≤ p) (sat : 1 ≤ l*(5/4*(a*250/l)^8)) :
    min 1 (l*cost p c (max (-(1/4)) (a*d/l))) ≤
      l*cost p c (a*min 250 (max 0 d)/l) := by
  rcases le_total d 250 with h|h
  · rw [min_eq_right (max_le (by norm_num) h)]
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (increasing p c _ _ hc (le_max_left _ _) ?_) hl.le)
    exact max_le (by linarith [show 0 ≤ a*max 0 d/l by positivity])
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) hl.le)
  · rw [min_eq_left (h.trans (le_max_right _ _))]
    refine (min_le_left _ _).trans (sat.trans (mul_le_mul_of_nonneg_left ?_ hl.le))
    unfold cost
    have : 0 ≤ c := by linarith
    exact le_add_of_nonneg_left (by positivity)

end AkitaCollective
