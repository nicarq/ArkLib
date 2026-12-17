import Mathlib

open Finset Real

namespace Residue

theorem foldPair (u v t : ℤ) (hu : u - v = t) : t^2 ≤ 2*(u^2+v^2) := by
  rw [← hu]
  nlinarith [sq_nonneg (u+v)]

theorem split (z r a h δ t κ : ℝ)
    (hp : z ≤ a) (ht : z ≤ t) (tp : 0 ≤ t) (hk : 0 ≤ κ) (hh : r ≤ h) :
    ∃ X Y : ℝ, 0 ≤ X ∧ X ≤ t+κ ∧ 0 ≤ Y ∧ z+r+δ ≤ X+Y ∧
      X^2 ≤ (a+δ)^2 ∧ Y ≤ max 0 h+max 0 (δ-κ) := by
  refine ⟨max 0 (z+min δ κ), max 0 h+max 0 (δ-κ), le_max_left _ _, ?_,
    add_nonneg (le_max_left _ _) (le_max_left _ _), ?_, ?_, le_rfl⟩
  · apply max_le
    · linarith
    · linarith [min_le_right δ κ]
  · have d : δ ≤ min δ κ + max 0 (δ-κ) := by
      rcases le_total δ κ with l|l
      · rw [min_eq_left l]
        linarith [le_max_left (0:ℝ) (δ-κ)]
      · rw [min_eq_right l]
        linarith [le_max_right (0:ℝ) (δ-κ)]
    linarith [le_max_right (0:ℝ) h,le_max_right (0:ℝ) (z+min δ κ)]
  · rw [← sq_abs (a+δ)]
    apply pow_le_pow_left₀ (le_max_left _ _)
    exact max_le (abs_nonneg _) ((add_le_add hp (min_le_left δ κ)).trans (le_abs_self _))

theorem interiorPrice (x y g d : ℝ) (hg : 0 ≤ g) (h : g ≤ x+y) (hd : 0 < d) :
    d*g^2 ≤ (d+1)*(x^2+d*y^2) := by
  have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h 2) hd.le
  linarith only [p, sq_nonneg (x-d*y)]

theorem edgePrice (x y g d t : ℝ) (hx : x ≤ t) (h : g ≤ x+y)
    (ht : 0 ≤ t) (hd : 0 < d) (edge : (d+1)*t ≤ d*g) :
    t^2+d*(g-t)^2 ≤ x^2+d*y^2 := by
  have tg : 0 ≤ g-t := by
    apply nonneg_of_mul_nonneg_left _ hd
    linarith
  have grow := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ g-x) (by linarith : g-x ≤ y) 2) hd.le
  have cross := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr edge)
  linarith only [grow, cross, mul_nonneg (show 0 ≤ d+1 by positivity) (sq_nonneg (t-x))]

theorem priceBound (x y g d t a b v : ℝ) (hx : x ≤ t)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (h : g ≤ x+y) (hd : 0 < d) (hb : 0 ≤ b)
    (inside : d*g ≤ (d+1)*t → (d+1)*(v-a) ≤ b*(d*g^2))
    (outside : (d+1)*t ≤ d*g → v-a ≤ b*(t^2+d*(g-t)^2)) :
    v ≤ a+b*(x^2+d*y^2) := by
  rcases le_total (d*g) ((d+1)*t) with lo|hi
  · have step := (inside lo).trans (mul_le_mul_of_nonneg_left (interiorPrice x y g d hg h hd) hb)
    have h' : v-a ≤ b*(x^2+d*y^2) := by
      apply le_of_mul_le_mul_left _ (show 0 < d+1 by positivity)
      linarith only [step]
    linarith
  · have step := (outside hi).trans (mul_le_mul_of_nonneg_left
      (edgePrice x y g d t hx h ht hd hi) hb)
    linarith

theorem clippedMoment (x κ : ℝ) (hk : 0 < κ) :
    (max 0 (x-κ))^2 ≤ (5^10/(6^12*κ^10))*x^12 := by
  by_cases h : x ≤ κ
  · rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_right (by linarith : 0 ≤ x-κ)]
  have poly : 6^6*κ^5*(x-κ) ≤ 5^5*x^6 := by
    let u := x-κ
    have hu : 0 ≤ u := by unfold u; linarith
    have e : 5^5*x^6-6^6*κ^5*(x-κ) =
        (5*u-κ)^2*(125*u^4+800*u^3*κ+2190*u^2*κ^2+3344*u*κ^3+3125*κ^4) := by
      unfold u
      ring
    exact sub_nonneg.mp (by rw [e]; positivity)
  have hpos : 0 ≤ x-κ := by linarith
  have sq := pow_le_pow_left₀ (by positivity) poly 2
  field_simp
  linarith only [sq]

variable {ι : Type*} [Fintype ι]

theorem signTransform [DecidableEq ι] (t : ι → ℝ) :
    (∑ b : ι → Bool, ∏ i, (if b i then Complex.exp ((t i : ℂ)*Complex.I)
      else Complex.exp (-(t i : ℂ)*Complex.I))) = ∏ i, (2*(Real.cos (t i) : ℂ)) := by
  let f (i : ι) (b : Bool) := if b then Complex.exp ((t i : ℂ)*Complex.I)
    else Complex.exp (-(t i : ℂ)*Complex.I)
  change (∑ b : ι → Bool, ∏ i, f i (b i)) = _
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp [f, Complex.ofReal_cos, Complex.cos]
  ring

theorem centerSaving (w l m : ι → ℝ) (a d s v u r : ℝ)
    (mass : ∑ i, w i = 1) (hs : 0 ≤ s)
    (el : ∑ i, w i*l i ≤ a) (em : s * (∑ i, w i*m i) ≤ -s^2)
    (ll : ∑ i, w i*(l i)^2 ≤ v) (mm : ∑ i, w i*(m i)^2 ≤ u)
    (cross : ∑ i, w i*(l i*m i) ≤ r) (cap : v+u-s^2+2*(r+s*a) ≤ d) :
    ∑ i, w i*(l i+m i+s)^2 ≤ d := by
  have e (i : ι) : w i*(l i+m i+s)^2 = w i*(l i)^2 + w i*(m i)^2 +
      2*(w i*(l i*m i)) + 2*(s*(w i*l i))+2*(s*(w i*m i))+w i*s^2 := by ring
  simp_rw [e, sum_add_distrib, ← mul_sum, ← sum_mul, mass]
  linarith only [ll, mm, cross, mul_le_mul_of_nonneg_left el hs, em, cap]

theorem meanPenalty (p f z : ι → ℝ) (fixed limit : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0 ≤ z i)
    (bound : ∀ i, f i ≤ fixed + z i) (gap : fixed < limit) :
    ∑ i, p i * (if limit ≤ f i then (1:ℝ) else 0) ≤ (∑ i, p i * z i)/(limit-fixed) := by
  rw [le_div_iff₀ (sub_pos.mpr gap), sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  split
  · linarith [bound i]
  · simpa using hz i

theorem retry (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (loss : ℕ → ℝ) (init : loss 0 ≤ 0)
    (step : ∀ n, loss (n+1) ≤ a+b + (5/1000)*loss n) (n : ℕ) :
    loss n ≤ (1000/995)*(a+b) := by
  induction n with
  | zero => exact init.trans (by positivity)
  | succ n ih => linarith [step n,ih]

end Residue
