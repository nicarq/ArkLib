import GroupMoments

open Finset ImageVariance

namespace Marginal

noncomputable def gain (x : ℝ) := 1+x+x^2+x^3+2*x^4

theorem gainPositive (x : ℝ) : 0 ≤ gain x := by
  unfold gain
  linarith only [sq_nonneg (1+x),sq_nonneg (x+x^2),sq_nonneg (x^2)]

theorem residual (x : ℝ) : 1-(1-x)*gain x ≤ 2*x^8 := by
  have h : 0 ≤ 2*x^4-2*x+1 := by
    linarith only [sq_nonneg (x^2-2/5),sq_nonneg (x-5/8)]
  unfold gain
  linarith only [mul_nonneg (show 0 ≤ x^4 by positivity) h]

theorem envelope (p x y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (1-x)*p ≤ y) : p ≤ y*gain x+2*x^8 := by
  have h₁ := mul_le_mul_of_nonneg_right h (gainPositive x)
  have h₂ := mul_le_mul_of_nonneg_right (residual x) hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hp' (show 0 ≤ 2*x^8 by positivity)]

theorem four (p x y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (1-x)*p ≤ y) : p ≤ y*(1+x+2*x^2)+x^4 := by
  have g : 0 ≤ 1+x+2*x^2 := by linarith only [sq_nonneg (x+1/4),sq_nonneg x]
  linarith only [mul_le_mul_of_nonneg_right h g,
    mul_nonneg hp (sq_nonneg (x*(1-x))),
    mul_le_mul_of_nonneg_left hp' (show 0 ≤ x^4 by positivity)]

theorem normalize (p k a b m : ℝ) (hm : m < k) (h : (k-a)*p ≤ b) :
    (1-(a-m)/(k-m))*p ≤ b/(k-m) := by
  have : 0 < k-m := sub_pos.mpr hm
  field_simp
  linarith only [h]

variable {ι : Type*} [Fintype ι]

theorem product (w x y : ι → ℝ) (a b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∑ i, w i*x i^2 ≤ a^2) (hy : ∑ i, w i*y i^2 ≤ b^2) :
    ∑ i, w i*x i*y i ≤ a*b := by
  have h := (weightedCS w x y hw).trans
    (mul_le_mul hx hy (sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _))
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg ha hb)

theorem mixed (w y f : ι → ℝ) (m a s t : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hy : ∑ i, w i*(y i-m)^2 ≤ s^2)
    (hf : ∑ i, w i*f i ≤ a) (hf' : ∑ i, w i*(f i)^2 ≤ t^2) :
    ∑ i, w i*y i*f i ≤ m*a+s*t := by
  have h := product w (fun i ↦ y i-m) f s t hw hs ht hy hf'
  have e : ∑ i, w i*y i*f i =
      m*(∑ i, w i*f i)+(∑ i, w i*(y i-m)*f i) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  exact e.le.trans (add_le_add (mul_le_mul_of_nonneg_left hf hm) h)

noncomputable def bound (b d t u v r : ℝ) :=
  b*(1+d+u^2+u*v^2+2*v^4)+t*(u+v^2+v*r^2+2*r^4)+2*r^8

theorem average (w p x y : ι → ℝ) (b d t u v r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (price : ∀ i, (1-x i)*p i ≤ y i)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hyn : 0 ≤ ∑ i, w i*y i) (hy : ∑ i, w i*y i ≤ b)
    (sy : ∑ i, w i*(y i-(∑ j, w j*y j))^2 ≤ t^2)
    (hx : ∑ i, w i*x i ≤ d)
    (s₂ : ∑ i, w i*(x i)^2 ≤ u^2)
    (s₄ : ∑ i, w i*(x i)^4 ≤ v^4)
    (s₈ : ∑ i, w i*(x i)^8 ≤ r^8) :
    ∑ i, w i*p i ≤ bound b d t u v r := by
  let m := ∑ i, w i*y i
  have h₄ : ∑ i, w i*((x i)^2)^2 ≤ (v^2)^2 := by
    simp only [← pow_mul]; exact s₄
  have h₈ : ∑ i, w i*((x i)^4)^2 ≤ (r^4)^2 := by
    simp only [← pow_mul]; exact s₈
  have h₃ : ∑ i, w i*x i^3 ≤ u*v^2 := by
    convert product w x (fun i ↦ x i^2) u (v^2) hw hu (sq_nonneg _) s₂ h₄ using 1
    exact sum_congr rfl fun i _ ↦ by ring
  have h₆ : ∑ i, w i*(x i^3)^2 ≤ (v*r^2)^2 := by
    convert product w (fun i ↦ x i^2) (fun i ↦ x i^4) (v^2) (r^4) hw
      (sq_nonneg _) (by positivity) h₄ h₈ using 1
    · exact sum_congr rfl fun i _ ↦ by ring
    · ring
  have e₁ := mixed w y x m d t u hw hyn ht hu sy hx s₂
  have e₂ := mixed w y (fun i ↦ x i^2) m (u^2) t (v^2) hw hyn ht (sq_nonneg _) sy s₂ h₄
  have e₃ := mixed w y (fun i ↦ x i^3) m (u*v^2) t (v*r^2) hw hyn ht (by positivity) sy h₃ h₆
  have e₄ := mixed w y (fun i ↦ x i^4) m (v^4) t (r^4) hw hyn ht (by positivity) sy s₄ h₈
  have total : ∑ i, w i*p i ≤ m + (∑ i, w i*y i*x i) + (∑ i, w i*y i*x i^2) +
      (∑ i, w i*y i*x i^3) + 2*(∑ i, w i*y i*x i^4) + 2*(∑ i, w i*x i^8) := by
    unfold m
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
        ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have h := mul_le_mul_of_nonneg_left (envelope _ _ _ (hp i) (hp' i) (price i)) (hw i)
    unfold gain at h
    linarith only [h]
  have mb : m ≤ b := hy
  have inc := mul_le_mul_of_nonneg_right mb
    (show 0 ≤ 1+d+u^2+u*v^2+2*v^4 by positivity)
  unfold bound
  linarith only [total,e₁,e₂,e₃,e₄,s₈,inc]

theorem budget : bound (93/10000) (5/1000) (65/100000) (15/100) (2/10) (3/10)
    + 1/1000000 ≤ 1/100 := by
  norm_num [bound]

end Marginal
