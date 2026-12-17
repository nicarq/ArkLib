import GroupMoments

open Finset

namespace ImageVariance

theorem secondOrder (h p u y : ℝ) (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hp : p ≤ 1) (h₁ : h*p ≤ y+u*p) :
    h^2*p ≤ h*y+u*y+u^2 := by
  linarith only [mul_le_mul_of_nonneg_left h₁ hh,
    mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left hp (sq_nonneg u)]

theorem excessPrice (k m p a b : ℝ) (hm : m ≤ k)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : (k-a)*p ≤ b) :
    (k-m)^2*p ≤ (k-m)*b+max 0 (a-m)*b+(max 0 (a-m))^2 := by
  apply secondOrder _ _ _ _ (sub_nonneg.mpr hm) (le_max_left _ _) hp'
  linarith only [h,mul_le_mul_of_nonneg_right (le_max_right 0 (a-m)) hp]

variable {ι : Type*} [Fintype ι]

theorem oneSided (w x : ι → ℝ) (m s : ℝ) (hw : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (hs : 0 ≤ s) (mean : ∑ i, w i*x i = m)
    (var : ∑ i, w i*(x i-m)^2 ≤ s^2) (a : ℝ) (ha : m ≤ a) :
    2*(∑ i, w i*max 0 (x i-a)) ≤ s := by
  have e := weightedCS w (fun i ↦ |x i-m|) (fun _ ↦ 1) hw
  simp only [mul_one,one_pow,norm,sq_abs] at e
  have h₁ : ∑ i, w i*|x i-m| ≤ s := by
    exact le_of_sq_le_sq (e.trans var) hs
  have h₂ : 2*(∑ i, w i*max 0 (x i-a)) ≤
      (∑ i, w i*|x i-m|)+(∑ i, w i*x i)-m*(∑ i, w i) := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have h : 2*max 0 (x i-a) ≤ |x i-m|+x i-m := by
      rcases le_total (x i) a with l|l
      · rw [max_eq_left (sub_nonpos.mpr l)]
        linarith only [neg_le_abs (x i-m)]
      rw [max_eq_right (sub_nonneg.mpr l)]
      linarith only [ha,le_abs_self (x i-m)]
    linarith only [mul_le_mul_of_nonneg_left h (hw i)]
  rw [norm,mean] at h₂
  linarith only [h₁,h₂]

theorem positiveSquare (x m a : ℝ) (ha : m ≤ a) :
    (max 0 (x-a))^2 ≤ (x-m)^2 := by
  rw [← sq_abs (x-m)]
  apply pow_le_pow_left₀ (le_max_left _ _)
  exact max_le (abs_nonneg _) ((sub_le_sub_left ha x).trans (le_abs_self _))

theorem priceCross (w r b : ι → ℝ) (s t m : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (mean : 2*(∑ i, w i*r i) ≤ s)
    (second : ∑ i, w i*(r i)^2 ≤ s^2)
    (var : ∑ i, w i*(b i-m)^2 ≤ t^2) :
    ∑ i, w i*r i*b i ≤ s*(m/2+t) := by
  have H := (weightedCS w r (fun i ↦ b i-m) hw).trans
    (mul_le_mul second var (sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _))
  rw [← mul_pow] at H
  have h := le_of_sq_le_sq H (mul_nonneg hs ht)
  simp_rw [mul_sub, sum_sub_distrib,← sum_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_right mean hm]

theorem averagePrice (w p r b : ι → ℝ) (h y v z : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hh : 0 ≤ h) (h₁ : ∀ i, h^2*p i ≤ h*b i+r i*b i+r i^2)
    (hy : ∑ i, w i*b i ≤ y) (hv : ∑ i, w i*r i^2 ≤ v)
    (hz : ∑ i, w i*r i*b i ≤ z) :
    h^2*(∑ i, w i*p i) ≤ h*y+z+v := by
  calc
    _ ≤ h*(∑ i, w i*b i)+(∑ i, w i*r i*b i)+∑ i, w i*r i^2 := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (h₁ i) (hw i)]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy hh) hz) hv

theorem correctedPrice (w p a b : ι → ℝ) (m n u v s t k : ℝ)
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) (h : ∀ i, (k-a i)*p i ≤ b i)
    (ma : ∑ i, w i*a i = m) (mb : ∑ i, w i*b i = n)
    (meanA : m ≤ u) (meanB : n ≤ v) (hn : 0 ≤ n) (hk : u ≤ k)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (va : ∑ i, w i*(a i-m)^2 ≤ s^2)
    (vb : ∑ i, w i*(b i-n)^2 ≤ t^2) :
    (k-u)^2*(∑ i, w i*p i) ≤ (k-u)*v+s*(v/2+t)+s^2 := by
  let r := fun i ↦ max 0 (a i-u)
  have hr : ∑ i, w i*(r i)^2 ≤ s^2 := by
    refine le_trans (sum_le_sum fun i _ ↦ ?_) va
    exact mul_le_mul_of_nonneg_left (positiveSquare _ _ _ meanA) (hw i)
  have h₁ := oneSided w a m s hw norm hs ma va u meanA
  have h₂ := priceCross w r b s t n hw hs ht hn h₁ hr vb
  apply averagePrice w p r b _ _ _ _ hw (sub_nonneg.mpr hk)
    (fun i ↦ excessPrice k u (p i) (a i) (b i) hk (hp i) (hp' i) (h i)) (mb.le.trans meanB) hr
  exact h₂.trans (mul_le_mul_of_nonneg_left (by linarith) hs)

theorem percent (h y p : ℝ) (lo : 15944/100 ≤ h) (hi : h ≤ 50944/100)
    (fee : 100*y ≤ h-1344/100)
    (price : h^2*p ≤ h*y+4*(y/2+40/199)+16) :
    p+1/1000000 ≤ 1/100 := by
  have hh : 0 < h := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  linarith only [price,fee,lo,mul_le_mul_of_nonneg_left fee hh.le,
    mul_le_mul_of_nonneg_left hi hh.le]

theorem chargeUnits (a b : ℝ) (hb : 0 ≤ b) (h : a+101*b ≤ 496) :
    100*(200*b/199) ≤ (50944/100-a)-1344/100 := by
  linarith only [h,hb]

theorem mixture (w m v : ι → ℝ) (z : ℝ) (norm : ∑ i, w i = 1)
    (mean : ∑ i, w i*m i = z) :
    (∑ i, w i*(v i+m i^2))-z^2 = ∑ i, w i*(v i+(m i-z)^2) := by
  have H : ∑ i, w i*(v i+(m i-z)^2) =
      (∑ i, w i*(v i+m i^2))-2*z*(∑ i, w i*m i)+z^2*(∑ i, w i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [H,mean,norm]
  ring

end ImageVariance
