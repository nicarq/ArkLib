import Pool.SquareTangent

namespace PooledCost.FractionalPrice

open Independent EventPlanes

theorem price (s r z a b x m k f : ℚ)
    (column : s ≤ r + z + a * x) (common : b ≤ a) (base : 0 < b)
    (slope : 0 < m) (below : k ≤ 1)
    (covered : 1 + m * x ≤ k) (gap : m * z ≤ b * f) :
    s ≤ r + (b / m) * (k - 1 + f) := by
  have neg : x ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [below,covered] : m*x ≤ 0) slope
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ slope]
  linarith only [gap, mul_le_mul_of_nonneg_left covered base.le,
    mul_le_mul_of_nonneg_left column slope.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right common neg) slope.le]

theorem weighted {n : ℕ} (w : Raw n) (v u q y f : Fin n → ℚ) (r k t δ h : ℚ)
    (kt : 0 ≤ k) (ht : 0 < t) (hd : 0 ≤ δ)
    (pos : ∀ i, 0 ≤ u i) (nonneg : ∀ i, 0 ≤ f i)
    (pass : mean w u ≤ h)
    (balance : ∀ i, v i + u i * f i ≤ u i + f i)
    (survive : δ < mean w u →
       r * mean w u ≤ mean w (fun i => u i * q i))
    (bound : mean w (fun i => u i * q i) ≤ mean w (fun i => u i * y i))
    (price : ∀ i, 0 < u i → y i ≤ r + t * (k - 1 + f i)) :
    mean w v ≤ δ + k * h + mean w f := by
  have rem := average_le w (f := fun i => v i + u i * f i)
    (g := fun i => u i + f i) balance
  rw [mean_add,mean_add] at rem
  have hu : 0 ≤ mean w u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (pos i)
  rcases le_or_gt (mean w u) δ with small | large
  · have free : 0 ≤ mean w (fun i => u i * f i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (mul_nonneg (pos i) (nonneg i))
    linarith only [small,rem,free,mul_nonneg kt (hu.trans pass)]
  have upper : mean w (fun i => u i * y i) ≤
      mean w (fun i => (r + t * (k - 1)) * u i + t * (u i * f i)) := by
    apply average_le w
    intro i
    rcases (pos i).eq_or_lt with eq | lt
    · simp only [← eq,zero_mul,mul_zero,add_zero,le_refl]
    linarith only [mul_le_mul_of_nonneg_left (price i lt) (pos i)]
  rw [mean_add,mean_scale,mean_scale] at upper
  have deficit : mean w u ≤ k * mean w u + mean w (fun i => u i * f i) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [survive large,bound,upper]
  linarith only [rem,deficit,mul_le_mul_of_nonneg_left pass kt,hd]

theorem transfer (selected x f δ mass factor cap k : ℚ)
    (zero : 0 ≤ k) (pos : 0 ≤ factor)
    (ratio : factor * mass ≤ 1) (limit : factor ≤ cap)
    (nonneg : 0 ≤ δ + f)
    (input : x ≤ δ + k * mass + f) (bound : selected ≤ factor * x) :
    selected ≤ k + cap * (δ + f) := by
  linarith only [bound,mul_le_mul_of_nonneg_left ratio zero,
    mul_le_mul_of_nonneg_right limit nonneg,mul_le_mul_of_nonneg_left input pos]

end PooledCost.FractionalPrice
