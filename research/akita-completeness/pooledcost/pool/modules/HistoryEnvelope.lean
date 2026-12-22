import Pool.FractionalPrice

namespace PooledCost.HistoryEnvelope

open Independent EventPlanes

theorem response {n : ℕ} (w : Raw n) (u v : Fin n → ℚ) (q a z : ℚ)
    (pos : ∀ i, 0 ≤ v i) (clip : ∀ i, u i ≤ 1)
    (cost : mean w u * (q - a * z) ≤ mean w (fun i => u i * v i)) :
    mean w u * (q - a * z) ≤ mean w v :=
  cost.trans (average_le w fun i => mul_le_of_le_one_left (pos i) (clip i))

theorem interval (p k y g x z : ℚ) (prob : p ≤ 1) (base : y ≤ k)
    (positive : 0 ≤ z)
    (test : y + z < 1 → 0 < g ∧ p*g ≤ x ∧ x ≤ (y+z)*g) :
    p ≤ min 1 k + z := by
  rw [← min_add_add_right]
  refine le_min (by linarith only [prob,positive]) ?_
  rcases lt_or_ge (y+z) 1 with low|large
  · obtain ⟨pos,lower,upper⟩ := test low
    have b := le_of_mul_le_mul_right (lower.trans upper) pos
    linarith only [b,base]
  linarith only [prob,base,large]

theorem scale (p x q a b r s c t d k : ℚ) (pos : 0 < d) (pa : 0 ≤ a)
    (hp : 0 ≤ p) (price : p * (q - a * (b + r + c)) ≤ x)
    (den : d = q - a * (b + s + t))
    (support : a * (c - t) ≤ d * k) :
    p ≤ x / d + p * (k + a * max (r-s) 0 / d) := by
  have hpos := mul_le_mul_of_nonneg_left
    (le_max_left (r-s) (0:ℚ)) (mul_nonneg hp pa)
  field_simp
  linarith only [price, congrArg (p * ·) den, mul_le_mul_of_nonneg_left support hp,hpos]

theorem transfer (p w x k z d f t δ : ℚ)
    (hk : 0 ≤ k) (hz : 0 ≤ z) (hn : 0 ≤ δ + x / d)
    (hf : 0 ≤ f) (ht : f ≤ t) (hw : f * p ≤ 1)
    (bound : p ≤ x / d + p * (k+z)) (selected : w ≤ f * (δ+p)) (cap : w ≤ 1) :
    w ≤ min 1 k + t * (δ + x / d) + z := by
  have h := mul_nonneg (hf.trans ht) hn
  rcases le_total 1 k with big|small
  · rw [min_eq_left big]
    linarith only [cap,h,hz]
  rw [min_eq_right small]
  linarith only [selected,mul_le_mul_of_nonneg_left bound hf,
    mul_le_mul_of_nonneg_right ht hn, mul_le_mul_of_nonneg_right hw (add_nonneg hk hz)]

end PooledCost.HistoryEnvelope
