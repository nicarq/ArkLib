import Pool.RotationScale
import Pool.FinitePopulation

namespace PooledCost.PriceScale

open Independent EventPlanes

theorem transfer (p d a x y c b r : ℚ) (hp : 0 ≤ p) (hb : 0 < b)
    (budget : b*d ≤ r-c)
    (upper : p*r ≤ p*(c+b*a*x)+b*y) :
    p*(d-a*x) ≤ y := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [upper, mul_le_mul_of_nonneg_left budget hp]

theorem merge (l m d r a α c v z : ℚ) (pos : 0 ≤ α)
    (covered : l+m*a+m*c ≤ v)
    (rest : (1-α)*l + m*α*(d+r-a) ≤ z) :
    l + m*(α*(d+c+r)) ≤ α*v+z := by
  linarith only [rest, mul_le_mul_of_nonneg_left covered pos]

theorem select {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (α x y z : ι → ℚ) (p k t : ℚ)
    (hp : p ≤ 1) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (cap : ∀ i ∈ s, α i ≤ t)
    (price : ∀ i ∈ s, p ≤ x i+y i)
    (split : ∀ i ∈ s, y i ≤ α i*k+z i)
    (positive : ∀ i ∈ s, 0 ≤ x i+z i) :
    p ≤ min 1 (t*k) + min 1 (s.inf' hs fun i => x i+z i) := by
  apply SeparateRetry.clip _ _ _ hp (mul_nonneg ht hk)
  · exact Finset.le_inf' hs (fun i => x i+z i) positive
  rw [← sub_le_iff_le_add']
  apply Finset.le_inf' hs
  intro i hi
  linarith only [price i hi, split i hi, mul_le_mul_of_nonneg_right (cap i hi) hk]

theorem scale (x e k l t : ℚ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (tests : x + e ≤ k) (loss : e ≤ l) :
    t*x+e ≤ t*k + (1-t)*l := by
  linarith only [mul_le_mul_of_nonneg_left tests lo,
    mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr hi)]

theorem sufficient {n : ℕ} (w : Raw n) (p f g : Fin n → ℚ) (joint : ℚ)
    (bound : joint ≤ 2307/10^9 + 200/199 * (1/65536 + mean w p))
    (fee : ∀ i, p i ≤ f i + g i)
    (covered : 10^9 * mean w f ≤ 742297)
    (remaining : 10^9 * mean w g ≤ 3220148) :
    joint ≤ 1/250 := by
  have b := average_le w fee
  rw [mean_add] at b
  linarith only [bound, b, covered, remaining]

end PooledCost.PriceScale
