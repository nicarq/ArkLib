import Pool.OppositePrice
import Pool.CappedEnergy

namespace PooledCost.EnergyChords

theorem clipped (x y cap loss : ℚ) (hl : 0 ≤ loss)
    (h : min x cap ≤ y) (hc : x ≤ cap + loss) : x ≤ y + loss := by
  rcases le_total x cap with h' | h'
  · rw [min_eq_left h'] at h
    exact h.trans (le_add_of_nonneg_right hl)
  · rw [min_eq_right h'] at h
    exact hc.trans (add_le_add h le_rfl)

theorem event (p q t m s a b u v c x y e f z : ℚ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : m ≤ (1 - t) * a + t * b)
    (hs : s ≤ (1 - t) * u + t * v)
    (hz : z ≤ m * p + s * q)
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : min (a * p + u * q) c ≤ x) (hy : min (b * p + v * q) c ≤ y)
    (hx' : a * p + u * q ≤ c + e) (hy' : b * p + v * q ≤ c + f) :
    z ≤ (1 - t) * x + t * y + ((1 - t) * e + t * f) := by
  have h₀ := mul_le_mul_of_nonneg_left (clipped _ _ _ _ he hx hx') (sub_nonneg.mpr ht')
  have h₁ := mul_le_mul_of_nonneg_left (clipped _ _ _ _ hf hy hy') ht
  linarith only [hz, mul_le_mul_of_nonneg_right hm hp, mul_le_mul_of_nonneg_right hs hq,
    h₀, h₁]

theorem affine_price (x y t s u r b : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ b) (hy : y ≤ b + r * u)
    (chord : s ≤ (1 - t) * x + t * y) : s ≤ b + r * (t * u) := by
  linarith only [chord, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy ht]

theorem bound {m n : ℕ} (d : Reached m n)
    (h : OppositePrice.priced d (39/8) 166497189570) :
    10^9 * expected d ≤ 11448384338 := by
  exact (OppositePrice.price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.EnergyChords
