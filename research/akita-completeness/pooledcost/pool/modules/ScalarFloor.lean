import Pool.SignedEvent

namespace PooledCost.ScalarFloor

variable {n : ℕ}

def cap : ℚ := 4230865623600000

def gain (v z : ℚ) : ℚ := z - 1480 * v

structure Fits (w : Raw n) (V Z T : Fin n → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ V i
  enabled : ∀ i, V i ≤ 850 * 10 ^ 9
  images : mean w V ≤ 513 * 10 ^ 9
  quote : ∀ i, Z i ≤ cap
  lower : 910384108169200 ≤ mean w Z
  price : ∀ i, 2400 ≤ T i ∨ Z i ≤ V i * T i

theorem threshold (v z t : ℚ) (hv : 0 ≤ v) (hz : z ≤ cap)
    (hp : 2400 ≤ t ∨ z ≤ v * t) :
    gain v z ≤ cap * SignedEvent.hit t := by
  unfold gain SignedEvent.hit
  split
  · linarith only [hv, hz]
  next h =>
    rcases hp with h' | h'
    · linarith
    · linarith only [h', mul_le_mul_of_nonneg_left (le_of_not_gt h) hv]

theorem excess (v z t : ℚ) (hv : 0 ≤ v) (hu : v ≤ 850 * 10 ^ 9)
    (hz : z ≤ cap) (hp : 2400 ≤ t ∨ z ≤ v * t) :
    gain v z ≤ cap / 920 * max (t - 1480) 0 := by
  unfold gain
  have h0 := le_max_right (t - 1480) (0:ℚ)
  have h1 := le_max_left (t - 1480) (0:ℚ)
  rcases hp with h' | h'
  · unfold cap at hz ⊢
    linarith only [hv, hz, h', h1]
  · have h := mul_le_mul_of_nonneg_left h1 hv
    have h2 := mul_le_mul_of_nonneg_right hu h0
    unfold cap
    linarith only [h', h, h2, h0]

theorem price_bounds {w : Raw n} {V Z T : Fin n → ℚ} (h : Fits w V Z T) :
    35 / 1000 < mean w (fun i => SignedEvent.hit (T i)) ∧
    32 < mean w (fun i => max (T i - 1480) 0) := by
  have integrate (r : ℚ) (f : Fin n → ℚ) (hf : ∀ i, gain (V i) (Z i) ≤ r * f i) :
      910384108169200 - 1480 * (513 * 10 ^ 9) ≤ r * mean w f := by
    have ht : mean w (fun i => Z i + (-1480) * V i) ≤ mean w (fun i => r * f i) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
      have hi := hf i
      unfold gain at hi
      linarith only [hi]
    rw [Independent.mean_add, Independent.mean_scale, Independent.mean_scale] at ht
    linarith only [ht, h.images, h.lower]
  have h1 := integrate _ _ fun i => threshold _ _ _ (h.nonneg i) (h.quote i) (h.price i)
  have h2 := integrate _ _ fun i => excess _ _ _ (h.nonneg i) (h.enabled i) (h.quote i) (h.price i)
  unfold cap at h1 h2
  constructor
  · linarith only [h1]
  · linarith only [h2]

end PooledCost.ScalarFloor
