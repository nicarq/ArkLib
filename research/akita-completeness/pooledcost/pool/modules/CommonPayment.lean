import Pool.TwoProfiles
import Pool.RawTransfer

namespace PooledCost.LocalPrice

variable {r k n : ℕ}

theorem swap (w : Raw r) (v : Raw k) (f : Fin r → Fin k → ℚ) :
    mean w (fun i => mean v (f i)) = mean v (fun j => mean w fun i => f i j) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def chargeFourth (a : Fin k → ℚ) (x : Fin r → Fin k → ℚ) (i : Fin r) (j : Fin k) : ℚ :=
  a j * max (x i j) 0 ^ 4

theorem simultaneous (w : Raw r) (v : Raw k) (a b : Fin k → ℚ)
    (x : Fin r → Fin k → ℚ) (price old localQuote : Fin r → ℚ)
    (lower : ∀ j, 8000 ≤ a j) (upper : ∀ j, a j ≤ 26000)
    (bands : ∀ j, b j ≤ (241/1000)^4 ∨
      (9800 ≤ a j ∧ b j ≤ (256/1000)^4) ∨
      (10600 ≤ a j ∧ b j ≤ (2754/10000)^4))
    (moments : ∀ j, mean w (fun i => max (x i j) 0 ^ 4) ≤ b j)
    (signedPrice : ∀ i, price i ≤ old i +
      mean v (fun j => signed (max (-(27/25)) (x i j))))
    (localPrice : ∀ i, price i ≤ localQuote i + mean v (chargeFourth a x i)) :
    mean w price ≤ mean w fun i =>
      min (old i + 1030) (localQuote i + mean v (fun j => a j * b j)) := by
  let fee := mean v (fun j => a j * b j)
  have paid : mean w (fun i => mean v (chargeFourth a x i)) ≤ fee := by
    rw [swap]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (v.nonneg j)
    simp only [chargeFourth, Independent.mean_scale]
    exact mul_le_mul_of_nonneg_left (moments j) (by linarith [lower j])
  have bound (i : Fin r) :
      price i + fee ≤ min (old i + 1030) (localQuote i + fee) +
        mean v (chargeFourth a x i) := by
    rw [← min_add_add_right]
    refine le_min ?_ (by linarith [localPrice i])
    have h : mean v (fun j => signed (max (-(27/25)) (x i j))) + fee ≤
        1030 + mean v (chargeFourth a x i) := by
      unfold fee
      rw [← Independent.mean_add, ← Independent.mean_const v 1030, ← Independent.mean_add]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (v.nonneg j)
      have h := covered_profiles (max (-(27/25)) (x i j)) (a j) (b j)
        (le_max_left _ _) (lower j) (upper j) (bands j)
      rw [max_comm (-(27/25)) _, max_assoc,
        max_eq_right (by norm_num : (-(27/25):ℚ) ≤ 0), max_comm (x i j) (-(27/25))] at h
      exact h
    linarith only [h, signedPrice i]
  have final : mean w (fun i => price i + fee) ≤
      mean w (fun i => min (old i + 1030) (localQuote i + fee) +
        mean v (chargeFourth a x i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (w.nonneg i)
  rw [Independent.mean_add, Independent.mean_const, Independent.mean_add] at final
  change mean w price ≤ mean w (fun i => min (old i + 1030) (localQuote i + fee))
  linarith only [paid, final]

theorem prefix_transfer (h : Prefix n) (w : Raw r) (price test : Fin r → ℚ)
    (normalized : mean h.raw (proposal h) ≤ Transfer.units h * mean w price)
    (comparison : mean w price ≤ mean w test) :
    mean h.raw (proposal h) ≤ mean w (fun i => Transfer.units h * test i) := by
  rw [Independent.mean_scale]
  exact normalized.trans (mul_le_mul_of_nonneg_left comparison (Transfer.units_nonneg h))

end PooledCost.LocalPrice
