import Pool.HighPairAssembly

namespace PooledCost.RetryMixture

open Independent EventPlanes

variable {n m : ℕ}

def fee (a b : Fin m → ℚ) : ℚ := ∑ j, a j * b j

theorem monotone (a b c : Fin m → ℚ) (ha : ∀ j, 0 ≤ a j) (h : ∀ j, b j ≤ c j) :
    fee a b ≤ fee a c :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha j)

theorem interval (a x z : Fin m → ℚ) (p u base remainder : ℚ)
    (hp : p ≤ u) (ha : ∀ j, 0 ≤ a j)
    (hx : ∀ j, x j ≤ z j) (limit : u - base - fee a x ≤ remainder) :
    p ≤ base + fee a z + remainder := by
  linarith only [hp, limit, monotone a x z ha hx]

theorem mix (w : Raw n) (a : Fin m → ℚ) (x : Fin n → Fin m → ℚ) :
    mean w (fun i => fee a (x i)) = fee a (fun j => mean w (fun i => x i j)) := by
  simp only [mean, fee, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem charge (w : Raw n) (a : Fin m → ℚ) (x : Fin n → Fin m → ℚ)
    (p r : Fin n → ℚ) (base : ℚ)
    (ha : ∀ j, 0 ≤ a j) (hx : ∀ j, mean w (fun i => x i j) ≤ 1)
    (upper : ∀ i, p i ≤ base + fee a (x i) + r i) :
    mean w p ≤ base + (∑ j, a j) + mean w r := by
  have h := average_le w upper
  rw [mean_add, mean_add, mean_const, mix] at h
  have b := monotone a (fun j => mean w (fun i => x i j)) (fun _ => 1) ha hx
  simp only [fee, mul_one] at b
  exact h.trans (add_le_add_left (add_le_add_right b _) _)

theorem first (p joint : ℚ)
    (raw : p ≤ 1/2^24 + 60561199/10^12)
    (selected : joint ≤ 205/10^12 + 1000421/995000 * p) :
    10^9*joint ≤ 60952 := by linarith only [raw, selected]

theorem larger (p joint : ℚ)
    (raw : p ≤ 1/2^24 + 1999511431/10^12)
    (selected : joint ≤ 205/10^12 + 1000421/995000 * p) :
    10^9*joint ≤ 2010466 := by linarith only [raw, selected]

theorem target (p residual joint : ℚ)
    (raw : p ≤ 1/2^24 + 1999511431/10^12 + residual)
    (pending : 10^9*residual ≤ 1978753)
    (selected : joint ≤ 205/10^12 + 1000421/995000 * p) :
    joint ≤ 1/250 := by linarith only [raw, pending, selected]

end PooledCost.RetryMixture
