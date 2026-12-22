import Pool.QuarterSign
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PooledCost.QuarterSquare

open QuarterSign

theorem cosine (x y : ℤ) :
    2 * phase x * phase y = phase (x + y) + phase (x - y) := by
  have cases (a : ℤ) : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have mod4 (x y : ℤ) (h : x % 4 = y % 4) : phase x = phase y := by
    unfold phase odd twice
    rw [h, show x % 2 = y % 2 by omega]
  rw [mod4 (x+y) (x%4+y%4) (by omega), mod4 (x-y) (x%4-y%4) (by omega),
    mod4 x (x%4) (by omega), mod4 y (y%4) (by omega)]
  rcases cases x with hx | hx | hx | hx <;>
    rcases cases y with hy | hy | hy | hy <;>
    rw [hx,hy] <;> norm_num [phase, odd, twice]

theorem error (f e z : ℚ) (hf : -e ≤ f) (he : 0 ≤ e) (hz : |z| ≤ 1) :
    z * f ≤ f + 2 * e := by
  calc
    _ ≤ |z * f| := le_abs_self _
    _ ≤ |f| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hz
    _ ≤ _ := abs_le.mpr ⟨by linarith, by linarith⟩

theorem second {m n : ℕ} (w : Raw m) (x : Fin m → Fin n → ℤ)
    (b : Fin n → Fin n → ℚ) (h : ∀ i j,
      mean w (fun k => phase (x k i + x k j) + phase (x k i - x k j)) ≤ b i j) :
    2 * mean w (fun k => (∑ i, phase (x k i)) ^ 2) ≤ ∑ i, ∑ j, b i j := by
  calc
    _ = ∑ i, ∑ j, mean w (fun k => phase (x k i + x k j) + phase (x k i - x k j)) := by
      simp only [mean, ← cosine, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))

end PooledCost.QuarterSquare
