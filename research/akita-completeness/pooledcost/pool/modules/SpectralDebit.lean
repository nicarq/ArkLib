import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.SpectralDebit

variable {n : ℕ}

theorem simplex (u v h c a b x y z t : ℚ)
    (hh : 0 < h) (hu : u ≤ h) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hx : x ≤ c) (hy : y ≤ c + a * h) (hz : z ≤ c + a * h + b * h)
    (ht : h * t ≤ (h-u) * x + (u-v) * y + v * z) :
    t ≤ c + a * u + b * v := by
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ _ := ht
    _ ≤ (h-u) * c + (u-v) * (c + a * h) + v * (c + a * h + b * h) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hvu))) (mul_le_mul_of_nonneg_left hz hv)
    _ = _ := by ring

theorem charge (w : Raw n) (u v f : Fin n → ℚ) (a b c k d : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : mean w u ≤ k) (hv : mean w v ≤ k-d)
    (hf : ∀ i, f i ≤ c + a * u i + b * v i) :
    mean w f ≤ c + (a+b) * k - b * d := by
  calc
    _ ≤ ∑ i, w.mass i * (c + a * u i + b * v i) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (w.nonneg i))
    _ = c + a * mean w u + b * mean w v := by
      simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w.total, one_mul]
      simp only [Finset.mul_sum, mul_left_comm]
    _ ≤ c + a * k + b * (k-d) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu ha))
        (mul_le_mul_of_nonneg_left hv hb)
    _ = _ := by ring

theorem windows (w : Raw n) (x y : Fin n → ℚ) (u v : ℚ)
    (hx : mean w (fun i => x i ^ 2) ≤ u) (hy : mean w (fun i => y i ^ 2) ≤ v) :
    2 * mean w (fun i => x i * y i) ≤ u + v := by
  calc
    _ ≤ mean w (fun i => x i ^ 2) + mean w (fun i => y i ^ 2) := by
      rw [mean, mean, mean, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h := mul_nonneg (w.nonneg i) (sq_nonneg (x i-y i))
      linarith
    _ ≤ _ := add_le_add hx hy

end PooledCost.SpectralDebit
