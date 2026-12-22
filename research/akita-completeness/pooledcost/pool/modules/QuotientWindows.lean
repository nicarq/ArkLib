import Pool.LastWindow
import Pool.LowAssembly

namespace PooledCost.QuotientWindows

open Independent LowCover
variable {m n t : ℕ}

theorem selected (w : Raw t) (energy first quotient : Fin t → ℚ) (actual : ℚ)
    (hf : prior * mean w first ≤ firstError)
    (hq : prior * mean w quotient ≤ quotientError)
    (he : ∀ i, energy i ≤ 1024*14336-6292232+6292232*first i+191856*quotient i)
    (hs : second * actual ≤ mean w energy) :
    actual ≤ 8388220 ∧ actual / 1024 < 8192 := by
  have h : mean w energy ≤ mean w (fun i =>
      1024*14336-6292232+6292232*first i+191856*quotient i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (w.nonneg i)
  rw [mean_add,mean_add,mean_const,mean_scale,mean_scale] at h
  norm_num [prior,second,firstError,quotientError] at hf hq hs
  constructor <;> linarith only [hf,hq,hs,h]

theorem universal (d : Reached m n) (e : Fin m → ℚ) (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let p := d.history j
      mean p.raw (pooled p) ≤ 8 * V p - 62000000000 + e j)
    (budget : ∑ j, d.mass j * e j ≤
      (5000000001/5000000000) * (144649617071+62000000000) +
      (scale+62000000000) * (217/10^12)) :
    10^9 * expected d ≤ 11814468762 := by
  have h : expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta) * 71750000000 + (alpha + beta) * (206649617237/8)) := by
    apply PooledColumns.integrate d (1/2) 8 _ _ (fun j => e j / 8)
    · norm_num
    · norm_num
    · norm_num [alpha,beta]
    · norm_num [alpha,scale]
    · norm_num [alpha,beta,scale]
    · exact fun j => div_nonneg (he j) (by norm_num)
    · intro j
      exact (price j).trans (le_of_eq (by dsimp [scale]; ring))
    · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right budget (by norm_num : (0:ℚ) ≤ (8:ℚ)⁻¹)).trans
        (by norm_num [scale])
  exact (mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 10^9 by norm_num)).trans
    (by norm_num [alpha,beta,gamma,gap,scale])

end PooledCost.QuotientWindows
