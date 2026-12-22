import Pool.LowCover
import Pool.EventPlanes

namespace PooledCost.PackedLanes

open Finset LowCover Independent EventPlanes

variable {n : ℕ}

theorem lane (w : Raw n) (benefit count absent missing : Fin n → ℚ)
    (pay : ∀ i, 3196 * (1 + (-1) * absent i) + 413 * count i ≤ benefit i)
    (projection : 2 * mean w absent ≤ 235 / 1000 + mean w missing)
    (mass : mean w missing ≤ 102 / 1000)
    (hits : 3834 / 1000 ≤ mean w count) :
    4236 ≤ mean w benefit := by
  have h := average_le w pay
  rw [mean_add, mean_scale, mean_add, mean_const, mean_scale, mean_scale] at h
  linarith only [h, projection, mass, hits]

theorem inactive (w : Raw n) (gain carry : Fin n → ℚ)
    (fee : mean w carry ≤ 296001 / 10^6)
    (pay : ∀ i, 6018 ≤ gain i + 6018 * carry i) :
    4236 ≤ mean w gain := by
  have h := average_le w pay
  rw [mean_const, mean_add, mean_scale] at h
  linarith only [h,fee]

theorem group (w : Raw n) (energy : Fin n → ℚ)
    (a : Fin 8 → Fin n → ℚ) (b : Fin 4 → Fin n → ℚ)
    (marks : ∀ i, 2 * (∑ j, a j i) + (∑ j, b j i) ≤
      20 * (16 * 14336) + (-20) * energy i)
    (full : ∀ j, 16 * 4236 ≤ mean w (a j))
    (half : ∀ j, 16 * 4236 ≤ mean w (b j)) :
    mean w energy ≤ 161600 := by
  have h := average_le w marks
  rw [mean_add, mean_scale, mean_add, mean_const, mean_scale] at h
  have add {k : ℕ} (c : Fin k → Fin n → ℚ)
      (hc : ∀ j, 16 * 4236 ≤ mean w (c j)) :
      k * (16 * 4236 : ℚ) ≤ mean w (fun i => ∑ j, c j i) := by
    have q : ∑ _ : Fin k, (16 * 4236 : ℚ) ≤ ∑ j, mean w (c j) :=
      sum_le_sum fun j _ => hc j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at q
    refine le_trans q (le_of_eq ?_)
    simp only [mean, Finset.mul_sum]
    rw [sum_comm]
  have x := add a full
  have y := add b half
  norm_num at x y
  linarith only [x,y,h]

theorem selected (w : Raw n) (energy first quotient : Fin n → ℚ) (actual : ℚ)
    (hf : prior * mean w first ≤ firstError)
    (hq : prior * mean w quotient ≤ quotientError)
    (he : ∀ i, energy i ≤ 1024*14336-7104800+7104800*first i+191856*quotient i)
    (hs : LowCover.second * actual ≤ mean w energy) :
    actual ≤ 7575654 := by
  have h := average_le w he
  rw [mean_add, mean_add, mean_const, mean_scale, mean_scale] at h
  norm_num [prior, LowCover.second, firstError, quotientError] at hf hq hs
  linarith only [hf,hq,hs,h]

end PooledCost.PackedLanes
