import Pool.OppositePrice
import Pool.SharedError

namespace PooledCost.CappedEnergy

open Independent EventPlanes

variable {n m d l : ℕ}

theorem endpoint (K : ℚ → ℚ) (z u cap rate cost : ℚ)
    (hc : 0 < cap) (hu : 0 ≤ u) (hcap : u ≤ cap)
    (chord : cap * K (z + u) ≤ (cap - u) * K z + u * K (z + cap))
    (left : K z ≤ cost) (right : K (z + cap) - rate * cap ≤ cost) :
    K (z + u) ≤ cost + rate * u := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [chord, mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hcap),
    mul_le_mul_of_nonneg_left right hu]

theorem price (w : Raw n) (v : Raw m) (x : Fin d → Fin n → ℚ)
    (y : Fin d → Fin m → ℚ) (e : Fin d → ℚ) (h : SharedError.comparison w v x y e)
    (c : ℚ) (t q : Fin l → ℚ) (hq : ∀ k, 0 ≤ q k)
    (K : ℚ → ℚ) (u : Fin n → ℚ) (cap rate : ℚ) (hc : 0 < cap)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ cap)
    (chord : ∀ z b, 0 ≤ b → b ≤ cap →
      cap * K (z + b) ≤ (cap - b) * K z + b * K (z + cap))
    (cover : ∀ i, max (K (∑ a, x a i)) (K ((∑ a, x a i) + cap) - rate * cap) ≤
      AlignedEnergy.bill (fun a => x a i) c t q) :
    mean w (fun i => K ((∑ a, x a i) + u i)) ≤
      mean v (fun j => AlignedEnergy.bill (fun a => y a j) c t q) +
        (∑ k, q k) * (∑ a, e a) + rate * mean w u := by
  have hp (i : Fin n) := endpoint K (∑ a, x a i) (u i) cap rate
    (AlignedEnergy.bill (fun a => x a i) c t q) hc (hu i).1 (hu i).2
    (chord _ _ (hu i).1 (hu i).2) (max_le_iff.mp (cover i)).1
    (max_le_iff.mp (cover i)).2
  have hm := average_le w hp
  rw [mean_add, mean_scale] at hm
  exact hm.trans (add_le_add (SharedError.price w v x y e h c t q hq) le_rfl)

theorem bound (d : Reached m n) (h : OppositePrice.priced d 5 190699758123) :
    10^9 * expected d ≤ 11545391224 := by
  exact (OppositePrice.price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.CappedEnergy
