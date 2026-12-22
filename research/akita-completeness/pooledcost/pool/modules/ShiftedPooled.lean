import Pool.CarryBudget
import Pool.ShiftedReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.ShiftedPooled

variable {n m : ℕ}

theorem at_prefix (h : Prefix n) (s k e : ℚ)
    (hs : 2*(alpha+beta) ≤ s) (hk : 2*alpha*k ≤ scale)
    (hf : (alpha+beta)*k ≤ scale) (he : 0 ≤ e)
    (hp : mean h.raw (pooled h) ≤ scale + s*(V h - k + e)) :
    response h ≤ gamma / gap *
      ((scale-(alpha+beta)*k) * multiplier h.xD + 5*(alpha+beta)*e) := by
  have hp' := PooledColumns.proposal_line h (1/2) s k e (by norm_num) (by norm_num)
    (by linarith only [hs]) (by linarith only [hk]) hf he hp
  have bound : max (mean h.raw (proposal h) - credit h) 0 ≤
      scale-(alpha+beta)*k + (alpha+beta)*e := by
    refine max_le ?_ (add_nonneg (sub_nonneg.mpr hf)
      (mul_nonneg (by norm_num [alpha,beta]) he))
    unfold credit
    linarith only [hp']
  refine (mul_le_mul_of_nonneg_left bound (RawCost.factor_nonneg h.xD)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma,gap,scale,alpha])
  linarith only [mul_le_mul_of_nonneg_right (RawCost.mult_limits h.xD).2
    (mul_nonneg (show 0 ≤ alpha+beta by norm_num [alpha,beta]) he)]

theorem priced (d : Reached m n) (s k b t : ℚ) (e : Fin m → ℚ)
    (hs : 2*(alpha+beta) ≤ s) (hk : 2*alpha*k ≤ scale)
    (hf : (alpha+beta)*k ≤ scale) (he : ∀ j, 0 ≤ e j)
    (hp : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ scale + s*(V h - k + e j))
    (hb : ∑ j, d.mass j * e j ≤ b)
    (ht : ∑ j, d.mass j * multiplier (d.history j).xD ≤ t) :
    expected d ≤ gamma / gap * ((scale-(alpha+beta)*k)*t+5*(alpha+beta)*b) := by
  have ht' := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hf)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 5*(alpha+beta) by norm_num [alpha,beta])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add ht' hb')
    (by norm_num [gamma, gap, scale, alpha]))
  rw [expected, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (at_prefix (d.history j) s k _ hs hk hf (he j) (hp j))
      (d.nonneg j)).trans (le_of_eq (by ring))

end PooledCost.ShiftedPooled
