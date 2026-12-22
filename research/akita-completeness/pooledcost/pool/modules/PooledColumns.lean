import Pool.OccupiedColumns
import Pool.ResponseCap

namespace PooledCost.PooledColumns

variable {m n : ℕ}

theorem chord (h : Prefix n) (r : ℚ) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : allowance h ≤ (1-r)*scale) :
    mean h.raw (proposal h) ≤ r * mean h.raw (pooled h) + ((1-r)*scale - allowance h) := by
  let q := (1-r)*scale - allowance h
  have hq : 0 ≤ q := sub_nonneg.mpr ha
  calc
    _ ≤ ∑ i, h.raw.mass i * (r * pooled h i + q) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.raw.nonneg i)
      rw [RawCost.identity]
      have hp : 0 ≤ pooled h i := by
        unfold pooled
        split
        · exact le_min (by norm_num [scale])
            (Finset.sum_nonneg fun j _ => Nat.cast_nonneg (h.C i j))
        · exact le_rfl
      have hc : pooled h i ≤ scale := by
        unfold pooled
        split
        · exact min_le_left _ _
        · norm_num [scale]
      refine max_le ?_ (add_nonneg (mul_nonneg hr hp) hq)
      have := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)
      dsimp [q]
      linarith only [this]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h.raw.total, one_mul]
      unfold mean
      rw [Finset.mul_sum]
      exact congrArg (· + q) (Finset.sum_congr rfl fun i _ => by ring)

theorem proposal_line (h : Prefix n) (r c k e : ℚ)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hc : alpha + beta ≤ r*c)
    (hk : alpha*k ≤ (1-r)*scale) (hf : (alpha + beta)*k ≤ scale)
    (he : 0 ≤ e) (price : mean h.raw (pooled h) ≤ scale + c * (V h - k + e)) :
    mean h.raw (proposal h) ≤ scale - alpha*k + beta*(V h-k) + (alpha + beta)*e := by
  rcases le_total k (V h + e) with hle | hle
  · refine (Absolute.mean_cap h).trans (max_le ?_ ?_)
    · have := mul_le_mul_of_nonneg_left hle (show 0 ≤ alpha + beta by norm_num [alpha,beta])
      unfold allowance
      linarith only [this]
    · have hp := mul_nonneg (show 0 ≤ beta by norm_num [beta]) (RawCost.V_nonneg h)
      have hq := mul_nonneg (show 0 ≤ alpha + beta by norm_num [alpha,beta]) he
      linarith only [hf, hp, hq]
  · have ha := mul_le_mul_of_nonneg_left (show V h ≤ k by linarith only [hle,he])
      (show 0 ≤ alpha by norm_num [alpha])
    refine (chord h r hr hu (ha.trans hk)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left price hr
    have h2 := mul_le_mul_of_nonneg_right hc (show 0 ≤ k - (V h + e) by linarith only [hle])
    unfold allowance
    linarith only [h1,h2]

theorem integrate (d : Reached m n) (r c k b : ℚ) (e : Fin m → ℚ)
    (hr : 0 ≤ r) (hu : r ≤ 1) (hc : alpha + beta ≤ r*c)
    (hk : alpha*k ≤ (1-r)*scale) (hf : (alpha + beta)*k ≤ scale)
    (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ scale + c * (V h - k + e j))
    (budget : ∑ j, d.mass j * e j ≤ b) :
    expected d ≤ gamma / gap * 5 * (scale - (alpha + beta) * k + (alpha + beta) * b) := by
  apply OccupiedColumns.on_average d k beta e b le_rfl hf he _ budget
  exact fun j => proposal_line (d.history j) r c k (e j) hr hu hc hk hf (he j) (price j)

end PooledCost.PooledColumns
