import Pool.CoupledBills

namespace PooledCost.OccupiedColumns

variable {m n : ℕ}

theorem on_average (d : Reached m n) (k c : ℚ) (e : Fin m → ℚ) (b : ℚ)
    (hc : beta ≤ c) (hk : (alpha + beta) * k ≤ scale)
    (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (proposal h) ≤ scale - alpha * k + c * (V h - k) + (alpha + c) * e j)
    (limit : ∑ j, d.mass j * e j ≤ b) :
    expected d ≤ gamma / gap * 5 * (scale - (alpha + beta) * k + (alpha + beta) * b) := by
  calc
    _ ≤ ∑ j, d.mass j * (gamma / gap * 5 *
         (scale - (alpha + beta) * k + (alpha + beta) * e j)) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (DigitLaw.bill_intersection (d.history j) k c (e j) hc (he j) hk (price j)) (d.nonneg j)
    _ = gamma / gap * 5 * ((∑ j, d.mass j) * (scale - (alpha + beta) * k) +
          (alpha + beta) * ∑ j, d.mass j * e j) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma, gap, scale, alpha])
      exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr hk) d.total)
        (mul_le_mul_of_nonneg_left limit (by norm_num [alpha, beta]))

theorem affine (d : Reached m n) (c a b : ℚ) (e : Fin m → ℚ)
    (hc : beta ≤ c) (ha : 0 ≤ a) (he : ∀ j, 0 ≤ e j)
    (price : ∀ j, let h := d.history j
      mean h.raw (proposal h) ≤ c * V h + a + e j)
    (limit : ∑ j, d.mass j * e j ≤ b) :
    expected d ≤ gamma / gap * 5 * (scale - (alpha + beta) * ((scale - a - b) / (alpha + c))) := by
  have hh : 0 < alpha + c := by unfold alpha; unfold beta at hc; linarith
  have hk : (alpha + beta) * ((scale - a) / (alpha + c)) ≤ scale := by
    rw [← mul_div_assoc, div_le_iff₀ hh]
    have h1 := mul_nonneg (by norm_num [alpha, beta] : 0 ≤ alpha + beta) ha
    have h2 := mul_le_mul_of_nonneg_left hc (by norm_num [scale] : 0 ≤ scale)
    linarith only [h1, h2]
  have hu := on_average d ((scale - a) / (alpha + c)) c (fun j => e j / (alpha + c))
    (b / (alpha + c)) hc hk (fun j => div_nonneg (he j) hh.le)
  have hp : ∀ j, let h := d.history j
      mean h.raw (proposal h) ≤ scale - alpha * ((scale - a) / (alpha + c)) +
      c * (V h - (scale - a) / (alpha + c)) + (alpha + c) * (e j / (alpha + c)) := by
    intro j
    apply (price j).trans
    apply le_of_eq
    have hv := mul_div_cancel₀ (scale - a) hh.ne'
    rw [mul_div_cancel₀ _ hh.ne']
    linarith only [hv]
  have hl : ∑ j, d.mass j * (e j / (alpha + c)) ≤ b / (alpha + c) := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right limit (inv_nonneg.mpr hh.le)
  refine (hu hp hl).trans (le_of_eq ?_)
  ring

theorem count (h : Prefix n) (cover : Fin 512 → ℚ) (bound err price : Fin 512 → ℚ)
    (c d k : ℚ) (hd : 0 ≤ d) (hk : k ≤ ∑ j, cover j)
    (hp : mean h.raw (proposal h) ≤ ∑ j, price j)
    (hq : ∀ j, price j ≤ c * h.W j + bound j - d * cover j + err j) :
    mean h.raw (proposal h) ≤ c * V h + ((∑ j, bound j) - d * k) + ∑ j, err j := by
  apply hp.trans
  refine (Finset.sum_le_sum (fun j _ => hq j)).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold V
  linarith only [mul_le_mul_of_nonneg_left hk hd]

theorem orthogonal (a b u v : ℚ) :
    (u * a + v * b) ^ 2 + (u * b - v * a) ^ 2 = (u ^ 2 + v ^ 2) * (a ^ 2 + b ^ 2) := by
  ring

end PooledCost.OccupiedColumns
