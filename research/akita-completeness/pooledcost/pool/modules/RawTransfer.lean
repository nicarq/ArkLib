import Pool.MaskComparison

namespace PooledCost.Transfer

variable {m n r : ℕ}

def units (h : Prefix n) : ℚ := min (V h) (cutoff * scale / alpha) / 10 ^ 6

def surplus (w : Raw r) (t : Fin r → ℚ) : ℚ :=
  mean w fun i => max (t i - 1480) 0

theorem units_nonneg (h : Prefix n) : 0 ≤ units h :=
  div_nonneg (le_min (RawCost.V_nonneg h) (by norm_num [cutoff, scale, gap, alpha]))
    (by norm_num)

theorem prefix_cost (h : Prefix n) (w : Raw r) (t : Fin r → ℚ) :
    Mask.maskBill h w (fun i => units h * t i) ≤
      gamma / gap * 5 * (units h * surplus w t) := by
  have hc : units h * 1480 ≤ credit h := by
    have hmin := min_le_left (V h) (cutoff * scale / alpha)
    unfold units credit beta
    linarith
  refine le_trans (Mask.excess h w (fun i => units h * t i)) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma, gap, scale, alpha])
  unfold surplus mean
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (units h)]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
  apply max_le
  · have ht := mul_le_mul_of_nonneg_left (le_max_left (t i - 1480) 0) (units_nonneg h)
    linarith
  · exact mul_nonneg (units_nonneg h) (le_max_right _ _)

theorem selected (h : Prefix n) (w : Raw r) (t : Fin r → ℚ) (p q : ℚ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p ≤ 1003291 / 10 ^ 6 * q) :
    10 ^ 9 * (p * Mask.maskBill h w (fun i => units h * t i)) ≤
      20799 * (q * surplus w t) := by
  have ht : 0 ≤ surplus w t :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (le_max_right _ _)
  have hfactor : 0 ≤ gamma / gap * 5 := by norm_num [gamma, gap, scale, alpha]
  have hcost := mul_nonneg hfactor (mul_nonneg (units_nonneg h) ht)
  have hbound : 10 ^ 9 * (1003291 / 10 ^ 6) * (gamma / gap * 5) * units h ≤ 20799 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (min_le_right (V h) (cutoff * scale / alpha))
        (by norm_num : (0 : ℚ) ≤ 10 ^ 6)) ?_) ?_ <;>
      norm_num [gamma, gap, scale, alpha, cutoff]
  calc
    _ ≤ 10 ^ 9 * (1003291 / 10 ^ 6 * q * (gamma / gap * 5 * (units h * surplus w t))) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (prefix_cost h w t) hp).trans
          (mul_le_mul_of_nonneg_right hs hcost)) (by norm_num)
    _ = (10 ^ 9 * (1003291 / 10 ^ 6) * (gamma / gap * 5) * units h) * (q * surplus w t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (mul_nonneg hq ht)

theorem trajectory (d : Reached m n) (w : Fin m → Raw r) (t : Fin m → Fin r → ℚ)
    (bad : Fin m → Bool) (q : Fin m → ℚ)
    (floor : ∀ j, 7726610880 ≤ V (d.history j))
    (except : ∑ j, (if bad j then d.mass j else 0) ≤ 204 / 10 ^ 12)
    (raw_nonneg : ∀ j, 0 ≤ q j)
    (selection : ∀ j, d.mass j ≤ 1003291 / 10 ^ 6 * q j)
    (cost : ∀ j, bad j = false →
      mean (d.history j).raw (proposal (d.history j)) ≤
        mean (w j) (fun i => units (d.history j) * t j i)) :
    10 ^ 9 * expected d ≤ 2525 / 1000 + 20799 * ∑ j, q j * surplus (w j) (t j) := by
  have h := Mask.integrate d w (fun j i => units (d.history j) * t j i) bad floor except cost
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 10 ^ 9)) ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (by norm_num) (Finset.sum_le_sum fun j _ =>
    selected _ _ _ _ _ (d.nonneg j) (raw_nonneg j) (selection j))

end PooledCost.Transfer
