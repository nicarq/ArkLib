import Pool.PooledColumns
import Pool.ResidualProjection

namespace PooledCost.NarrowEnergy

variable {m n : ℕ}

def base : ℚ := scale - (alpha + beta) * ((scale + 7813954196) / 8)

theorem at_history (h : Prefix n) (e : ℚ) (he : 0 ≤ e)
    (hp : mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + e) :
    response h ≤ gamma / gap * (base * multiplier h.xD + 5 * (alpha + beta) / 8 * e) := by
  have hline := PooledColumns.proposal_line h (1/2) 8 ((scale+7813954196)/8) (e/8)
    (by norm_num) (by norm_num) (by norm_num [alpha, beta])
    (by norm_num [alpha, scale]) (by norm_num [alpha, beta, scale])
    (div_nonneg he (by norm_num)) (by linarith only [hp])
  have ht : max (mean h.raw (proposal h) - credit h) 0 ≤ base + (alpha + beta) * (e / 8) := by
    refine max_le ?_ (add_nonneg (by norm_num [base, scale, alpha, beta])
      (mul_nonneg (by norm_num [alpha, beta]) (div_nonneg he (by norm_num))))
    unfold base credit
    linarith only [hline]
  refine (mul_le_mul_of_nonneg_left ht (RawCost.factor_nonneg h.xD)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma, gap, scale, alpha])
  have hm := mul_le_mul_of_nonneg_right (RawCost.mult_limits h.xD).2
    (mul_nonneg (by norm_num [alpha, beta] : 0 ≤ alpha + beta) he)
  linarith only [hm]

theorem joint (d : Reached m n) (e : Fin m → ℚ) (k b : ℚ)
    (he : ∀ j, 0 ≤ e j)
    (hp : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + e j)
    (hm : ∑ j, d.mass j * multiplier (d.history j).xD ≤ k)
    (hb : ∑ j, d.mass j * e j ≤ b) :
    expected d ≤ gamma / gap * (base * k + 5 * (alpha + beta) / 8 * b) := by
  have hmk := mul_le_mul_of_nonneg_left hm (by norm_num [base, scale, alpha, beta] : 0 ≤ base)
  have heb := mul_le_mul_of_nonneg_left hb
    (by norm_num [alpha, beta] : 0 ≤ 5 * (alpha + beta) / 8)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hmk heb)
    (by norm_num [gamma, gap, scale, alpha]))
  rw [expected, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_left (at_history (d.history j) (e j) (he j) (hp j))
    (d.nonneg j)).trans (le_of_eq (by ring))

theorem universal (d : Reached m n) (e : Fin m → ℚ)
    (he : ∀ j, 0 ≤ e j)
    (hp : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + e j)
    (hb : ∑ j, d.mass j * e j ≤ 162057981102) :
    expected d ≤ 11832063256 / 1000000000 := by
  have hm : ∑ j, d.mass j * multiplier (d.history j).xD ≤ 5 := by
    calc
      _ ≤ ∑ j, d.mass j * 5 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (RawCost.mult_limits _).2 (d.nonneg j)
      _ ≤ 5 := by rw [← Finset.sum_mul]; linarith only [d.total]
  refine (joint d e _ _ he hp hm hb).trans ?_
  norm_num [base, gamma, gap, scale, alpha, beta]

theorem energy (d : Reached m n) (e a r : Fin m → ℚ) (b : ℚ)
    (he : ∀ j, 0 ≤ e j)
    (hp : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + e j)
    (hb : ∑ j, d.mass j * e j ≤ 162057981102)
    (hx : ∀ j, ResidualProjection.residual (d.history j).xD (a j) (r j))
    (ha : ∑ j, d.mass j * a j ≤ 1736226 / 1000000000)
    (hr : ∑ j, d.mass j * r j ≤ b) :
    expected d ≤ gamma / gap * (base * ResidualProjection.coefficient b +
      5 * (alpha + beta) / 8 * 162057981102) :=
  joint d e _ _ he hp (ResidualProjection.average d a r _ hx ha hr) hb

theorem diagnostic (d : Reached m n) (e a : Fin m → ℚ)
    (he : ∀ j, 0 ≤ e j)
    (hp : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ 8 * V h - 7813954196 + e j)
    (hb : ∑ j, d.mass j * e j ≤ 162057981102)
    (ha : ∀ j, ImageReserve.Covered (d.history j).xD (a j))
    (budget : ∑ j, d.mass j * a j ≤ 4 / 1000) :
    expected d ≤ 2724124496 / 1000000000 := by
  refine (joint d e _ _ he hp (ImageReserve.diagnostic d a ha budget) hb).trans ?_
  norm_num [base, gamma, gap, scale, alpha, beta]

end PooledCost.NarrowEnergy
