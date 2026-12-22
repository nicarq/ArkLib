import Pool.ProjectionMultiplier
import Pool.PooledColumns

namespace PooledCost.ResidualProjection

open ImageReserve
variable {m n : ℕ}

def knownWeight : ℚ := 20567920217 / 46095619198
def reserve : ℚ := knownWeight * (baseline - 3 * rate / 16)
def residual (x a r : ℚ) : Prop :=
  0 ≤ r ∧ (1 ≤ a ∨ (reserve ≤ a ∧ reserve + 2 * rate * (x - alpha / gap * r) ≤ a))
def coefficient (b : ℚ) : ℚ :=
  1 - 5 * reserve / (2 * rate) + 5 / (2 * rate) * (1736226 / 1000000000) +
    (5 * alpha / gap) * b

theorem quadratic (x : ℚ) :
    baseline - 3 * rate / 16 + 2 * rate * max x 0 ≤
      baseline + rate * (x + 4 * x ^ 2 / 3) := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]
    linarith only [mul_nonneg rate_positive.le (sq_nonneg (8*x+3))]
  · rw [max_eq_left h]
    linarith only [mul_nonneg rate_positive.le (sq_nonneg (8*x-3))]

theorem chord (x : ℚ) : multiplier x ≤ 1 + 5 * max x 0 := by
  have h0 := le_max_right x 0
  have hx := le_max_left x 0
  unfold multiplier
  split
  · linarith only [h0]
  split
  · rename_i he
    rw [div_le_iff₀ (by linarith only [he])]
    linarith only [hx, mul_le_mul_of_nonneg_right he h0]
  · rename_i he
    linarith only [he,hx]

theorem point {x a r : ℚ} (ha : residual x a r) :
    multiplier x ≤ 1 - 5 * reserve / (2 * rate) + 5 / (2 * rate) * a +
      (5 * alpha / gap) * r := by
  have hr := mul_nonneg (show 0 ≤ alpha / gap by norm_num [gap, scale, alpha]) ha.1
  have hrate : 0 < 2 * rate := mul_pos (by norm_num) rate_positive
  have hmul : 2 * rate * multiplier x ≤
      2 * rate + 5 * (a - reserve) + 5 * (2 * rate) * (alpha / gap * r) := by
    rcases ha.2 with h | h
    · have hl : reserve + 2 * rate ≤ 1 := by
        norm_num [reserve, knownWeight, baseline, rate, gamma, beta, scale, gap, alpha]
      linarith only [mul_le_mul_of_nonneg_left (RawCost.mult_limits x).2 hrate.le,
        h, hl, hrate, mul_nonneg hrate.le hr]
    have hk : 2 * rate * max x 0 ≤ a - reserve + 2 * rate * (alpha / gap * r) := by
      rw [mul_max_of_nonneg _ _ hrate.le, mul_zero]
      exact max_le (by linarith only [h.2]) (add_nonneg (sub_nonneg.mpr h.1)
        (mul_nonneg hrate.le hr))
    linarith only [hk, mul_le_mul_of_nonneg_left (chord x) hrate.le]
  apply le_of_mul_le_mul_left _ hrate
  refine hmul.trans (le_of_eq ?_)
  rw [mul_add, mul_add, mul_sub (2*rate), mul_div_cancel₀ _ hrate.ne',
    ← mul_assoc (2*rate) (5/(2*rate)) a,
    mul_div_cancel₀ _ hrate.ne']
  ring

theorem average (d : Reached m n) (a r : Fin m → ℚ) (b : ℚ)
    (hx : ∀ j, residual (d.history j).xD (a j) (r j))
    (ha : ∑ j, d.mass j * a j ≤ 1736226 / 1000000000)
    (hr : ∑ j, d.mass j * r j ≤ b) :
    ∑ j, d.mass j * multiplier (d.history j).xD ≤ coefficient b := by
  have h0 : 0 ≤ 1 - 5 * reserve / (2 * rate) := by
    norm_num [reserve, knownWeight, baseline, rate, gamma, beta, scale, gap, alpha]
  have h1 := mul_le_of_le_one_right h0 d.total
  have h2 := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 5 / (2 * rate) from div_nonneg (by norm_num)
      (mul_nonneg (by norm_num) rate_positive.le))
  have h3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 5 * alpha / gap by
    norm_num [alpha, gap, scale])
  refine le_trans ?_ (add_le_add (add_le_add h1 h2) h3)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (point (hx j)) (d.nonneg j)).trans (le_of_eq (by ring))

theorem sparse_pairs (d : Reached m n) (a r : Fin m → ℚ)
    (hx : ∀ j, residual (d.history j).xD (a j) (r j))
    (ha : ∑ j, d.mass j * a j ≤ 1736226 / 1000000000)
    (hr : ∑ j, d.mass j * r j ≤ 188013759991) :
    ∑ j, d.mass j * multiplier (d.history j).xD ≤ 3984802474 / 1000000000 := by
  refine (average d a r _ hx ha hr).trans ?_
  norm_num [coefficient, reserve, knownWeight, baseline, rate, gamma, beta, scale, gap, alpha]

theorem no_pairs (d : Reached m n) (a r : Fin m → ℚ)
    (hx : ∀ j, residual (d.history j).xD (a j) (r j))
    (ha : ∑ j, d.mass j * a j ≤ 1736226 / 1000000000)
    (hr : ∑ j, d.mass j * r j ≤ 49930722392) :
    ∑ j, d.mass j * multiplier (d.history j).xD ≤ 1974127020 / 1000000000 := by
  refine (average d a r _ hx ha hr).trans ?_
  norm_num [coefficient, reserve, knownWeight, baseline, rate, gamma, beta, scale, gap, alpha]

end PooledCost.ResidualProjection
