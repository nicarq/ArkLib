import Statement
import Pool.IndicatorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PooledCost.ReachTail

variable {n : ℕ}

theorem enabled_iff (h : Prefix n)
    (hprice : allowance h ≤ scale - gap * (1 - h.xD)) :
    (allowance h ≤ cutoff * scale ∧ 0 < multiplier h.xD) ↔ h.xD < 99 / 100 := by
  constructor
  · intro hp
    by_contra! hx
    have hz := hp.2
    rw [multiplier, ite_eq_left hx] at hz
    exact (lt_irrefl _) hz
  · intro hx
    constructor
    · norm_num [cutoff, gap, scale, alpha] at hprice ⊢
      linarith only [hx, hprice]
    · rw [multiplier, ite_eq_right (not_le.mpr hx)]
      split
      · exact div_pos (by norm_num) (by linarith only [hx])
      · norm_num

theorem column_tail (w : Raw n) (u y : Fin n → ℚ) (hu : ∀ i, 0 ≤ u i)
    (c : ℚ) (hc : c ≤ 2293 ^ 2)
    (a : ℚ) (ha : mean w (fun i => u i * (y i - 19264) ^ 2) ≥ a)
    (b : ℚ) (hb : mean w (fun i => u i * (y i - 19264) ^ 4) ≤ b)
    (hc0 : 0 ≤ c) :
    ((2293 ^ 2 - c) ^ 2 - c ^ 2) * mean w u + 2 * c * a - b ≤
      (2293 ^ 2 - c) ^ 2 * mean w (fun i => if 16971 < y i then u i else 0) := by
  have hpt (i : Fin n) :
      ((2293 ^ 2 - c) ^ 2 - c ^ 2) * u i +
        2 * c * (u i * (y i - 19264) ^ 2) ≤
      (2293 ^ 2 - c) ^ 2 * (if 16971 < y i then u i else 0) +
        u i * (y i - 19264) ^ 4 := by
    split
    · linarith only [mul_nonneg (hu i) (sq_nonneg ((y i - 19264) ^ 2 - c))]
    · rename_i hy
      have hk : (2293 : ℚ) ^ 2 ≤ (y i - 19264) ^ 2 := by
        nlinarith only [hy, sq_nonneg (y i - 16971)]
      have hs := mul_self_le_mul_self (sub_nonneg.mpr hc) (sub_le_sub hk (le_refl c))
      linarith only [mul_le_mul_of_nonneg_left hs (hu i)]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hpt i) (w.nonneg i)
  simp only [mul_add, Finset.sum_add_distrib] at hh
  have he :
      ((2293 ^ 2 - c) ^ 2 - c ^ 2) * mean w u +
        2 * c * mean w (fun i => u i * (y i - 19264) ^ 2) ≤
      (2293 ^ 2 - c) ^ 2 * mean w (fun i => if 16971 < y i then u i else 0) +
        mean w (fun i => u i * (y i - 19264) ^ 4) := by
    rw [← Independent.mean_scale, ← Independent.mean_scale, ← Independent.mean_scale]
    simpa only [mean, mul_add, Finset.sum_add_distrib] using hh
  linarith only [he, hb, mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * c by positivity)]

theorem high_reach (w : Raw n) (u y : Fin n → ℚ) (hu : ∀ i, 0 ≤ u i)
    (hm : 99672 / 100000 ≤ mean w u)
    (hsecond : 629408 * mean w u - 127181 ≤
      mean w (fun i => u i * (y i - 19264) ^ 2))
    (hfourth : mean w (fun i => u i * (y i - 19264) ^ 4) ≤ 1582698534560) :
    9411 / 10000 < mean w (fun i => if 16971 < y i then u i else 0) := by
  have h := column_tail w u y hu 222000 (by norm_num) _ hsecond _ hfourth (by norm_num)
  linarith only [h, hm]

end PooledCost.ReachTail
