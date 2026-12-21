import Pool.AbsoluteCeiling
import Mathlib.Tactic.Ring

namespace PooledCost.Mask

variable {m n r : ℕ}

def limit : ℚ := gamma / gap * 5 * (scale - (alpha + beta) * 7726610880)

def maskBill (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) : ℚ :=
  gamma / gap * multiplier h.xD * max (mean w q - credit h) 0

theorem valid (h : Prefix n) (w : Raw r) (q : Fin r → ℚ)
    (hq : mean h.raw (proposal h) ≤ mean w q) :
    response h ≤ maskBill h w q :=
  mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (RawCost.factor_nonneg _)

theorem excess (h : Prefix n) (w : Raw r) (q : Fin r → ℚ) :
    maskBill h w q ≤ gamma / gap * 5 * mean w (fun i => max (q i - credit h) 0) := by
  have hm : max (mean w q - credit h) 0 ≤ mean w (fun i => max (q i - credit h) 0) := by
    apply max_le
    · calc
        _ = ∑ i, w.mass i * (q i - credit h) := by
          simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (w.nonneg i)
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (w.nonneg i) (le_max_right _ _)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (RawCost.mult_limits h.xD).2
      (by norm_num [gamma, gap, scale, alpha])) hm
    (le_max_right _ _) (by norm_num [gamma, gap, scale, alpha])

theorem integrate (d : Reached m n) (w : Fin m → Raw r) (q : Fin m → Fin r → ℚ)
    (bad : Fin m → Bool)
    (floor : ∀ j, 7726610880 ≤ V (d.history j))
    (except : ∑ j, (if bad j then d.mass j else 0) ≤ 204 / 10 ^ 12)
    (hq : ∀ j, bad j = false →
      mean (d.history j).raw (proposal (d.history j)) ≤ mean (w j) (q j)) :
    expected d ≤ 2525 / 10 ^ 12 +
      ∑ j, d.mass j * maskBill (d.history j) (w j) (q j) := by
  have hl : 0 ≤ limit := by norm_num [limit, gamma, gap, scale, alpha, beta]
  have hbad : ∑ j, (if bad j then d.mass j else 0) * limit ≤ 2525 / 10 ^ 12 := by
    rw [← Finset.sum_mul]
    exact le_trans (mul_le_mul_of_nonneg_right except hl)
      (by norm_num [limit, gamma, gap, scale, alpha, beta])
  refine le_trans ?_ (add_le_add_left hbad _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  cases hb : bad j with
  | true =>
    simp only [ite_true]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (Absolute.response_cap _ (floor j)) (d.nonneg j))
      (mul_nonneg (d.nonneg j) (mul_nonneg (RawCost.factor_nonneg _) (le_max_right _ _)))
  | false =>
    simp only [Bool.false_eq_true, ite_false, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (valid _ _ _ (hq j hb)) (d.nonneg j)

end PooledCost.Mask
