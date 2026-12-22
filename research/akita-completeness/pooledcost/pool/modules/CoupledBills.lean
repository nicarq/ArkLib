import Pool.PhysicalCap
import Pool.IndicatorAverage

namespace PooledCost.DigitLaw

variable {n : ℕ}

theorem sum_hinge (w : Raw n) (x y : Fin n → ℚ) (s t : ℚ) :
    mean w (fun i => max (x i + y i - (s + t)) 0) ≤
    mean w (fun i => max (x i - s) 0) + mean w (fun i => max (y i - t) 0) := by
  rw [← Independent.mean_add]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [add_sub_add_comm]
  exact add_le_add (le_max_left _ _) (le_max_left _ _)

theorem comonotone_hinge {m : ℕ} (w : Raw n) (v : Raw m) (x y : Fin n → ℚ)
    (u z : Fin m → ℚ) (s t : ℚ)
    (hx : mean w (fun i => max (x i - s) 0) ≤ mean v (fun j => max (u j - s) 0))
    (hy : mean w (fun i => max (y i - t) 0) ≤ mean v (fun j => max (z j - t) 0))
    (hs : ∀ j, (u j ≤ s ∧ z j ≤ t) ∨ (s ≤ u j ∧ t ≤ z j)) :
    mean w (fun i => max (x i + y i - (s + t)) 0) ≤
    mean v (fun j => max (u j + z j - (s + t)) 0) := by
  refine (sum_hinge w x y s t).trans ((add_le_add hx hy).trans ?_)
  rw [← Independent.mean_add]
  apply le_of_eq
  apply congrArg (mean v)
  funext j
  rcases hs j with ⟨a,b⟩ | ⟨a,b⟩
  · simp only [max_eq_right (sub_nonpos.mpr a), max_eq_right (sub_nonpos.mpr b),
      max_eq_right (sub_nonpos.mpr (add_le_add a b)), zero_add]
  · rw [max_eq_left (sub_nonneg.mpr a), max_eq_left (sub_nonneg.mpr b),
      max_eq_left (sub_nonneg.mpr (add_le_add a b)), add_sub_add_comm]

theorem bill_intersection (h : Prefix n) (k c e : ℚ)
    (hc : beta ≤ c) (he : 0 ≤ e) (hk : (alpha + beta) * k ≤ scale)
    (bound : mean h.raw (proposal h) ≤ scale - alpha * k + c * (V h - k) + (alpha + c) * e) :
    response h ≤ gamma / gap * 5 * (scale - (alpha + beta) * k + (alpha + beta) * e) := by
  have hf := mul_le_mul_of_nonneg_left (RawCost.mult_limits h.xD).2
    (by norm_num [gamma, gap, scale, alpha] : 0 ≤ gamma / gap)
  have hl := add_nonneg (sub_nonneg.mpr hk)
    (mul_nonneg (show 0 ≤ alpha + beta by norm_num [alpha, beta]) he)
  apply mul_le_mul hf _ (le_max_right _ _) (by norm_num [gamma, gap, scale, alpha])
  rcases le_total k (V h + e) with ha | ha
  · refine (PhysicalCap.after_credit h).trans (max_le ?_ hl)
    have := mul_le_mul_of_nonneg_left ha (by norm_num [alpha, beta] : 0 ≤ alpha + beta)
    linarith only [this]
  · apply max_le _ hl
    have := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hc)
    unfold credit
    linarith only [this, bound]

end PooledCost.DigitLaw
