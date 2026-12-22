import Pool.ProjectionMultiplier

namespace PooledCost.ShiftedTail

open ImageReserve
variable {m n : ℕ}

def tail (h : Prefix n) (t : ℚ) : ℚ :=
  mean h.raw (fun i => max (proposal h i - credit h - scale * t) 0) / scale

theorem plane (h : Prefix n) (t : ℚ) (ht : 0 ≤ t) :
    response h ≤ gamma / gap * scale *
      (t * multiplier h.xD + 5 * tail h t) := by
  have hz : 0 ≤ scale := by norm_num [scale]
  have htail : 0 ≤ tail h t :=
    div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (h.raw.nonneg i)
      (le_max_right _ _))) hz
  have hu : max (mean h.raw (proposal h) - credit h) 0 ≤
      scale * (t + tail h t) := by
    refine max_le ?_ (mul_nonneg hz (add_nonneg ht htail))
    have hs : ∑ i, h.raw.mass i * (proposal h i - credit h - scale*t) ≤
        mean h.raw (fun i => max (proposal h i - credit h - scale*t) 0) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _)
        (h.raw.nonneg i)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.raw.total, one_mul] at hs
    rw [mul_add, tail, mul_div_cancel₀ _ (by norm_num [scale])]
    exact sub_le_iff_le_add'.mp hs
  have hm := mul_le_mul_of_nonneg_right (RawCost.mult_limits h.xD).2 htail
  refine (mul_le_mul_of_nonneg_left hu (RawCost.factor_nonneg h.xD)).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gamma, gap, scale, alpha])
  linarith only [mul_le_mul_of_nonneg_left hm hz]

theorem integrated (d : Reached m n) (t k b : ℚ) (ht : 0 ≤ t)
    (hm : ∑ j, d.mass j * multiplier (d.history j).xD ≤ k)
    (hb : ∑ j, d.mass j * tail (d.history j) t ≤ b) :
    expected d ≤ gamma / gap * scale * (t * k + 5 * b) := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hm ht)
    (mul_le_mul_of_nonneg_left hb (show 0 ≤ (5 : ℚ) by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (by norm_num [gamma, gap, scale, alpha]))
  rw [expected, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    (mul_le_mul_of_nonneg_left (plane (d.history j) t ht) (d.nonneg j)).trans
      (le_of_eq (by ring))

theorem reserve (d : Reached m n) (a : Fin m → ℚ) (t b A : ℚ) (ht : 0 ≤ t)
    (ha : ∀ j, Covered (d.history j).xD (a j))
    (hq : ∑ j, d.mass j * a j ≤ A)
    (hb : ∑ j, d.mass j * tail (d.history j) t ≤ b) :
    expected d ≤ gamma / gap * scale * (t * ((rate - baseline + A) / rate) + 5 * b) := by
  refine integrated d _ _ _ ht ?_ hb
  rw [le_div_iff₀ rate_positive, mul_comm]
  exact (reached d a ha).trans (add_le_add (le_refl _) hq)

theorem diagnostic (d : Reached m n) (a : Fin m → ℚ)
    (ha : ∀ j, Covered (d.history j).xD (a j))
    (hq : ∑ j, d.mass j * a j ≤ 3899691 / 10^9)
    (hb : ∑ j, d.mass j * tail (d.history j) (30000 / 10^9) ≤
      (1003291 / 10^6) * (1814 / 10^9)) :
    expected d ≤ 100309 / 10^9 := by
  refine (reserve d a _ _ _ (by norm_num) ha hq hb).trans ?_
  norm_num [rate, baseline, gamma, gap, scale, alpha, beta]

theorem narrower (d : Reached m n) (a : Fin m → ℚ)
    (ha : ∀ j, Covered (d.history j).xD (a j))
    (hq : ∑ j, d.mass j * a j ≤ 3899826 / 10^9)
    (hb : ∑ j, d.mass j * tail (d.history j) (30000 / 10^9) ≤
      (1000421 / 10^6) * (1808 / 10^9)) :
    expected d ≤ 100174 / 10^9 := by
  refine (reserve d a _ _ _ (by norm_num) ha hq hb).trans ?_
  norm_num [rate, baseline, gamma, gap, scale, alpha, beta]

end PooledCost.ShiftedTail
