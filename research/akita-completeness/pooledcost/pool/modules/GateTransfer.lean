import Pool.CommonGate

namespace PooledCost.LocalPrice

variable {n m r : ℕ}

theorem bonus (w : Raw r) (base add : Fin r → ℚ) (b v : ℚ)
    (first : mean w base ≤ b) (second : mean w add ≤ v - b) :
    mean w (fun i => base i + add i) ≤ v := by
  rw [Independent.mean_add]
  linarith

theorem raw_mask (h : Prefix n) (w : Raw r) (x y g : Fin r → ℚ)
    (large : Fin r → Bool) (u v b : ℚ)
    (cost : mean h.raw (proposal h) ≤ mean w x)
    (payment : mean w g ≤ b)
    (light : ∀ i, large i = false → x i ≤ y i + g i ∧ y i ≤ u)
    (heavy : ∀ i, large i = true → x i ≤ v + g i) :
    response h ≤ gamma / gap * multiplier h.xD *
      max (u + b - credit h + (v-u) * Mask.tail w large) 0 := by
  have l : ∀ i, large i = false → x i - g i ≤ u := by
    intro i hi
    have ⟨h1,h2⟩ := light i hi
    linarith
  have r : ∀ i, large i = true → x i - g i ≤ v := by
    intro i hi
    linarith [heavy i hi]
  have e := Mask.two_levels w (fun i => x i - g i) large u v l r
  have d : mean w (fun i => x i - g i) = mean w x - mean w g := by
    simp only [mean, mul_sub, Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (RawCost.factor_nonneg _)
  exact max_le_max (by linarith only [d, e, payment, cost]) le_rfl

def slope : ℚ := gamma / gap * 5 * (scale - alpha * 7726610880)

theorem slope_nonneg : 0 ≤ slope := by
  norm_num [slope, gamma, gap, scale, alpha]

theorem raw_rate (h : Prefix n) (w : Raw r) (x y g : Fin r → ℚ)
    (large : Fin r → Bool) (u v b : ℚ)
    (cost : mean h.raw (proposal h) ≤ mean w x)
    (payment : mean w g ≤ b)
    (light : ∀ i, large i = false → x i ≤ y i + g i ∧ y i ≤ u)
    (heavy : ∀ i, large i = true → x i ≤ v + g i)
    (budget : u + b ≤ credit h) (price : v - u ≤ scale - alpha * 7726610880) :
    response h ≤ slope * Mask.tail w large := by
  refine le_trans (raw_mask h w x y g large u v b cost payment light heavy) ?_
  have p : 0 ≤ Mask.tail w large := by
    unfold Mask.tail mean
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (w.nonneg i) (by dsimp only; split <;> norm_num)
  unfold slope
  rw [mul_assoc (_ * 5)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (RawCost.mult_limits _).2
    (by norm_num [gamma, gap, alpha, scale])) ?_ (le_max_right _ _)
      (by norm_num [gamma, gap, scale, alpha])
  exact max_le (by linarith only [budget, mul_le_mul_of_nonneg_right price p])
    (mul_nonneg (by norm_num [scale, alpha]) p)

theorem probability (d : Reached m n) (w : Fin m → Raw r)
    (large : Fin m → Fin r → Bool) (bad : Fin m → Bool) (q : Fin m → ℚ)
    (floor : ∀ j, 7726610880 ≤ V (d.history j))
    (except : ∑ j, (if bad j then d.mass j else 0) ≤ 216 / 10 ^ 12)
    (raw_nonneg : ∀ j, 0 ≤ q j)
    (selection : ∀ j, d.mass j ≤ 1003291 / 10 ^ 6 * q j)
    (cost : ∀ j, bad j = false →
      response (d.history j) ≤ slope * Mask.tail (w j) (large j)) :
    10^9 * expected d ≤ 3 + 12415777081 * ∑ j, q j * Mask.tail (w j) (large j) := by
  have fee : 10^9 * (∑ j, (if bad j then d.mass j else 0) * Mask.limit) ≤ 3 := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right except
      (by norm_num [Mask.limit, gamma, gap, scale, alpha, beta]))
      (by norm_num : (0:ℚ) ≤ 10^9)).trans
        (by norm_num [Mask.limit, gamma, gap, scale, alpha, beta])
  refine le_trans ?_ (add_le_add fee le_rfl)
  unfold expected
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have pt : 0 ≤ Mask.tail (w j) (large j) := by
    unfold Mask.tail mean
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg ((w j).nonneg i) (by dsimp only; split <;> norm_num)
  cases hb : bad j with
  | true =>
    simp only [ite_true]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Absolute.response_cap _ (floor j)) (d.nonneg j))
      (by norm_num)) (mul_nonneg (by norm_num) (mul_nonneg (raw_nonneg j) pt))
  | false =>
    simp only [Bool.false_eq_true, ite_false, zero_mul, mul_zero, zero_add]
    calc
      _ ≤ 10^9 * (1003291 / 10^6 * q j * (slope * Mask.tail (w j) (large j))) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (cost j hb) (d.nonneg j)).trans
            (mul_le_mul_of_nonneg_right (selection j) (mul_nonneg slope_nonneg pt))) (by norm_num)
      _ = 10^9 * (1003291 / 10^6) * slope * (q j * Mask.tail (w j) (large j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by norm_num [slope, gamma, gap, scale, alpha]) (mul_nonneg (raw_nonneg j) pt)

end PooledCost.LocalPrice
