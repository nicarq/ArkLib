import Pool.PooledColumns

namespace PooledCost.LowCover

variable {m n t : ℕ}

def prior : ℚ := 1 - 32792826/10^10

def second : ℚ := 1 - 15/10^10

def firstError : ℚ := 1/2^41 + 2*41664/2^35

def quotientError : ℚ := 1441*1442/(2*2^29) + 1/2^25

theorem selected (w : Raw t) (energy first quotient : Fin t → ℚ) (actual : ℚ)
    (hf : prior * mean w first ≤ firstError)
    (hq : prior * mean w quotient ≤ quotientError)
    (he : ∀ i, energy i ≤ 1024*14336-5215360+first i*5215360+quotient i*(48*1662))
    (hs : second * actual ≤ mean w energy) :
    actual ≤ 9464872 := by
  have h : mean w energy ≤ 1024*14336-5215360 +
      mean w first * 5215360 + mean w quotient * (48*1662) := by
    calc
      _ ≤ ∑ i, w.mass i * (1024*14336-5215360+first i*5215360+quotient i*(48*1662)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (w.nonneg i)
      _ = _ := by
        simp only [mean, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
          w.total, one_mul]
  norm_num [prior, second, firstError, quotientError] at hf hq hs
  linarith only [hf,hq,hs,h]

theorem charge (d : Reached m n) (low error : Fin m → ℚ) (c a b u : ℚ)
    (hc : 2 ≤ c) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hl : ∀ j, 0 ≤ low j) (he : ∀ j, 0 ≤ error j)
    (price : ∀ j, let h := d.history j
      mean h.raw (pooled h) ≤ c * V h + a + error j + u * low j)
    (budget : ∑ j, d.mass j * error j ≤ b)
    (sides : ∑ j, d.mass j * low j ≤ 9464872) :
    expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta)*((scale-a)/c) + (alpha + beta)*((b+u*9464872)/c)) := by
  have pos : 0 < c := by linarith
  apply PooledColumns.integrate d (1/2) c _ _ (fun j => (error j + u * low j)/c)
  · norm_num
  · norm_num
  · norm_num [alpha,beta]; linarith
  · rw [← mul_div_assoc, div_le_iff₀ pos]
    norm_num [alpha,scale]
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ pos]
    norm_num [alpha,beta,scale]
    linarith
  · exact fun j => div_nonneg (add_nonneg (he j) (mul_nonneg hu (hl j))) pos.le
  · intro j
    refine (price j).trans (le_of_eq ?_)
    rw [mul_add, mul_sub, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
    ring
  · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr pos.le)
    simp only [mul_add, Finset.sum_add_distrib]
    refine add_le_add budget ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left sides hu)
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

end PooledCost.LowCover
