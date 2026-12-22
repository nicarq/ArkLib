import Pool.LowCover
import Pool.EightLane
import Pool.MiddleLift

namespace PooledCost.LowAssembly

open LowCover Independent

variable {m n t : ℕ}

theorem selected (w : Raw t) (energy first quotient : Fin t → ℚ) (actual : ℚ)
    (hf : prior * mean w first ≤ firstError)
    (hq : prior * mean w quotient ≤ quotientError)
    (he : ∀ i, energy i ≤ 1024*14336-5977160+5977160*first i+16*(3582+4204+4205)*quotient i)
    (hs : second * actual ≤ mean w energy) :
    actual ≤ 8703292 := by
  have h : mean w energy ≤ mean w (fun i =>
      1024*14336-5977160+5977160*first i+16*(3582+4204+4205)*quotient i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (w.nonneg i)
  rw [mean_add,mean_add,mean_const,mean_scale,mean_scale] at h
  norm_num [prior,second,firstError,quotientError] at hf hq hs
  linarith only [hf,hq,hs,h]

theorem price (d : Reached m n) (low err : Fin m → ℚ) (c a b u h : ℚ)
    (hc : 2*(alpha+beta) ≤ c) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hl : ∀ j, 0 ≤ low j) (he : ∀ j, 0 ≤ err j)
    (line : ∀ j, let p := d.history j
      mean p.raw (pooled p) ≤ c*V p + a + err j + u*low j)
    (budget : ∑ j, d.mass j * err j ≤ b)
    (sides : ∑ j, d.mass j * low j ≤ h) :
    expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta)*((scale-a)/c) + (alpha + beta)*((b+u*h)/c)) := by
  have pos : 0 < c := by norm_num [alpha,beta] at hc; linarith
  apply PooledColumns.integrate d (1/2) c _ _ (fun j => (err j + u * low j)/c)
  · norm_num
  · norm_num
  · linarith only [hc]
  · rw [← mul_div_assoc, div_le_iff₀ pos]
    norm_num [alpha,beta,scale] at hc ⊢
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ pos]
    norm_num [alpha,beta,scale] at hc ⊢
    linarith
  · exact fun j => div_nonneg (add_nonneg (he j) (mul_nonneg hu (hl j))) pos.le
  · intro j
    refine (line j).trans (le_of_eq ?_)
    rw [mul_add, mul_sub, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
    ring
  · simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr pos.le)
    simp only [mul_add, Finset.sum_add_distrib]
    refine add_le_add budget ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left sides hu)
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem charge (d : Reached m n) (low err : Fin m → ℚ) (c a b u : ℚ)
    (hc : 2*(alpha+beta) ≤ c) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hl : ∀ j, 0 ≤ low j) (he : ∀ j, 0 ≤ err j)
    (line : ∀ j, let p := d.history j
      mean p.raw (pooled p) ≤ c*V p + a + err j + u*low j)
    (budget : ∑ j, d.mass j * err j ≤ b)
    (sides : ∑ j, d.mass j * low j ≤ 8703292) :
    expected d ≤ gamma / gap * 5 *
      (scale - (alpha + beta)*((scale-a)/c) + (alpha + beta)*((b+u*8703292)/c)) :=
  price d low err c a b u _ hc ha hu hl he line budget sides

end PooledCost.LowAssembly
