import Pool.MaskRestriction
import Pool.TensorMoment

namespace PooledCost.DigitOverlap

open Finset

def ways (i : Fin 31) : ℕ := min (i.val+1) (31-i.val)

theorem total : ∑ i, ways i = 256 := by
  decide

theorem compatibility (a b : Fin 16) :
    (a.val + 15 - b.val) < 31 := by omega

theorem weighted (k l : ℕ) (p : (Fin k → Fin 31) → (Fin l → Fin 31) → ℝ)
    (scale : ℝ)
    (cost : ∀ x y, p x y ≤ scale * ∏ i, ((ways (x i) : ℝ) / 16)) :
    ∑ x, ∑ y, p x y ≤ scale * 16^k * 31^l := by
  have t : ∑ i, ((ways i : ℝ) / 16) = 16 := by
    rw [← sum_div, ← Nat.cast_sum, total]
    norm_num
  have e : ∑ x : Fin k → Fin 31, ∏ i, ((ways (x i) : ℝ) / 16) = 16^k := by
    have h := Fintype.prod_sum (fun (_ : Fin k) (i : Fin 31) => (ways i : ℝ) / 16)
    simpa only [t,prod_const,card_univ,Fintype.card_fin] using h.symm
  calc
    _ ≤ ∑ x : Fin k → Fin 31, ∑ _ : Fin l → Fin 31,
        scale * ∏ i, ((ways (x i) : ℝ) / 16) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => cost x y
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat, ← mul_sum,e]
      ring

theorem second (h d r u n : ℕ) (first : r ≤ h) (need : h < u)
    (gap : 8*(u-r-1)+d+r < 8*n) : 8*(u-h-1)+d+h < 8*n := by omega

theorem margin (p m r d j : ℕ) (rate : r ≤ d)
    (width : m ≤ p)
    (gap : 4955*p + 69000 ≤ 31999*r + 954*(p-8*(2047-(j-r)))) :
    4955*m + 69000 ≤ 31999*d + 954*(m-8*(2047-(j-d))) := by omega

end PooledCost.DigitOverlap
