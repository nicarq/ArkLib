import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PooledCost.MarginalProducts

variable {m : ℕ}

theorem weight (hm : m ≠ 0) :
    (∑ _i : Fin m, (m : ℝ)⁻¹) = 1 := by
  have hc : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp [hc]

theorem average (hm : m ≠ 0) (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ∑ i, (m : ℝ)⁻¹ * x i ^ m := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin m => (m : ℝ)⁻¹) (fun i => x i ^ m)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg m)) (weight hm)
    (fun i _ => pow_nonneg (hx i) _)
  convert h using 1
  exact Finset.prod_congr rfl fun i _ => (Real.pow_rpow_inv_natCast (hx i) hm).symm

theorem correction (hm : m ≠ 0) (x y b : Fin m → ℝ) (δ : ℝ)
    (hd : 0 ≤ δ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hb : ∀ i, 0 < b i) (h : ∀ i, x i ^ m + δ * y i ^ m ≤ b i ^ m) :
    (∏ i, x i) + δ * (∏ i, y i) ≤ ∏ i, b i := by
  have u := average hm (fun i => x i / b i)
    (fun i => div_nonneg (hx i) (hb i).le)
  have v := average hm (fun i => y i / b i)
    (fun i => div_nonneg (hy i) (hb i).le)
  have a := add_le_add u (mul_le_mul_of_nonneg_left v hd)
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
    ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib] at a
  have hp : 0 < ∏ i, b i := Finset.prod_pos (fun i _ => hb i)
  apply (div_le_one hp).mp
  refine a.trans ((Finset.sum_le_sum ?_).trans (weight hm).le)
  intro i _
  have z := mul_le_mul_of_nonneg_left
    ((div_le_one (pow_pos (hb i) m)).mpr (h i))
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m))
  rw [add_div, mul_one] at z
  rw [div_pow, div_pow]
  convert z using 1
  ring

end PooledCost.MarginalProducts
