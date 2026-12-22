import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.SignedBlockProduct

theorem pair (x u y z α e f : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u)
    (hy : y ≤ 1) (hz : z ≤ 1)
    (hα : 0 ≤ α) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hxy : (1 + α) * x - α - e ≤ y)
    (huz : (1 + α) * u - α - f ≤ z) :
    (1 + α) * (x * u) - α - (e + f) ≤ y * z := by
  rcases le_total 0 z with hz' | hz'
  · have h₁ := mul_le_mul_of_nonneg_right hxy hz'
    have h₂ := mul_le_mul_of_nonneg_left huz hx
    have h₃ := mul_le_mul_of_nonneg_left hz (add_nonneg
      (mul_nonneg hα (sub_nonneg.mpr hx')) he)
    have h₄ := mul_le_mul_of_nonneg_right hx' hf
    linarith
  · have h₁ := mul_le_mul_of_nonpos_right hy hz'
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hu hx')
      (add_nonneg zero_le_one hα)
    linarith

theorem lower {ι : Type*} (s : Finset ι) (x y e : ι → ℝ) (α : ℝ)
    (hα : 0 ≤ α) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) (he : ∀ i, 0 ≤ e i)
    (hxy : ∀ i, (1 + α) * x i - α - e i ≤ y i) :
    (1 + α) * (∏ i ∈ s, x i) - α - (∑ i ∈ s, e i) ≤ ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    apply pair _ _ _ _ _ _ _ (hx i) (hx' i)
      (Finset.prod_nonneg (fun j _ => hx j)) ((le_abs_self _).trans (hy i)) _
      hα (he i) (Finset.sum_nonneg (fun j _ => he j)) (hxy i) ih
    apply (le_abs_self _).trans
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun j _ => abs_nonneg (y j)) (fun j _ => hy j)

theorem pair_upper (x u y z α e f : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : u ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hxy : y ≤ (1 - α) * x + α + e)
    (huz : z ≤ (1 - α) * u + α + f) :
    y * z ≤ (1 - α) * (x * u) + α + (e + f) := by
  have h₁ := mul_le_mul_of_nonneg_right hxy hz
  have h₂ := mul_le_mul_of_nonneg_left huz (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hα') hx) hα)
  have h₃ := mul_le_mul_of_nonneg_left hz' he
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hα')) hf
  have h₅ := mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hα'))
    (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hu))
  linarith

theorem upper {ι : Type*} (s : Finset ι) (x y e : ι → ℝ) (α : ℝ)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (hy : ∀ i, |y i| ≤ 1) (he : ∀ i, 0 ≤ e i)
    (hxy : ∀ i, |y i| ≤ (1 - α) * x i + α + e i) :
    |∏ i ∈ s, y i| ≤ (1 - α) * (∏ i ∈ s, x i) + α + (∑ i ∈ s, e i) := by
  classical
  rw [Finset.abs_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact pair_upper _ _ _ _ _ _ _ (hx i) (hx' i)
      (Finset.prod_le_one₀ (fun j _ => hx j) (fun j _ => hx' j))
      (Finset.prod_nonneg (fun j _ => abs_nonneg (y j)))
      (Finset.prod_le_one₀ (fun j _ => abs_nonneg (y j)) (fun j _ => hy j))
      hα hα' (he i) (Finset.sum_nonneg (fun j _ => he j)) (hxy i) ih

end PooledCost.SignedBlockProduct
