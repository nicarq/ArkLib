import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.RareSignLoss

theorem step (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    max (-(x * y)) 0 ≤ (max (-x) 0 + max (-y) 0) / 2 := by
  apply max_le
  · rcases le_total 0 x with h | h
    · have h₁ := mul_le_mul_of_nonneg_left (le_max_left (-y) 0) h
      have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (le_max_right (-y) 0)
      linarith [le_max_right (-x) 0]
    · have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (neg_nonneg.mpr h)
      linarith [le_max_left (-x) 0, le_max_right (-y) 0]
  · exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num)

theorem half_product {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1/2) (hs : s.Nonempty) :
    |∏ i ∈ s, x i| ≤ 1/2 := by
  classical
  obtain ⟨i,hi⟩ := hs
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hi]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => (hx j).trans (by norm_num)))).trans
    (hx i)

theorem product {ι τ : Type*} (s : Finset ι) (t : Finset τ) (w : τ → ℝ)
    (x : ι → τ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hw : ∀ j, 0 ≤ w j)
    (hx : ∀ i j, |x i j| ≤ 1/2)
    (h : ∀ i, ∑ j ∈ t, w j * max (-(x i j)) 0 ≤ b) :
    ∑ j ∈ t, w j * max (-(∏ i ∈ s, x i j)) 0 ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simpa [hs] using h i
    · simp only [Finset.prod_insert hi]
      calc
        _ ≤ ∑ j ∈ t, (w j * max (-(x i j)) 0 +
            w j * max (-(∏ k ∈ s, x k j)) 0) / 2 := by
          apply Finset.sum_le_sum
          intro j _
          have m := mul_le_mul_of_nonneg_left (step _ _ (hx i j)
            (half_product s (fun k => x k j) (fun k => hx k j) hs)) (hw j)
          linarith
        _ ≤ b := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          linarith [h i]

end PooledCost.RareSignLoss
