import Marginal

open Finset

namespace GroupCoupling

variable {I Ω S : Type*} [Fintype I] [Fintype Ω] [Fintype S]

theorem mismatch (p q : S → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    1 - (∑ i, min (p i) (q i)) = (∑ i, |p i - q i|)/2 := by
  have e : ∑ i, |p i - q i| = ∑ i, (p i+q i-2*min (p i) (q i)) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rcases le_total (p i) (q i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,hp,hq]
  ring

theorem residualRows (a b : S → ℝ) (t : ℝ) (ht : 0 < t)
    (hb : ∑ j, b j = t) (i : S) : (∑ j, a i*b j/t) = a i := by
  rw [← sum_div,← mul_sum,hb,mul_div_cancel_right₀ _ ht.ne']

theorem disjoint (p q : ℝ) : (p-min p q)*(q-min p q) = 0 := by
  rcases le_total p q with h|h
  · rw [min_eq_left h, sub_self,zero_mul]
  · rw [min_eq_right h,sub_self,mul_zero]

theorem lift (w p q : Ω → ℝ) (cost : I → Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i) (hc : ∀ j i, 0 ≤ cost j i)
    (agreement : ∀ i, (∀ j, cost j i = 0) → p i = q i)
    (gap : ∀ j i, cost j i ≠ 0 → 1 ≤ cost j i) :
    (∑ i, w i*p i) ≤ (∑ i, w i*q i) + ∑ j, ∑ i, w i*cost j i := by
  rw [show (∑ j, ∑ i, w i*cost j i) = ∑ i, ∑ j, w i*cost j i from sum_comm,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_sum,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  by_cases h : ∀ j, cost j i = 0
  · simp [agreement i h,h]
  · push Not at h
    obtain ⟨j,h⟩ := h
    have big := (gap j i h).trans
      (single_le_sum (f := fun k ↦ cost k i) (fun k _ ↦ hc k i) (mem_univ j))
    exact (hp i).trans (big.trans (le_add_of_nonneg_left (hq i)))

theorem truncate (p x y : ℝ) (same : Prop) [Decidable same]
    (hy : 0 ≤ y) (ok : same → (1-x)*p ≤ y) :
    (1-x)*(if same then p else 0) ≤ y := by
  by_cases h : same
  · simpa [h] using ok h
  · simpa [h] using hy

theorem remaining :
    Marginal.bound (93/10000) (5/1000) (65/100000) (15/100) (2/10) (3/10)
    + 1/1000000 + 80/1000000 ≤ 1/100 := by
  norm_num [Marginal.bound]

theorem saved : (9047:ℝ)/1000000 + 953/1000000 = 1/100 := by norm_num

end GroupCoupling
