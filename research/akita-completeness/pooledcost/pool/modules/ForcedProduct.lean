import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.ForcedProduct

theorem absorb {ι : Type*} (s : Finset ι) (v : ι → ℝ) (x : ℝ) (k : ℕ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hu : ∀ i ∈ s, v i ≤ 1)
    (hx : 0 < x) (hk : (k : ℝ) ≤ x) :
    (x + ∑ i ∈ s, (1 - v i))^k * ∏ i ∈ s, v i ≤ x^k := by
  let z := ∑ i ∈ s, (1 - v i)
  have hz : 0 ≤ z := Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hu i hi))
  have hp : ∏ i ∈ s, v i ≤ Real.exp (-z) := by
    calc
      _ ≤ ∏ i ∈ s, Real.exp (v i - 1) := by
        classical
        suffices ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ v i) →
            ∏ i ∈ t, v i ≤ ∏ i ∈ t, Real.exp (v i - 1) from this s hv
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          intro h
          have hn : ∀ i ∈ t, 0 ≤ v i := fun i hi => h i (Finset.mem_insert_of_mem hi)
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (v a - 1)])
            (ih hn) (Finset.prod_nonneg hn) (Real.exp_pos _).le
      _ = _ := by simp only [← Real.exp_sum, z, ← Finset.sum_neg_distrib, neg_sub]
  have hn : x + z ≤ x * Real.exp (z / x) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z / x)) hx.le
    rw [mul_add, mul_div_cancel₀ _ hx.ne'] at h
    linarith
  have hb : (k : ℝ) * (z / x) - z ≤ 0 := by
    apply sub_nonpos.mpr
    rw [← mul_div_assoc, div_le_iff₀ hx, mul_comm z x]
    exact mul_le_mul_of_nonneg_right hk hz
  calc
    _ ≤ (x * Real.exp (z / x))^k * Real.exp (-z) :=
      mul_le_mul (pow_le_pow_left₀ (add_nonneg hx.le hz) hn k) hp (Finset.prod_nonneg hv)
        (pow_nonneg (mul_nonneg hx.le (Real.exp_pos _).le) k)
    _ = x^k * Real.exp ((k : ℝ) * (z / x) - z) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ x^k := mul_le_of_le_one_right (pow_nonneg hx.le k) (Real.exp_le_one_iff.mpr hb)

end PooledCost.ForcedProduct
