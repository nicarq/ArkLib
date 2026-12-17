import SignEnergy

open Finset Real

namespace SignEnergy

private theorem edge (z h : ℤ) (p : 1 ≤ h) (lo : 256*h-136 ≤ z) :
    126976*h^2 ≤ 3*z^2+83776 := by
  have nonneg : 0 ≤ (h-1)*(h-2) := by
    by_cases hi : h ≥ 2
    · exact mul_nonneg (by omega) (by omega)
    have e : h = 1 := by omega
    rw [e]
    norm_num
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ z+(256*h-136) by omega)]

theorem highDigit (x y h z : ℤ) (lx : -8 ≤ x) (ux : x ≤ 7)
    (ly : -8 ≤ y) (uy : y ≤ 7) (packing : z = x + 16*y + 256*h) :
    126976*h^2 ≤ 3*z^2+83776 := by
  by_cases p : 1 ≤ h
  · exact edge z h p (by omega)
  by_cases n : 1 ≤ -h
  · simpa using edge (-z) (-h) n (by omega)
  have e : h = 0 := by omega
  rw [e]
  nlinarith [sq_nonneg z]

theorem adjacentDigit (x y h z : ℤ) (lx : -8 ≤ x) (ux : x ≤ 7)
    (packing : z = x + 16*y + 256*h) :
    2621440*h^2 ≤ 55*z^2+49152*y^2 := by
  have lower : (248*h)^2 ≤ (z-16*y)^2 := by
    by_cases p : 1 ≤ h
    · exact pow_le_pow_left₀ (by omega) (by omega) 2
    by_cases n : h ≤ -1
    · rw [← neg_sq (248*h), ← neg_sq (z-16*y)]
      exact pow_le_pow_left₀ (by omega) (by omega) 2
    have e : h = 0 := by omega
    rw [e, mul_zero]
    nlinarith [sq_nonneg (z-16*y)]
  nlinarith only [lower, sq_nonneg (37*z+2048*y), sq_nonneg y, sq_nonneg h]

theorem aggregatePair {ι : Type*} [Fintype ι] (w z x y h : ι → ℤ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 448)
    (lx : ∀ i, -8 ≤ x i) (ux : ∀ i, x i ≤ 7)
    (ly : ∀ i, -8 ≤ y i) (uy : ∀ i, y i ≤ 7)
    (packing : ∀ i, z i = x i + 16*y i + 256*h i) :
    126976 * ∑ i, w i * (h i)^2 ≤ 3 * ∑ i, w i * (z i)^2 + 37531648 ∧
    2621440 * ∑ i, w i * (h i)^2 ≤
      55 * ∑ i, w i * (z i)^2 + 49152 * ∑ i, w i * (y i)^2 := by
  constructor
  · rw [show (37531648 : ℤ) = 83776 * ∑ i, w i by rw [mass]; norm_num]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left
      (highDigit _ _ _ _ (lx i) (ux i) (ly i) (uy i) (packing i)) (hw i)]
  · simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left
      (adjacentDigit _ _ _ _ (lx i) (ux i) (packing i)) (hw i)]

theorem pairCharge (Q H M : ℤ) (small : Q ≤ 29760000)
    (a : 126976*H ≤ 3*Q+37531648) (b : 2621440*H ≤ 55*Q+49152*M) :
    H ≤ 998 ∧ 160*H ≤ 100000+3*M := by omega

theorem pairUnion {ι : Type*} [Fintype ι] (cost : ι → ℝ)
    (n : Fintype.card ι = 512) (each : ∀ i, cost i ≤ exp (-26)) :
    ∑ i, cost i ≤ 512 * exp (-26) := by
  refine le_trans (sum_le_sum (s := univ) (fun i _ => each i)) ?_
  simp [n]

theorem firstPassing (p : ℕ → ℝ) (init : p 0 ≤ 0)
    (step : ∀ n, p (n+1) ≤ 512 * exp (-26) + (5/1000) * p n) (n : ℕ) :
    p n ≤ (1000/995) * 512 * exp (-26) := by
  induction n with
  | zero => exact init.trans (by positivity)
  | succ n ih => linarith [step n]

theorem finalCost :
    (896324:ℝ) / 10^12 + (1000/995) * 512 * exp (-26) ≤ 898953 / 10^12 ∧
      (898953:ℝ) / 10^12 < (2:ℝ)⁻¹ ^ 20 := by
  have lb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 26
  have eq : exp 26 = exp 1 ^ 26 := by simp
  rw [exp_neg, eq]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.7182818283 ^ 26) lb
  rw [one_div, one_div] at hi
  constructor
  · linarith
  · norm_num

theorem positiveScore (p q s : ℝ) (h : p ≤ q) :
    max 0 (s + p)^2 ≤ max 0 (s + q)^2 :=
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (add_le_add_right h s)) _

end SignEnergy
