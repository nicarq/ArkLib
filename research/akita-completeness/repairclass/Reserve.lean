import Mathlib

open Finset Set

namespace AkitaReserve

noncomputable def poly (x : ℝ) : ℝ :=
  x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + 5 * x ^ 6

theorem convex : ConvexOn ℝ univ poly := by
  have d : deriv poly = fun x => 1 + 2 * x + 3 * x ^ 2 + 4 * x ^ 3 + 5 * x ^ 4 + 30 * x ^ 5 := by
    funext x
    have h := hasDerivAt_id' x
    have hf := ((((h.add (h.pow 2)).add (h.pow 3)).add (h.pow 4)).add
      (h.pow 5)).add ((h.pow 6).const_mul 5)
    refine hf.deriv.trans ?_
    norm_num
    ring
  apply convexOn_of_deriv2_nonneg' (convex_univ)
  · unfold poly
    fun_prop
  · rw [d]
    fun_prop
  intro x _
  change 0 ≤ deriv (deriv poly) x
  rw [d]
  have h := hasDerivAt_id' x
  have hf := (((((hasDerivAt_const x (1 : ℝ)).add (h.const_mul 2)).add
    ((h.pow 2).const_mul 3)).add ((h.pow 3).const_mul 4)).add
    ((h.pow 4).const_mul 5)).add ((h.pow 5).const_mul 30)
  refine le_of_le_of_eq ?_ hf.deriv.symm
  have h₁ : 0 ≤ 2 + 6*x + 6*x^2 := by nlinarith [sq_nonneg (2*x+1)]
  have h₂ : 0 ≤ 6 + 20*x + 150*x^2 := by nlinarith [sq_nonneg (10*x+1), sq_nonneg x]
  norm_num
  nlinarith only [h₁, mul_nonneg (sq_nonneg x) h₂]

theorem upper {x y : ℝ} (guard : x ≤ 4/5) (bound : x ≤ y) :
    x / (1-x) ≤ poly y := by
  have dx : 0 < 1-x := by linarith
  by_cases h : y ≤ 4/5
  · have dy : 0 < 1-y := by linarith
    calc
      _ ≤ y / (1-y) := by rw [div_le_div_iff₀ dx dy]; nlinarith
      _ ≤ poly y := by
        rw [div_le_iff₀ dy]
        unfold poly
        nlinarith only [mul_nonneg (show 0 ≤ 4 - 5*y by linarith) (show 0 ≤ y^6 by positivity)]
  · have hy : 4/5 ≤ y := by linarith
    calc
      _ ≤ 4 := by rw [div_le_iff₀ dx]; linarith
      _ = poly (4/5) := by norm_num [poly]
      _ ≤ poly y := by unfold poly; gcongr

theorem nonnegative {p c : ℝ} (hc : 0 ≤ c) (hp : c ≤ 2*p) (y : ℝ) :
    0 ≤ p + c * poly y := by
  by_cases h : -1 ≤ y
  · have hy := upper (x := -1) (by norm_num) h
    norm_num at hy
    nlinarith
  · have hy : 0 ≤ y * (1+y) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hz : 0 ≤ y * (1+5*y) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hf : 0 ≤ poly y := by
      unfold poly
      nlinarith only [hy, mul_nonneg (sq_nonneg y) hy, mul_nonneg (sq_nonneg (y^2)) hz]
    exact add_nonneg (by linarith) (mul_nonneg hc hf)

theorem grouped {ι : Type*} (s : Finset ι) (w v : ι → ℝ) {p c x : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (hc : 0 ≤ c) (guard : x ≤ 4/5) (h : x ≤ ∑ i ∈ s, w i * v i) :
    p + c * (x / (1-x)) ≤ ∑ i ∈ s, w i * (p + c * poly (v i)) := by
  have mean := convex.map_sum_le (p := v) hw total (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at mean
  have step := mul_le_mul_of_nonneg_left ((upper guard h).trans mean) hc
  calc
    _ ≤ p + c * ∑ i ∈ s, w i * poly (v i) := add_le_add le_rfl step
    _ = (∑ i ∈ s, w i) * p + c * ∑ i ∈ s, w i * poly (v i) := by rw [total, one_mul]
    _ = _ := by rw [sum_mul, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intros; ring

end AkitaReserve
