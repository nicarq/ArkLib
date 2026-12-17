import Mathlib

open Finset

namespace PairBudget

theorem excess (x y p t : ℝ) (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hp : p ≤ 1) (hb : x < 1 → (1-x)*(p-t) ≤ y) :
    0 ≤ max 0 (p-t) ∧ max 0 (p-t) ≤ 1 ∧ (1-x)*max 0 (p-t) ≤ y := by
  refine ⟨le_max_left _ _,max_le zero_le_one (by linarith),?_⟩
  rcases le_total p t with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    exact hy
  rw [max_eq_right (sub_nonneg.mpr h)]
  rcases lt_or_ge x 1 with hx|hx
  · exact hb hx
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h)).trans hy

theorem squareCharge (x y p m c : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (1-x)*p ≤ y) :
    c*(2*(1-m)-c)*p ≤ 2*c*y+(x-m)^2 := by
  have e := mul_nonneg (sq_nonneg c) (mul_nonneg hp (sub_nonneg.mpr hp'))
  linarith only [e,sq_nonneg (x-m-c*p),mul_le_mul_of_nonneg_left h hc]

theorem twoColumns {ι : Type*} [Fintype ι] (a : ι → ℝ) (m : ℝ) :
    ((∑ i, a i)-m)^2 =
      (∑ i, ∑ j, a i*a j) - 2*m*(∑ i, a i) + m^2 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem average {ι : Type*} [Fintype ι] (x y p w : ι → ℝ) (m c ε : ℝ)
    (hc : 0 < c) (hroom : c ≤ 1-m)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : ∀ i, (1-x i)*p i ≤ y i)
    (penalty : ∑ i, w i*y i ≤ ε*(1-m-c))
    (variation : ∑ i, w i*(x i-m)^2 ≤ ε*c^2) :
    ∑ i, w i*p i ≤ ε := by
  have H : c*(2*(1-m)-c)*(∑ i, w i*p i) ≤
      2*c*(∑ i, w i*y i) + ∑ i, w i*(x i-m)^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left
      (squareCharge (x i) (y i) (p i) m c hc.le (hp i) (hp' i) (h i)) (hw i)]
  apply le_of_mul_le_mul_left _ (mul_pos hc (show 0 < 2*(1-m)-c by linarith))
  linarith only [H,variation,mul_le_mul_of_nonneg_left penalty hc.le]

theorem restoreTail {ι : Type*} [Fintype ι] (p w : ι → ℝ) (t ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i ≤ 1) (ht : 0 ≤ t)
    (bound : ∑ i, w i*max 0 (p i-t) ≤ ε) :
    ∑ i, w i*p i ≤ ε+t := by
  calc
    _ ≤ ∑ i, (w i*max 0 (p i-t)+w i*t) := by
      refine sum_le_sum fun i _ ↦ ?_
      linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (p i-t)) (hw i)]
    _ ≤ ε+t := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add bound (by simpa using mul_le_mul_of_nonneg_right hw' ht)

theorem sufficient {ι : Type*} [Fintype ι] (x y p w : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/1000000)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i ≤ 1)
    (hy : ∀ i, 0 ≤ y i) (hp : ∀ i, p i ≤ 1)
    (h : ∀ i, x i < 1 → (1-x i)*(p i-t) ≤ y i)
    (mean : (∑ i, w i*x i)+(∑ i, w i*y i)/(9999/1000000) ≤ 39/40)
    (variation : ∑ i, w i*(x i-(∑ j, w j*x j))^2 ≤ (249/100000)^2) :
    ∑ i, w i*p i ≤ 1/100 := by
  let m := ∑ i, w i*x i
  have H := fun i ↦ excess (x i) (y i) (p i) t ht (hy i) (hp i) (h i)
  have hy' : 0 ≤ ∑ i, w i*y i := sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hy i)
  have hm : 1/40 ≤ 1-m := by unfold m; linarith only [mean,hy']
  have mean' : ∑ i, w i*y i ≤ (9999/1000000)*(1-m-1/40) := by
    unfold m
    linarith only [mean]
  have variation' : ∑ i, w i*(x i-m)^2 ≤ 9999/1000000*(1/40)^2 := by
    unfold m
    exact variation.trans (by norm_num)
  have H' := average x y (fun i ↦ max 0 (p i-t)) w m (1/40) (9999/1000000)
    (by norm_num) hm hw (fun i ↦ (H i).1) (fun i ↦ (H i).2.1)
    (fun i ↦ (H i).2.2) mean' variation'
  exact (restoreTail p w t (9999/1000000) hw hw' ht H').trans (by linarith only [ht'])

theorem meanUnits (a b : ℝ) (hb : 0 ≤ b) (h : a+101*b ≤ 496000000000) :
    a/509440000000+(200*b/(199*509440000000))/(9999/1000000) ≤ 39/40 := by
  linarith only [h,hb]

theorem varianceUnits (v : ℝ) (h : v ≤ 1250000000^2) :
    v/509440000000^2 ≤ (249/100000)^2 := by
  linarith only [h]

theorem sufficientUnits {ι : Type*} [Fintype ι] (a b p w : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/1000000)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hp : ∀ i, p i ≤ 1)
    (h : ∀ i, a i < 509440000000 →
      (509440000000-a i)*(p i-t) ≤ 200*b i/199)
    (mean : ∑ i, w i*(a i+101*b i) ≤ 496000000000)
    (variance : ∑ i, w i*(a i-(∑ j, w j*a j))^2 ≤ 1250000000^2) :
    ∑ i, w i*p i ≤ 1/100 := by
  let x := fun i ↦ a i/509440000000
  let y := fun i ↦ 200*b i/(199*509440000000)
  have ex : ∑ i, w i*x i = (∑ i, w i*a i)/509440000000 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ ↦ by unfold x; ring
  have ey : ∑ i, w i*y i = 200*(∑ i, w i*b i)/(199*509440000000) := by
    rw [Finset.mul_sum,Finset.sum_div]
    exact sum_congr rfl fun i _ ↦ by unfold y; ring
  apply sufficient x y p w t ht ht' hw hw'.le _ hp
  · intro i hi
    unfold x at hi
    have h₁ := h i (by linarith only [hi])
    unfold x y
    linarith only [h₁]
  · rw [ex,ey]
    apply meanUnits _ _ (sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hb i))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (sum_congr rfl fun i _ ↦ show w i*a i+101*(w i*b i) = w i*(a i+101*b i) by ring).le.trans mean
  · rw [ex]
    apply le_trans _ (varianceUnits _ variance)
    conv_rhs => rw [Finset.sum_div]
    apply sum_le_sum
    intro i _
    exact le_of_eq (by unfold x; ring)
  · intro i
    exact div_nonneg (mul_nonneg (by norm_num) (hb i)) (by norm_num)

theorem retryTail : (199/200:ℝ)^4096 ≤ 1/1000000 := by
  rw [show 4096 = 64*64 by rfl,pow_mul]
  have h : (199/200:ℝ)^64 ≤ 3/4 := by norm_num
  exact (pow_le_pow_left₀ (by positivity) h 64).trans (by norm_num)

end PairBudget
