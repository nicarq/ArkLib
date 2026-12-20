import Mathlib

open Finset Real

namespace AkitaSharedTail

theorem productCap {ι : Type*} [Fintype ι] (x : ι → ℝ) (c g : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : 0 < c) (hg : 1 + g ≤ ∏ i, (1 + x i)) :
    min 1 (c*g) ≤ (1+c) * ∑ i, x i := by
  let s := ∑ i, x i
  have hs : 0 ≤ s := sum_nonneg (fun i _ => hx i)
  by_cases h : 1 ≤ (1+c)*s
  · exact (min_le_left _ _).trans h
  have small : (1+c)*s < 1 := lt_of_not_ge h
  have pos : 0 < 1-s := by nlinarith
  have prod : 1 + g ≤ exp s := by
    unfold s
    rw [exp_sum]
    exact hg.trans (prod_le_prod₀ (fun i _ => by linarith [hx i])
      (fun i _ => by linarith [add_one_le_exp (x i)]))
  have cmp : (1-s)*(1+g) ≤ 1 := calc
    _ ≤ (1-s)*exp s := mul_le_mul_of_nonneg_left prod pos.le
    _ ≤ exp (-s)*exp s :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-s)]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  apply (min_le_right _ _).trans
  apply le_of_mul_le_mul_left _ pos
  change (1-s)*(c*g) ≤ (1-s)*((1+c)*s)
  nlinarith only [mul_le_mul_of_nonneg_right cmp hc.le,
    mul_le_mul_of_nonneg_right small.le hs]

theorem clippedComparison {ι : Type*} [Fintype ι] (x : ι → ℝ) (m l g e base : ℝ)
    (hm : 0 < m) (hl : 0 < l) (hx : ∀ i, 0 ≤ x i)
    (hg : 1 + g ≤ ∏ i, (1 + x i)) (cap : e - base ≤ m)
    (error : e - base ≤ l*g) :
    e ≤ base + (m+l)*(∑ i, x i) := by
  have h := productCap x (l/m) g hx (by positivity) hg
  have h1 : (e-base)/m ≤ min 1 (l/m*g) := by
    apply le_min
    · exact (div_le_one hm).mpr cap
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right error hm.le
  have h2 := (div_le_iff₀ hm).mp (h1.trans h)
  rw [mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hm.ne'] at h2
  linarith only [h2]

theorem expUpper (x : ℝ) (n : ℕ) (hn : 0 < n) (hx : x < n) :
    exp x ≤ (1 - x / n)⁻¹ ^ n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 1 - x / n := by linarith [(div_lt_one h).mpr hx]
  have hstep : exp (x/n) ≤ (1-x/n)⁻¹ := by
    rw [le_inv_comm₀ (exp_pos _) hpos, ← exp_neg]
    linarith [add_one_le_exp (-(x/n))]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hstep n)
  rw [← exp_nat_mul, mul_div_cancel₀ _ h.ne']

theorem supportingLine (y k a b p r : ℝ) (hr : 0 < r) (gap : a < k)
    (line : (k-a)*y ≤ b) (price : a + b / r ≤ p) :
    y ≤ r*(p-a)/(k-a) := by
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  linarith only [line, (div_le_iff₀ hr).mp (show b/r ≤ p-a by linarith)]

theorem shiftIntercept (k a a' p : ℝ) (gap : a < k) (gap' : a' < k)
    (direction : 0 ≤ (p-k)*(a'-a)) :
    (p-a)/(k-a) ≤ (p-a')/(k-a') := by
  rw [div_le_div_iff₀ (sub_pos.mpr gap) (sub_pos.mpr gap')]
  linarith only [direction]

theorem shiftedFloor (s x : ℝ) (hs : 0 < s) :
    max 0 (4*s+x) ≤ 4*s+x+s/4*exp (-16-4*x/s) := by
  apply max_le
  · have step := mul_le_mul_of_nonneg_left (add_one_le_exp (-16-4*x/s)) hs.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hs.ne'] at step
    linarith
  · exact le_add_of_nonneg_right (by positivity)

theorem payResidual {ι : Type*} [Fintype ι] (s x : ι → ℝ) (charge residual : ℝ)
    (h : charge ≤ residual + ∑ i, x i) :
    charge ≤ max 0 (residual - 4*(∑ i, s i)) + ∑ i, max 0 (4*s i+x i) := by
  have w : ∑ i, (4*s i+x i) ≤ ∑ i, max 0 (4*s i+x i) :=
    sum_le_sum (fun _ _ => le_max_right _ _)
  rw [sum_add_distrib, ← mul_sum] at w
  linarith only [w, h, le_max_right (0 : ℝ) (residual - 4*(∑ i, s i))]

theorem tangent (s x θ h : ℝ) (hs : 0 < s) :
    s + θ*x - θ*h*s ≤ s * exp (θ*x/s-θ*h) := by
  have lin := mul_le_mul_of_nonneg_left (add_one_le_exp (θ*x/s-θ*h)) hs.le
  rw [mul_add, mul_sub, mul_div_cancel₀ _ hs.ne'] at lin
  linarith

theorem tail {ι : Type*} [Fintype ι] (s x : ι → ℝ) (θ d : ℝ)
    (hs : ∀ i, 0 < s i) (ht : 0 ≤ θ) (pos : 0 < ∑ i, s i)
    (high : d ≤ ∑ i, x i) :
    (∑ i, s i) ≤ ∑ i, s i * exp (θ*x i/s i-θ*(d/(∑ i, s i))) := by
  let h := d/(∑ i, s i)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => tangent (s i) (x i) θ h (hs i)))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, mul_assoc θ h]
  unfold h
  rw [div_mul_cancel₀ _ pos.ne']
  linarith only [mul_le_mul_of_nonneg_left high ht]

theorem frequency {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (mass : Ω → ℝ) (s fee : ι → ℝ) (x : Ω → ι → ℝ) (b : Ω → ℝ) (r θ d : ℝ)
    (hm : ∀ ω, 0 ≤ mass ω) (hs : ∀ i, 0 < s i) (ht : 0 ≤ θ)
    (pos : 0 < ∑ i, s i)
    (budget : ∀ i, ∑ ω, mass ω * (s i * exp (θ*x ω i/s i-θ*(d/(∑ j, s j)))) ≤ fee i) :
    (∑ ω, if r ≤ b ω ∧ b ω - ∑ i, x ω i < r-d then mass ω else 0) ≤
      (∑ i, fee i) / (∑ i, s i) := by
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => budget i))
  rw [sum_comm]
  apply sum_le_sum
  intro ω _
  rw [← mul_sum]
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (tail s (x ω) θ d hs ht pos (by linarith [h.1, h.2])) (hm ω)
  · rw [zero_mul]
    exact mul_nonneg (hm ω) (sum_nonneg (fun i _ => mul_nonneg (hs i).le (exp_pos _).le))

theorem allocated {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (mass : Ω → ℝ) (s a : ι → ℝ) (x : Ω → ι → ℝ) (risk : ℝ)
    (hm : ∀ ω, 0 ≤ mass ω) (hs : ∀ i, 0 < s i) (pos : 0 < ∑ i, s i)
    (budget : ∀ i, ∑ ω, mass ω * exp ((x ω i-a i)/s i) ≤ risk) :
    (∑ ω, if (∑ i, a i) < ∑ i, x ω i then mass ω else 0) ≤ risk := by
  apply le_of_mul_le_mul_right _ pos
  rw [sum_mul, mul_sum]
  have group (i : ι) :
      ∑ ω, mass ω * (s i * exp ((x ω i-a i)/s i)) ≤ risk * s i := by
    have h := mul_le_mul_of_nonneg_right (budget i) (hs i).le
    rw [sum_mul] at h
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => group i))
  rw [sum_comm]
  apply sum_le_sum
  intro ω _
  rw [← mul_sum]
  split
  · rename_i exceeded
    have h := tail s (fun i => x ω i-a i) 1 0 hs (by norm_num) pos
      (by rw [sum_sub_distrib]; exact sub_nonneg.mpr exceeded.le)
    simp only [one_mul, zero_div, sub_zero] at h
    exact mul_le_mul_of_nonneg_left h (hm ω)
  · rw [zero_mul]
    exact mul_nonneg (hm ω) (sum_nonneg (fun i _ => mul_nonneg (hs i).le (exp_pos _).le))

theorem integrate {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (mass : Ω → ℝ) (s fee : ι → ℝ) (x : Ω → ι → ℝ) (b w : Ω → ℝ)
    (hm : ∀ ω, 0 ≤ mass ω) (hw : ∀ ω, b ω ≤ w ω + ∑ i, x ω i)
    (budget : ∀ i, ∑ ω, mass ω * max 0 (4*s i + x ω i) ≤ fee i) :
    ∑ ω, mass ω * b ω ≤ (∑ i, fee i) +
      ∑ ω, mass ω * max 0 (w ω - 4*(∑ i, s i)) := by
  have point := sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (payResidual s (x ω) (b ω) (w ω) (hw ω)) (hm ω)
  simp_rw [mul_add, mul_sum, ← mul_sum univ s 4] at point
  rw [sum_add_distrib, add_comm, sum_comm] at point
  exact point.trans (add_le_add_left (sum_le_sum (fun i _ => budget i)) _)

theorem twoScores (b r d u x y : ℝ) (reject : r ≤ b)
    (cheap : b - x - y < r - d - u) : d ≤ x ∨ u ≤ y := by
  by_contra! low
  linarith [low.1, low.2]

theorem terminal (energy norm bits : ℕ) (he : energy ≤ 1135350370)
    (hcs : norm^2 ≤ 16384*energy) (wire : bits ≤ 16384*9+(2*norm)/256) :
    bits ≤ 181150 := by
  have h : norm < 4312955 := by
    by_contra! h
    have hl := Nat.pow_le_pow_left h 2
    omega
  omega

end AkitaSharedTail
