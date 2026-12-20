import HalfRows

open Finset

namespace AkitaCollective

noncomputable def cost (p c x : ℝ) : ℝ :=
  p + c*(x + 4/3*x^2) + 5/4*x^8

theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (n : ℕ) :
    y^n + n*y^(n-1)*(x-y) ≤ x^n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := one_add_mul_le_pow (show -2 ≤ x/y-1 by linarith [div_nonneg hx hy.le]) (n+1)
    rw [show 1+(x/y-1) = x/y by ring, div_pow] at h
    simp only [Nat.add_sub_cancel, pow_succ] at h ⊢
    field_simp at h
    linarith only [h]

theorem reserve (c x : ℝ) (hc : 0 ≤ c) (cap : c ≤ 13/2000) (hx : x ≤ 4/5) :
    c*(4*x-1)/3 ≤ 5/4*(1-x)*x^6 := by
  rcases le_total x (1/4) with lo|lo
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)) (by norm_num))
      (mul_nonneg (by linarith) (by positivity))
  have ht := mul_le_mul_of_nonneg_right cap (show 0 ≤ 4*x-1 by linarith)
  have x0 : 0 ≤ x := by linarith
  have x6 : 0 ≤ x^6 := by positivity
  rcases le_total x (9/20) with mid|mid
  · linarith only [ht, tangent x (3/10) x0 (by norm_num) 6, lo,
      mul_le_mul_of_nonneg_right mid x6]
  · linarith only [ht, tangent x (9/20) x0 (by norm_num) 6, mid,
      mul_le_mul_of_nonneg_right hx x6]

theorem tail (x c : ℝ) (hx : 4/5 ≤ x) (hc : c ≤ 13/2000) :
    (1+c)*x-4/5 ≤ x^8/4 := by
  have x0 : 0 ≤ x := by linarith
  linarith only [tangent x (907/1000) x0 (by norm_num) 8,
    mul_le_mul_of_nonneg_right hc x0,hx]

theorem nonneg (p c x : ℝ) (hc : 0 ≤ c) (hp : c/5 ≤ p) : 0 ≤ cost p c x := by
  unfold cost
  linarith only [hp,hc,mul_nonneg hc (sq_nonneg (x+3/8)),show 0 ≤ x^8 by positivity]

theorem reciprocal (p c x y u : ℝ) (hc : 0 ≤ c) (cap : c ≤ 13/2000)
    (hp : c/5 ≤ p) (hy : y ≤ 1) (hu : 0 ≤ u)
    (price : (1-x)*(y-p) ≤ c*x+u) :
    y ≤ cost p c x + 5*u := by
  unfold cost
  rcases le_total x (4/5) with small|big
  · apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
    linarith only [price, mul_le_mul_of_nonneg_right (reserve c x hc cap small) (sq_nonneg x),
      mul_le_mul_of_nonneg_right small hu]
  · have x0 : 0 ≤ x := by linarith
    have room : y-p ≤ 1 := by linarith
    linarith only [price,tail x c big cap,
      mul_le_mul_of_nonneg_left room (sub_nonneg.mpr big),
      mul_nonneg hc (show 0 ≤ x+4/3*x^2 by positivity)]

theorem average {ι : Type*} [Fintype ι] (p c : ℝ) (w x : ι → ℝ)
    (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    cost p c (∑ i, w i*x i) ≤ ∑ i, w i*cost p c (x i) := by
  have h (n : ℕ) (hn : Even n) :=
    Real.pow_arith_mean_le_arith_mean_pow_of_even univ w x (fun i _ => hw i) hs hn
  calc
    _ ≤ p+c*((∑ i, w i*x i)+4/3*(∑ i, w i*(x i)^2))+5/4*(∑ i, w i*(x i)^8) := by
      unfold cost
      linarith only [mul_le_mul_of_nonneg_left (h 2 (by decide)) hc,h 8 (by decide)]
    _ = _ := by
      conv_lhs => lhs; lhs; rw [← one_mul p, ← hs]
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by unfold cost; ring)

theorem collective {ι : Type*} [Fintype ι] (k a b m w y u : ℝ) (weight z : ι → ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hu : 0 ≤ u)
    (gap : 0 < k-a*m) (hc : 0 ≤ b*k/(a*(k-a*m)))
    (cap : b*k/(a*(k-a*m)) ≤ 13/2000)
    (base : b*k/(a*(k-a*m))/5 ≤ b*m/(k-a*m))
    (hw : ∀ i, 0 < weight i) (hs : ∑ i, weight i = 1)
    (costs : w ≤ m + ∑ i, z i) (line : (k-a*w)*y ≤ b*w+u) :
    y ≤ (∑ i, weight i * cost (b*m/(k-a*m)) (b*k/(a*(k-a*m)))
      (a*z i/(k-a*m)/weight i)) + 5*(u/(k-a*m)) := by
  have h := reciprocal _ _ _ _ _ hc cap base hy1 (div_nonneg hu gap.le)
    (AkitaHalfRows.normalizeMark k a b m _ w y u ha hb hy gap costs line)
  have eq : a*(∑ i, z i)/(k-a*m) = ∑ i, weight i*(a*z i/(k-a*m)/weight i) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    have := hw i
    field_simp
  rw [eq] at h
  exact h.trans (add_le_add_left (average _ _ weight (fun i => a*z i/(k-a*m)/weight i)
    hc (fun i => (hw i).le) hs) _)

theorem capEach {ι : Type*} [Fintype ι] (y u : ℝ) (term : ι → ℝ)
    (hu : 0 ≤ u) (hy : y ≤ 1) (ht : ∀ i, 0 ≤ term i) (h : y ≤ (∑ i, term i)+u) :
    y ≤ (∑ i, min 1 (term i))+u := by
  by_cases existsBig : ∃ i, 1 ≤ term i
  · obtain ⟨i,hi⟩ := existsBig
    have step := single_le_sum (s := univ) (f := fun i => min 1 (term i))
      (fun j _ => le_min zero_le_one (ht j)) (mem_univ i)
    rw [min_eq_left hi] at step
    linarith
  · push Not at existsBig
    simpa only [fun i => min_eq_right (existsBig i).le] using h

end AkitaCollective
