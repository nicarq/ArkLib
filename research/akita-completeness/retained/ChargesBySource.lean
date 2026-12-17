import Charges

open Finset AkitaColumns AkitaExterior

namespace Retained

theorem oneGroup (n : ℕ) (d : Fin n → ℝ) (b a s : ℝ) (hb : 0 < b) (hs : 0 ≤ s) :
    s * ∑ i, d i - (n:ℝ) * ((s-a)^2 / (4*b)) ≤ ∑ i, penalty b (a/(2*b)) (d i) := by
  have h := sum_le_sum (s := univ) fun i _ => tangentCost b a s (d i) hb hs
  simpa only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] using h

theorem splitColumn (m : ℕ) (x : Fin 2 → ℝ) (z : Fin m → ℝ)
    (b u a beta l s cap y r cost fixed : ℝ)
    (hb : 0 < b) (hu : 0 < u) (hbeta : 0 < beta) (hs : 0 ≤ s) (hl : s ≤ l)
    (hc : (∑ i, x i) + ∑ i, z i ≤ cap)
    (hr : r ≤ y + (∑ i, x i) + ∑ i, z i)
    (price : cost ≤ fixed + l*r - (l-s)*cap -
      2*((s-a)^2/(4*b)) - (m:ℝ)*((s-a)^2/(4*u)) - l^2/(4*beta)) :
    cost ≤ fixed + beta*y^2 + (∑ i, penalty b (a/(2*b)) (x i)) +
      ∑ i, penalty u (a/(2*u)) (z i) := by
  have h1 := mul_le_mul_of_nonneg_left hr (hs.trans hl)
  have h2 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hl)
  have low := oneGroup 2 x b a s hb hs
  norm_num only [Nat.cast_ofNat] at low
  linarith only [price, h1, h2, low, oneGroup m z u a s hu hs, retainedCost beta l y hbeta]

theorem positiveCharge (x d p k : ℝ) (h : x ≤ p+d) (hk : 0 < k) :
    (max 0 x)^2 ≤ (1+k)*(max 0 p)^2 + (1+1/k)*d^2 := by
  have bound : max 0 x ≤ max 0 p + |d| := by
    apply max_le (add_nonneg (le_max_left _ _) (abs_nonneg _))
    linarith [le_max_right 0 p, le_abs_self d]
  refine le_trans (pow_le_pow_left₀ (le_max_left _ _) bound 2) ?_
  field_simp
  nlinarith [sq_nonneg (k*max 0 p-|d|), congrArg (fun t : ℝ => k*t) (sq_abs d)]

theorem openingPlan {ι : Type*} [Fintype ι] (x d p : ι → ℝ)
    (k bound outside : ℝ) (hk : 0 < k) (hbig : 5 ≤ 2*(1+k))
    (ho : 0 ≤ outside) (h : ∀ i, x i ≤ p i + d i)
    (test : 5*(∑ i, (max 0 (p i))^2) + 2*outside ≤ bound)
    (noise : ∑ i, (d i)^2 ≤ 441000000) :
    (∑ i, (max 0 (x i))^2) + outside ≤
      (1+k)*bound/5 + (1+1/k)*441000000 := by
  have w := sum_le_sum (s := univ) fun i _ => positiveCharge _ _ _ k (h i) hk
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at w
  have v := mul_le_mul_of_nonneg_left test (show 0 ≤ 1+k by positivity)
  have n := mul_le_mul_of_nonneg_left noise (show 0 ≤ 1+1/k by positivity)
  linarith only [w,v,n,mul_le_mul_of_nonneg_right hbig ho]

theorem removeFactors {ι : Type*} (s t : Finset ι) (sub : s ⊆ t) (v : ι → NNReal)
    (h : ∀ i ∈ t, 1 ≤ v i) : ∏ i ∈ s, v i ≤ ∏ i ∈ t, v i := by
  exact prod_le_prod_of_subset_of_one_le sub (fun i hi _ => h i hi)

theorem selectBlocks {ι : Type*} (selected offered : Finset ι) (sub : selected ⊆ offered)
    (cost fee : ι → ℝ) (nonneg : ∀ i ∈ offered, 0 ≤ fee i)
    (good : ∀ i ∈ offered, cost i ≤ fee i) :
    ∑ i ∈ selected, cost i ≤ ∑ i ∈ offered, fee i := by
  calc
    _ ≤ ∑ i ∈ selected, fee i := sum_le_sum fun i hi => good i (sub hi)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i hi _ => nonneg i hi

end Retained
