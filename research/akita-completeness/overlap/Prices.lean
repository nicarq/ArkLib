import ChargesBySource

open Finset AkitaColumns AkitaExterior Retained

namespace AkitaOverlap

theorem centeredPower (x shift radius : ℝ) (k : ℕ)
    (hs : 0 ≤ shift) (hr : shift - x ≤ radius) (hn : 0 ≤ radius) :
    (x-shift)^k ≤ x^k + radius^k := by
  by_cases hx : 0 ≤ x-shift
  · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hx (sub_le_self _ hs) _) (by positivity)
  rcases Nat.even_or_odd k with he|ho
  · have h := pow_le_pow_left₀ (show 0 ≤ shift-x by linarith) hr k
    rw [← neg_sub x shift, he.neg_pow] at h
    exact le_add_of_nonneg_of_le (he.pow_nonneg _) h
  · exact le_add_of_le_of_nonneg (ho.pow_le_pow.mpr (sub_le_self _ hs)) (by positivity)

theorem centeredFloor (a b d x : ℝ) (hb : 0 < b) :
    b*d - (a*x+b*x^2) ≤ a^2/(4*b)+b*d := by
  field_simp
  nlinarith [sq_nonneg (a+2*b*x)]

theorem groupChoice {ι : Type*} [Fintype ι] (selected : Finset ι)
    (fee raw offset : ι → ℝ) (ho : ∀ i, 0 ≤ offset i)
    (h : ∀ i ∈ selected, fee i ≤ raw i) :
    ∑ i ∈ selected, fee i ≤ (∑ i, offset i) + ∑ i, max 0 (raw i-offset i) := by
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum (s := selected) (g := fun i => offset i + max 0 (raw i-offset i))
    fun i hi => ?_) ?_
  · linarith [h i hi, le_max_right 0 (raw i-offset i)]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      add_nonneg (ho i) (le_max_left _ _)

theorem keepSmaller (x mean : ℝ) : min x mean + max 0 (x-mean) = x := by
  rcases le_total x mean with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

theorem imagePrice (a u z : ℝ) (ha : 0 ≤ a) (hu : 0 < u) (hz : 0 ≤ z) :
    penalty u (a/(2*u)) z = a*z+u*z^2 := by
  rw [penaltyQuadratic (add_nonneg hz (by positivity))]
  field_simp

theorem fourPrices (z : Fin 4 → ℝ) (a u : ℝ) (hu : 0 ≤ u) :
    a*(∑ i, z i) + u/4*(∑ i, z i)^2 ≤ ∑ i, (a*z i+u*(z i)^2) := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h := sum_nonneg (s := (univ : Finset (Fin 4))) fun i _ =>
    sq_nonneg (4*z i - ∑ j, z j)
  simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  nlinarith only [mul_nonneg hu h]

theorem separateCaps (m : ℕ) (x : Fin 2 → ℝ) (z : Fin m → ℝ)
    (b u a beta l s v cx cz y r cost fixed : ℝ)
    (hb : 0 < b) (hu : 0 < u) (hbeta : 0 < beta)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hsl : s ≤ l) (hvl : v ≤ l)
    (hx : ∑ i, x i ≤ cx) (hz : ∑ i, z i ≤ cz)
    (hr : r ≤ y + (∑ i, x i) + ∑ i, z i)
    (price : cost ≤ fixed + l*r - (l-s)*cx - (l-v)*cz -
      2*((s-a)^2/(4*b)) - (m:ℝ)*((v-a)^2/(4*u)) - l^2/(4*beta)) :
    cost ≤ fixed + beta*y^2 + (∑ i, penalty b (a/(2*b)) (x i)) +
      ∑ i, penalty u (a/(2*u)) (z i) := by
  have low := oneGroup 2 x b a s hb hs
  have image := oneGroup m z u a v hu hv
  norm_num only [Nat.cast_ofNat] at low
  linarith only [price, low, image, retainedCost beta l y hbeta,
    mul_le_mul_of_nonneg_left hr (hs.trans hsl),
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hsl),
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hvl)]

theorem columnSum {ι : Type*} [Fintype ι] (cost fixed y low image : ι → ℝ)
    (h : ∀ j, cost j ≤ fixed j + 84*(y j)^2 + low j + image j)
    (hc : ∑ j, fixed j ≤ 177690425600) (hy : ∑ j, (y j)^2 ≤ 2235000000)
    (hl : ∑ j, low j ≤ 42000000000) (hi : ∑ j, image j ≤ 97404360867) :
    ∑ j, cost j ≤ 504834786467 := by
  have w := sum_le_sum (s := univ) fun j _ => h j
  simp only [sum_add_distrib, ← mul_sum] at w
  linarith only [hc, hy, hl, hi, w]

theorem freshAttempts : (504834786467 / 512000000000 : ℝ)^4096 ≤ 1/10^12 := by
  have h : (504834786467 / 512000000000 : ℝ) ≤ 99/100 := by norm_num
  have h₁ : (99/100 : ℝ)^64 ≤ 3/5 := by norm_num
  have h₂ : (3/5 : ℝ)^64 ≤ 1/10^12 := by norm_num
  refine le_trans (pow_le_pow_left₀ (by positivity) h 4096) ?_
  rw [show 4096 = 64*64 by rfl, pow_mul]
  exact le_trans (pow_le_pow_left₀ (by positivity) h₁ 64) h₂

theorem reachedBound {Ω : Type*} [Fintype Ω] (mass p score cost : Ω → ℝ)
    (bad : Ω → Prop) [DecidablePred bad] (hm : ∀ w, 0 ≤ mass w)
    (total : ∑ w, mass w ≤ 1) (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1)
    (loss : (∑ w, if bad w then mass w else 0) ≤ 796604/10^12)
    (bound : ∀ w, ¬bad w → score w ≤ 3000000000 →
      p w ≤ cost w/512000000000 ∧ cost w ≤ 504834786467) :
    ∑ w, mass w * p w^4096 ≤
      (∑ w, if 3000000000 < score w then mass w else 0) + 796605/10^12 := by
  have h := exhaustion mass p (fun w => bad w ∨ 3000000000 < score w)
    (504834786467/512000000000) 4096 (by positivity) hm total hp (by
      intro w hw
      have b := bound w (fun h => hw (.inl h)) (le_of_not_gt fun h => hw (.inr h))
      exact le_trans b.1 (div_le_div_of_nonneg_right b.2 (by positivity)))
  have hsum : (∑ w, if bad w ∨ 3000000000 < score w then mass w else 0) ≤
      (∑ w, if bad w then mass w else 0) +
      ∑ w, if 3000000000 < score w then mass w else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    by_cases hb : bad w <;> by_cases hs : 3000000000 < score w <;> simp [hb, hs, hm w]
  refine h.trans ((add_le_add hsum freshAttempts).trans ?_)
  rw [add_comm (∑ w, if bad w then mass w else 0), add_assoc]
  exact add_le_add le_rfl ((add_le_add loss le_rfl).trans (by norm_num))

theorem cappedLoss (x : ℝ) : 0 ≤ min 1 (max 0 x) :=
  le_min zero_le_one (le_max_left _ _)

theorem localExcess {ι : Type*} [Fintype ι] (charge fee w : ι → ℝ)
    (k : ℝ) (hk : 0 < k) (hw : ∑ i, w i = 1)
    (exceeds : (∑ i, fee i) ≤ ∑ i, charge i) :
    1 ≤ ∑ i, min 1 (max 0 (w i + (charge i-fee i)/k)) := by
  by_cases big : ∃ i, 1 ≤ w i + (charge i-fee i)/k
  · obtain ⟨i, hi⟩ := big
    refine le_trans (b := min 1 (max 0 (w i + (charge i-fee i)/k)))
      (le_min le_rfl (le_max_of_le_right hi)) ?_
    exact single_le_sum (f := fun j => min 1 (max 0 (w j + (charge j-fee j)/k)))
      (fun j _ => cappedLoss _) (mem_univ i)
  push Not at big
  apply le_trans (b := ∑ i, (w i + (charge i-fee i)/k))
  · rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hw]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr exceeds) hk.le)
  · exact sum_le_sum fun i _ => le_min (big i).le (le_max_right _ _)

theorem lossTilt (w r d : ℝ) (hw : 0 ≤ w) :
    min 1 (max 0 (w+w*r*d)) ≤ w*Real.exp (r*d) := by
  refine le_trans (min_le_right _ _) (max_le (by positivity) ?_)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*d)) hw
  linarith only [h]

theorem responseSum {ι : Type*} [Fintype ι] (cost fixed y low image : ι → ℝ)
    (h : ∀ j, cost j ≤ fixed j + 152*(y j)^2 + low j + image j)
    (hc : ∑ j, fixed j ≤ 172644886112) (hy : ∑ j, (y j)^2 ≤ 961000000)
    (hl : ∑ j, low j ≤ 42000000000) (hi : ∑ j, image j ≤ 146687547343) :
    ∑ j, cost j ≤ 507404433455 := by
  have w := sum_le_sum (s := univ) fun j _ => h j
  simp only [sum_add_distrib, ← mul_sum] at w
  linarith only [hc, hy, hl, hi, w]

theorem sameSupport {K : Type*} [Field K] {ι : Type*} (x y : ι → K) (c : K)
    (h : ∀ j, y j = c * x j) (hy : ∃ j, y j ≠ 0) (i : ι) :
    y i = 0 ↔ x i = 0 := by
  obtain ⟨j, hj⟩ := hy
  have hc : c ≠ 0 := fun e => hj (by rw [h j, e, zero_mul])
  rw [h i, mul_eq_zero, or_iff_right hc]

theorem separateMarginals {Ω : Type*} [Fintype Ω] (m f g : Ω → ℝ) (a b : ℝ)
    (hf : ∑ i, m i * f i ≤ a) (hg : ∑ i, m i * g i ≤ b) :
    ∑ i, m i * (f i + g i) ≤ a+b := by
  simp only [mul_add, sum_add_distrib]
  exact add_le_add hf hg

end AkitaOverlap
