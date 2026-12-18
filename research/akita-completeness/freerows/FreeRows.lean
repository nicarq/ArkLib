import Mathlib

open Finset

namespace AkitaFreeRows

theorem privateClasses {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s c : Finset α) (label : α → β) (sub : c ⊆ s)
    (capacity : s.card ≤ (s.image label).card + 21) (size : c.card = 43) :
    22 ≤ (s.image label \ (s \ c).image label).card := by
  have h := card_sdiff_add_card_eq_card sub
  have b : ((s \ c).image label).card ≤ (s \ c).card := card_image_le
  have m := le_card_sdiff ((s \ c).image label) (s.image label)
  omega

theorem noOutsideCopy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s c : Finset α) (label : α → β) (key : β)
    (good : key ∈ s.image label \ (s \ c).image label)
    (x : α) (mem : x ∈ s) (same : label x = key) : x ∈ c := by
  by_contra h
  exact (mem_sdiff.mp good).2 (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem,h⟩,same⟩)

theorem sharedImage (u v : ℕ) (hv : v < 11) (dist : u+10 ≤ v) :
    u = 0 ∧ v = 10 ∧ (8*u+7)/11 < (8*v)/11 := by omega

theorem targetGroups (u : ℕ) (h : u < 11) :
    (8*u+7)/11 ≤ (8*u)/11+1 ∧ (8*u+7)/11 < 8 := by omega

theorem twoLargeLosses (a b : ℕ) (total : a+b ≤ 21) : a ≤ 10 ∨ b ≤ 10 := by omega

theorem sortedLoss (i n : ℕ) (hi : i < 43) (hn : n ≤ 10) (sorted : (i+1)*n ≤ 42) :
    256*n + 24*(60+i) + 605 ≤ 4677 := by
  by_cases small : i ≤ 3
  · omega
  by_cases middle : i ≤ 10
  · have h : 5*n ≤ 42 := (Nat.mul_le_mul_right n (by omega : 5 ≤ i+1)).trans sorted
    omega
  have h : 12*n ≤ 42 := (Nat.mul_le_mul_right n (by omega : 12 ≤ i+1)).trans sorted
  omega

theorem exceptionalLoss (i n : ℕ) (lo : 1 ≤ i) (hi : i < 43) (sorted : (i+1)*n ≤ 25) :
    256*n + 24*(60+i) + 141 ≤ 4677 := by
  by_cases first : i = 1
  · subst i
    omega
  have h : 3*n ≤ 25 := (Nat.mul_le_mul_right n (by omega : 3 ≤ i+1)).trans sorted
  omega

theorem topFiber (l t : ℤ) (lo : -613566756 ≤ l) (hi : l ≤ 460175067) :
    (-2147483648 ≤ l+1073741824*t ∧ l+1073741824*t < 2147483648) ↔
      (-1 ≤ t ∧ t ≤ 1) ∨ t = if l < 0 then 2 else -2 := by
  split <;> omega

theorem carryCost (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 10) :
    (1+3*((13:ℝ)/20)^k)/4 ≤ (91/100:ℝ)^(k+1) := by
  interval_cases k <;> norm_num

theorem commonThree (s : Finset ℕ) (z r : ℕ → ℂ) (a : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hu : k ≤ 10) (ha : ‖a‖ ≤ 3)
    (low : ‖∑ i ∈ s, z i‖ ≤ s.card*((13:ℝ)/20)^k)
    (last : ∀ i ∈ s, ‖r i‖ ≤ 1) :
    ‖∑ i ∈ s, (a*z i+r i)‖ ≤ 4*s.card*((91:ℝ)/100)^(k+1) := by
  have h : ‖∑ i ∈ s, r i‖ ≤ (s.card : ℝ) := by
    simpa using (norm_sum_le s r).trans (sum_le_sum last)
  rw [sum_add_distrib, ← mul_sum]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have d := mul_le_mul ha low (norm_nonneg _) (by norm_num)
  have e := mul_le_mul_of_nonneg_left (carryCost k hk hu) (Nat.cast_nonneg (α := ℝ) s.card)
  linarith

theorem topPolynomial (y : ℝ) (hy : 0 ≤ y) (cap : y ≤ 4-(5/13:ℝ)^2) :
    y*(y-2)^2 ≤ (4*(91/100:ℝ))^2 := by
  by_cases small : y ≤ 2
  · have b : (y-2)^2 ≤ 4 := by nlinarith
    exact (mul_le_mul small b (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have b : (y-2)^2 ≤ (4-(5/13:ℝ)^2-2)^2 := by nlinarith
  exact (mul_le_mul cap b (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem fourPhases (z : ℂ) (unit : ‖z‖ = 1) (gap : (5:ℝ)/13 ≤ ‖z-1‖) :
    ‖1+z+z^2+z^3‖ ≤ 4*(91/100:ℝ) := by
  have a := parallelogram_law_with_norm ℝ z 1
  have b := parallelogram_law_with_norm ℝ (z^2) 1
  rw [unit,norm_one] at a
  rw [Complex.norm_pow,unit,norm_one,show z^2-1 = (z+1)*(z-1) by ring,norm_mul,mul_pow] at b
  have cap : ‖z+1‖^2 ≤ 4-(5/13:ℝ)^2 := by nlinarith
  have eq : ‖z^2+1‖^2 = (‖z+1‖^2-2)^2 := by
    linear_combination b - ‖z+1‖^2*a
  rw [show 1+z+z^2+z^3 = (z+1)*(z^2+1) by ring,norm_mul]
  have h := topPolynomial _ (sq_nonneg _) cap
  rw [← eq, ← mul_pow] at h
  nlinarith

theorem combineWords {α : Type*} (s : Finset α) (f : α → ℂ) (weight : α → ℕ)
    (bound : ∀ i ∈ s, ‖f i‖ ≤ (91/100:ℝ)^(weight i))
    (size : 397 ≤ ∑ i ∈ s, weight i) : ‖∏ i ∈ s, f i‖ ≤ (91/100:ℝ)^397 := by
  rw [norm_prod]
  apply (prod_le_prod₀ (fun i _ => norm_nonneg (f i)) bound).trans
  rw [prod_pow_eq_pow_sum]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) size

theorem laneExcess : (16:ℕ)^8*91^397*2^22 < 100^397 := by
  rw [show (397:ℕ) = 199+198 from rfl, pow_add, pow_add 100]
  norm_num

theorem windowBudget : 384*(2:ℕ)^32 <
    2^(32*(768-23)-(7415+8*2048+32)) * (2^32-99*(768-23)) := by norm_num

theorem affineList {α β γ : Type*} [AddCommGroup β] (s : Finset α)
    (t : Finset β) (u : Finset γ) (a : β) (f : α → β) (seed : α → γ)
    (image : ∀ x ∈ s, f x+a ∈ t) (seeds : ∀ x ∈ s, seed x ∈ u)
    (recover : ∀ x ∈ s, ∀ y ∈ s, f x = f y → seed x = seed y → x = y) :
    s.card ≤ t.card * u.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (f x+a,seed x))
  · exact fun x hx => mem_product.mpr ⟨image x hx,seeds x hx⟩
  · intro x hx y hy e
    exact recover x hx y hy (add_right_cancel (congrArg Prod.fst e)) (congrArg Prod.snd e)

theorem commonWindow (a b : ℝ) : 9*(32/3)*a + 20*(192/20)*b = 96*(a+2*b) := by ring

theorem windowCap (a b : ℝ) (ha : a ≤ 3*64) (hb : b ≤ 20*64) :
    32/3*a+192/20*b ≤ 14336 := by linarith

theorem interpolation (g : ℝ → ℝ) (x r a b : ℝ) (s : Set ℝ) (h : ConvexOn ℝ s g)
    (hx : x ∈ s) (hy : x+1 ∈ s)
    (lo : 0 ≤ r) (hi : r ≤ 1) (left : g x ≤ a) (right : g (x+1) ≤ b) :
    g (x+r) ≤ (1-r)*a + r*b := by
  have d := h.2 hx hy (sub_nonneg.mpr hi) lo (by ring)
  simp only [smul_eq_mul] at d
  rw [show (1-r)*x+r*(x+1) = x+r by ring] at d
  exact d.trans (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left right lo))

theorem windowAverage {α : Type*} (s : Finset α) (energy fee : α → ℝ) (a b trueCost : ℝ)
    (card : s.card = 96) (mean : ∑ i ∈ s, energy i = 96*trueCost)
    (pay : ∀ i ∈ s, a*energy i+b ≤ fee i) :
    a*trueCost+b ≤ (∑ i ∈ s, fee i)/96 := by
  have h := sum_le_sum pay
  rw [sum_add_distrib, ← mul_sum, mean, sum_const, card, nsmul_eq_mul] at h
  norm_num at h
  linarith

end AkitaFreeRows
