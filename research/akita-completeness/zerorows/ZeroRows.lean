import Mathlib

open Finset

namespace AkitaZeroRows

section Supports

theorem forwardRecovery {a : Type*} [AddCommGroup a] (d N : ℕ)
    (x y : ℕ → a) (f : (ℕ → a) → ℕ → a)
    (past : ∀ n, n + d < N → (∀ j < n+d, x j = y j) → f x n = f y n)
    (eqn : ∀ n, n + d < N → x (n+d) + f x n = y (n+d) + f y n)
    (seed : ∀ j < d, x j = y j) : ∀ j < N, x j = y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases h : j < d
    · exact seed j h
    have e : j-d+d = j := by omega
    have he := eqn (j-d) (by omega)
    rw [past (j-d) (by omega) (fun i hlt => ih i (by omega) (by omega)), e] at he
    exact add_right_cancel he

theorem shortImages {A B C : Type*} (s : Finset A) (t : Finset B) (u : Finset C)
    (output : A → B) (seed : A → C) (inside : ∀ x ∈ s, output x ∈ t)
    (prefixes : ∀ x ∈ s, seed x ∈ u)
    (inj : ∀ x ∈ s, ∀ y ∈ s, output x = output y → seed x = seed y → x = y) :
    s.card ≤ t.card * u.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (output x,seed x))
  · exact fun x hx => mem_product.mpr ⟨inside x hx,prefixes x hx⟩
  · intro x hx y hy e
    exact inj x hx y hy (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem supportCost :
    (2:ℕ)^41 * 43 * 255 * 128 * 100224990433 < 2^98 := by norm_num

theorem shortDigit (c : ℝ) (hc : 0 ≤ c) (h : c^2 = 2+Real.sqrt 2) :
    (5/26:ℝ)^2 < (2-c)/4 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have a : Real.sqrt 2 < 17/12 := by nlinarith
  have b : c < 2-25/169 := by nlinarith
  linarith

theorem laneCost : (16:ℕ)^8 * 13^88 * 2^22 < 20^88 := by norm_num

end Supports

section Fourier

variable {A H : Type*} [Fintype H] [DecidableEq H] [Zero H]

theorem independentFactors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (s : Finset ι) (b : ℝ) (hb : 0 ≤ b)
    (all : ∀ i, ‖f i‖ ≤ 1) (active : ∀ i ∈ s, ‖f i‖ ≤ b) :
    ‖∏ i, f i‖ ≤ b^s.card := by
  rw [← prod_mul_prod_compl s f, norm_mul, norm_prod, norm_prod]
  have t : ∏ i ∈ sᶜ, ‖f i‖ ≤ 1 :=
    prod_le_one₀ (by intros; positivity) (fun i _ => all i)
  have h : ∏ i ∈ s, ‖f i‖ ≤ ∏ _i ∈ s, b :=
    prod_le_prod₀ (by intros; positivity) active
  simpa using mul_le_mul h t (by positivity) (by positivity)

theorem spectrumBound (s : Finset A) (signal : H → A → ℂ) (b : ℝ)
    (hb : 0 ≤ b) (dc : ∀ x ∈ s, signal 0 x = 1)
    (tail : ∀ h, h ≠ 0 → ‖∑ x ∈ s, signal h x‖ ≤ s.card * b) :
    ‖∑ x ∈ s, ∑ h, signal h x‖ ≤ s.card * (1+Fintype.card H*b) := by
  rw [sum_comm]
  let f (h : H) := ∑ x ∈ s, signal h x
  have hz : ‖f 0‖ = (s.card:ℝ) := by
    have e : f 0 = ∑ _x ∈ s, (1:ℂ) := sum_congr rfl dc
    simp [e]
  have hsmall : ∑ h ∈ univ.erase (0:H), ‖f h‖ ≤ Fintype.card H * (s.card*b) := by
    calc
      _ ≤ ∑ _h ∈ univ.erase (0:H), s.card*b :=
        sum_le_sum (fun h hh => tail h (mem_erase.mp hh).1)
      _ ≤ ∑ _h : H, s.card*b :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = _ := by simp
  calc
    _ ≤ ∑ h, ‖f h‖ := norm_sum_le _ _
    _ = ‖f 0‖ + ∑ h ∈ univ.erase (0:H), ‖f h‖ :=
      (add_sum_erase _ _ (mem_univ 0)).symm
    _ ≤ _ := by rw [hz]; linarith

theorem pointBound (s hit : Finset A) (signal : H → A → ℂ) [DecidableEq A] (b : ℝ)
    (sub : hit ⊆ s) (hb : 0 ≤ b) (dc : ∀ x ∈ s, signal 0 x = 1)
    (orth : ∀ x ∈ s, ∑ h, signal h x = if x ∈ hit then (Fintype.card H:ℂ) else 0)
    (tail : ∀ h, h ≠ 0 → ‖∑ x ∈ s, signal h x‖ ≤ s.card * b) :
    (hit.card:ℝ) * Fintype.card H ≤ s.card * (1+Fintype.card H*b) := by
  have h := spectrumBound s signal b hb dc tail
  have e : (∑ x ∈ s, ∑ h, signal h x) = ∑ _x ∈ hit, (Fintype.card H:ℂ) := by
    rw [sum_congr rfl orth, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.mpr sub]
  simpa [e, nsmul_eq_mul] using h

end Fourier

theorem anchorSlot (x j : ℕ) (lo : 66 ≤ x) (hi : x ≤ 108) (hj : j < 256) :
    11 ≤ (256*x+j-16768)/11 ∧ (256*x+j-16768)/11 ≤ 1012 := by omega

theorem truncatedColumn (r j : ℕ) (h : r ≥ 33) (hr : r < 57)
    (hj : 16 ≤ j) (hu : j < 128) :
    1410 ≤ (256*r+j)/6 ∧ (256*r+j)/6 < 2432 := by omega

theorem separateLanes (u v : ℕ) (far : u+3 ≤ v) :
    (8*u+7)/11 < (8*v)/11 := by omega

theorem shiftWindow (j : ℕ) (hj : j < 128) (lo : 80 ≤ j) : 32 ≤ j ∧ j < 256 := by omega

theorem ranksAfterRepair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (early late : Submodule K V) (p : V →ₗ[K] V)
    (h : ∀ x ∈ early, p x = 0 → x = 0)
    (h' : ∀ y ∈ late, p y ∈ early.map p → y = 0) :
    ∀ z ∈ early ⊔ late, p z = 0 → z = 0 := by
  intro z hz hz0
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add] at hz0
  have hy0 : y = 0 := h' _ hy ⟨-x,early.neg_mem hx,by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hz0⟩
  simp only [hy0,map_zero,add_zero] at hz0 ⊢
  exact h _ hx hz0

theorem spectralCost : (81700+29500+12*9735 : ℕ) = 228020 := by norm_num

theorem intervalSum (z : ℂ) (unit : ‖z‖ = 1) (gap : (5:ℝ)/13 ≤ ‖z-1‖) :
    ‖∑ i ∈ range 8, z^i‖ ≤ (8:ℝ)*(13/20) := by
  have a : ‖∑ i ∈ range 8, z^i‖ * ‖z-1‖ ≤ (2:ℝ) := by
    rw [← norm_mul, geom_sum_mul]
    have h := norm_sub_le (z^8) 1
    rw [Complex.norm_pow, unit, norm_one, one_pow] at h
    linarith
  have b := mul_le_mul_of_nonneg_left gap (norm_nonneg (∑ i ∈ range 8, z^i))
  linarith

theorem shiftedCharacter (z c : ℂ) (unit : ‖z‖ = 1) (phase : ‖c‖ = 1)
    (gap : (5:ℝ)/13 ≤ ‖z-1‖) :
    ‖∑ i ∈ range 8, c*z^i‖ / 8 ≤ (13:ℝ)/20 := by
  rw [← mul_sum, norm_mul, phase, one_mul]
  linarith [intervalSum z unit gap]

theorem matchSides (a b c d u v t : ℝ) (left : t*u ≤ a) (right : t*v ≤ b)
    (total : u+v = c) (nonnegative : 0 ≤ d) :
    d*(t*c) ≤ d*(a+b) := by
  apply mul_le_mul_of_nonneg_left _ nonnegative
  rw [← total, mul_add]
  exact add_le_add left right

theorem frequencyBlock (k n : ℕ) (h : k ≤ n) (a b : ℝ)
    (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) :
    (k:ℝ)*(a+b) ≤ n*a+n*b := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (add_nonneg h₁ h₂)

theorem halfCost : (64*32 + 7415 + 7*2048 + 3 + 773)*1000 < 768*31999 := by decide

end AkitaZeroRows
