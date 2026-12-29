import OutputLaw

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Retained

def miss (p : ℝ) := (1 - p)^4096
def density (p : ℝ) := retryWeight 4096 p
def keep (k p : ℝ) := min k (density p)
def lost (k p : ℝ) := max 0 (1 - miss p - k * p)
def deficit (k p : ℝ) := max 0 (1 - k * p)

theorem density_mul (p : ℝ) : density p * p = 1 - miss p :=
  retryWeight_mul 4096 p

private theorem finite_sum (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    retryWeight n p ≤ n := by
  unfold retryWeight
  have h : ∀ i : ℕ, (1-p)^i ≤ 1 := fun i =>
    pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hp)
  exact (sum_le_sum (s := range n) (fun i _ => h i)).trans (by simp)

theorem density_bounds {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ density p ∧ density p ≤ 4096 := by
  exact ⟨retryWeight_nonneg 4096 hu, (finite_sum 4096 hp hu).trans (by norm_num)⟩

theorem keep_nn {p k : ℝ} (hk : 0 ≤ k) (hu : p ≤ 1) :
    0 ≤ keep k p := le_min hk (retryWeight_nonneg 4096 hu)

theorem miss_bounds {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ miss p ∧ miss p ≤ 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr hu) _, pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hp)⟩

theorem lost_eq (k : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    lost k p = (density p - keep k p) * p := by
  rw [lost, ← density_mul, keep]
  rcases le_total k (density p) with h | h
  · rw [min_eq_left h, ← sub_mul, max_eq_right (mul_nonneg (sub_nonneg.mpr h) hp)]
  rw [min_eq_right h, sub_self, zero_mul]
  exact max_eq_left (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h hp))

theorem conserved (k : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    miss p + lost k p + keep k p * p = 1 := by
  rw [lost_eq k hp,sub_mul,density_mul]
  ring

theorem joint (k p : ℝ) : miss p + lost k p = max (miss p) (1 - k * p) := by
  rw [lost, ← max_add_add_left, add_zero]
  exact congrArg (max (miss p)) (by ring)

theorem minimal {k p d : ℝ} (hp : 0 ≤ p) :
    lost k p ≤ d ↔ ∀ z : ℝ, 0 ≤ z → z ≤ p →
      density p * z ≤ k * z + d := by
  constructor
  · intro hd z hz hz'
    have h := mul_le_mul_of_nonneg_left hz'
      (sub_nonneg.mpr (min_le_right k (density p)))
    rw [lost_eq k hp] at hd
    unfold keep at hd
    have t := h.trans hd
    have g := mul_le_mul_of_nonneg_right (min_le_left k (density p)) hz
    rw [sub_mul] at t
    linarith only [g,t]
  · intro h
    rw [lost]
    apply max_le
    · simpa using h 0 le_rfl hp
    linarith only [density_mul p,h p hp le_rfl]

end AkitaOriginal.Stock.Retained
