import Pool.SignedEvent
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace PooledCost.GroupedPrice

def penalty (a b t z : ℝ) : ℝ :=
  a * (z ^ 4 + 4 * t ^ 3 * z + 3 * t ^ 4) + b * (z + t) ^ 2

def budget (a b t k s : ℝ) : ℝ :=
  a * (k ^ 4 + 3 * t ^ 4) + b * (s ^ 2 + t ^ 2)

theorem ratio (a b t z k s u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 < u) (hs : z ^ 2 ≤ s ^ 2 * u)
    (hk : z ^ 4 * (1 + u ^ 3) ≤ k ^ 4 * (1 + u) * u ^ 3) :
    penalty a b t z ≤ (1 + u) * budget a b t k s := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < u ^ 3 by positivity)
  have E : u ^ 3 * ((1 + u) * budget a b t k s - penalty a b t z) =
      a * (k ^ 4 * (1 + u) * u ^ 3 - z ^ 4 * (1 + u ^ 3)) +
      b * u ^ 2 * (1 + u) * (s ^ 2 * u - z ^ 2) +
      a * (u * t - z) ^ 2 * ((u * t + z) ^ 2 + 2 * (u * t) ^ 2) +
      b * u ^ 2 * (u * t - z) ^ 2 := by
    unfold penalty budget
    ring
  rw [E]
  have h4 := sub_nonneg.mpr hk
  have h2 := sub_nonneg.mpr hs
  positivity

theorem origin (a b t k s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    penalty a b t 0 ≤ budget a b t k s := by
  unfold penalty budget
  linarith only [mul_nonneg ha (show 0 ≤ k ^ 4 by positivity), mul_nonneg hb (sq_nonneg s)]

theorem cover (l h target p m f u : ℝ) (hl : l ≤ m) (hh : m ≤ h) (hf : 0 ≤ f)
    (hu : 0 ≤ u) (hp : p ≤ f + (1 + u) * m)
    (check : target ≤ l ∨ target + u * min target h ≤ p) :
    target ≤ m + f := by
  by_cases h0 : target ≤ m
  · exact h0.trans (le_add_of_nonneg_right hf)
  have hm := mul_le_mul_of_nonneg_left (le_min (le_of_not_ge h0) hh) hu
  rcases check with h1 | h1
  · exact (h0 (h1.trans hl)).elim
  · linarith only [hm, hp, h1]

variable {n : ℕ}

def integral (w x : Fin n → ℝ) : ℝ := ∑ i, w i * x i

noncomputable def hit (z : ℝ) : ℝ := if 1480 < z then 1 else 0

structure Fits (w V clipped net score : Fin n → ℝ) : Prop where
  weight : ∀ i, 0 ≤ w i
  nonneg : ∀ i, 0 ≤ V i
  enabled : ∀ i, V i ≤ 820 * 10 ^ 9
  clip : ∀ i, clipped i ≤ V i
  mass : ∀ i, clipped i ≤ 631 * 10 ^ 9
  ceiling : ∀ i, net i ≤ 16500 * clipped i - 1480 * V i
  quote : ∀ i, 16500 ≤ score i ∨ net i ≤ V i * (score i - 1480)
  lower : 57500 * 10 ^ 9 ≤ integral w net

theorem estimates {w V clipped net score : Fin n → ℝ} (f : Fits w V clipped net score) :
    6 / 1000 < integral w (fun i => hit (score i)) ∧
    70 < integral w (fun i => max (score i - 1480) 0) := by
  have point (i : Fin n) : net i ≤ V i * (score i - 1480) := by
    rcases f.quote i with h | h
    · linarith only [f.ceiling i, f.clip i, mul_le_mul_of_nonneg_left h (f.nonneg i)]
    · exact h
  have integrate (x : Fin n → ℝ) (r : ℝ) (hr : ∀ i, net i ≤ r * x i) :
      57500 * 10 ^ 9 ≤ r * integral w x := by
    apply f.lower.trans
    unfold integral
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hr i) (f.weight i)
  constructor
  · have h := integrate (fun i => hit (score i)) (15020 * 631 * 10 ^ 9) fun i => by
      unfold hit
      split
      · linarith only [f.ceiling i, f.clip i, f.mass i]
      next hi =>
        rw [mul_zero]
        exact (point i).trans (mul_nonpos_of_nonneg_of_nonpos (f.nonneg i)
          (sub_nonpos.mpr (le_of_not_gt hi)))
    linarith only [h]
  · have h := integrate (fun i => max (score i - 1480) 0) (820 * 10 ^ 9) fun i =>
      (point i).trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (f.nonneg i)).trans
        (mul_le_mul_of_nonneg_right (f.enabled i) (le_max_right _ _)))
    linarith only [h]

end PooledCost.GroupedPrice
