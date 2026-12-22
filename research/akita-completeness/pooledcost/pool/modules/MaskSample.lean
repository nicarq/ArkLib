import Pool.MaskRestriction
import Pool.PointTransfer

namespace PooledCost.MaskSample

open Finset Module

variable {F I Z : Type} [Field F] [Fintype I] [Fintype Z]

theorem list (A : I → Finset F) (size : ∀ i, (A i).card ≤ 31)
    (U : Submodule F (I → F)) (S : Finset Z) (digits : Z → I → F)
    (box : ∀ z ∈ S, ∀ i, digits z i ∈ A i)
    (hit : ∀ z ∈ S, digits z ∈ U) {Y : Type} [DecidableEq Y] (read : Z → Y) (decode : (I → F) → Y)
    (correct : ∀ z ∈ S, decode (digits z) = read z)
    (K d : ℕ) (width : finrank F U ≤ d)
    (mass : ∀ y, (univ.filter fun z => read z = y).card ≤ K) :
    S.card ≤ 31 ^ d * K := by
  classical
  let P := S.image digits
  have holds (x : I → F) (hx : x ∈ P) : x ∈ U ∧ ∀ i, x i ∈ A i := by
    obtain ⟨v, h, rfl⟩ := mem_image.mp hx
    exact ⟨hit v h, box v h⟩
  have bound := SliceGrid.section_bound A (by decide) size P
    (fun x hx => (holds x hx).2) U
    (fun x hx y hy => U.sub_mem (holds x hx).1 (holds y hy).1)
  have reduce : S.card ≤ P.card * K := by
    rw [Nat.mul_comm]
    apply card_le_mul_card_image_of_maps_to (f := digits) (t := P)
      (fun v hv => mem_image_of_mem digits hv)
    intro x _
    apply le_trans (b := (univ.filter fun z => read z = decode x).card) _ (mass _)
    apply card_le_card
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, (correct z h₁).symm.trans (congrArg decode h₂)⟩
  exact reduce.trans (Nat.mul_le_mul_right _
    (bound.trans (Nat.pow_le_pow_right (by decide) width)))

theorem draws (b : ℕ) (x y : ℝ) (u : ℕ → ℝ)
    (start : u 0 = 1) (zero : ∀ j ≤ b, 0 ≤ u j)
    (step : ∀ j < b, u j * (x-y) ≤ u (j+1)) :
    (max (x-y) 0)^b ≤ u b := by
  induction b with
  | zero => simp [start]
  | succ n ih =>
    have prev := ih (fun j h => zero j (by omega)) (fun j h => step j (by omega))
    rw [pow_succ]
    rcases le_total (x-y) 0 with h|h
    · rw [max_eq_right h, mul_zero]
      exact zero _ le_rfl
    · exact (mul_le_mul_of_nonneg_right prev (le_max_right _ _)).trans (by
        rw [max_eq_left h]; exact step n (by omega))

theorem remove (w t : Z → ℝ) (bad : Finset Z)
    (C A : ℝ) (pos : 0 < C) (hw : ∀ z, 0 ≤ w z) (ht : ∀ z, 0 ≤ t z)
    (enough : ∀ z ∈ bad, C ≤ t z)
    (mean : ∑ z, w z * t z ≤ A) :
    ∑ z ∈ bad, w z ≤ A/C := by
  rw [le_div_iff₀ pos, sum_mul]
  apply le_trans _ mean
  exact (sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (enough z hz) (hw z))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ bad)
      (fun z _ _ => mul_nonneg (hw z) (ht z)))

theorem opposite (p a b c d : ℝ) (h : 0 ≤ p) (j : p ≤ 1)
    (decreasing : b ≤ a) (increasing : c ≤ d) :
    (1-p)*a*c+p*b*d ≤ ((1-p)*a+p*b)*((1-p)*c+p*d) := by
  have z := mul_nonneg (mul_nonneg h (sub_nonneg.mpr j))
    (mul_nonneg (sub_nonneg.mpr decreasing) (sub_nonneg.mpr increasing))
  linarith only [z]

end PooledCost.MaskSample
