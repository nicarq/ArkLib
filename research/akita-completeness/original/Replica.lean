import Adapted

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

variable {Y Z X : Type} [Fintype Y] [Fintype Z] [Fintype X]

theorem mean_right_mul (f : X → ℝ) (c : ℝ) :
    mean (fun x => f x * c) = mean f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

theorem mean_product_sq (f g : X → ℝ) :
    mean (fun x => f x * g x) ^ 2 ≤
      mean (fun x => f x ^ 2) * mean (fun x => g x ^ 2) := by
  simp only [mean, ← Finset.mul_sum, mul_pow]
  rw [mul_mul_mul_comm ((Fintype.card X : ℝ)⁻¹) _ ((Fintype.card X : ℝ)⁻¹), ← sq]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

theorem conditional_replica (f : X × Z → ℝ) :
    mean (fun z => (mean fun x => f (x, z)) ^ 2) =
      mean (fun u : (X × X) × Z => f (u.1.1, u.2) * f (u.1.2, u.2)) := by
  rw [mean_pair]
  refine congrArg (@mean Z _) ?_
  funext z
  rw [mean_pair]
  simp only [mean_right_mul, mean_scale, sq]

variable [Nonempty Y]

private theorem center_density (r f : Y → ℝ) (hr : mean r = 1) :
    mean (fun y => (r y - 1) * (f y - mean f)) =
      mean (fun y => r y * f y) - mean f := by
  simp only [mul_sub, sub_mul, one_mul, mean_sub, mean_right_mul, hr, mean_const]
  ring

theorem test_transfer (r f : Y × Z → ℝ) (hr : ∀ z, mean (fun y => r (y, z)) = 1) :
    (mean (fun u => r u * f u) - mean f) ^ 2 ≤
      mean (fun u => (r u - 1) ^ 2) * mean (fun z => variance (fun y => f (y, z))) := by
  let g := fun u : Y × Z => f u - mean (fun y => f (y, u.2))
  have h : mean (fun u => (r u - 1) * g u) = mean (fun u => r u * f u) - mean f := by
    rw [mean_pair, mean_pair (fun u => r u * f u), mean_pair f, ← mean_sub]
    refine congrArg (@mean Z _) ?_
    funext z
    exact center_density _ _ (hr z)
  rw [← h]
  refine (mean_product_sq _ _).trans_eq ?_
  rw [mean_pair (fun u => g u ^ 2)]
  rfl

theorem bounded_test_transfer (r f : Y × Z → ℝ)
    (hr : ∀ z, mean (fun y => r (y, z)) = 1)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    (mean (fun u => r u * f u) - mean f) ^ 2 ≤ mean (fun u => (r u - 1) ^ 2) * mean f := by
  refine (test_transfer r f hr).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [mean_pair f]
    apply mean_mono
    intro z
    have h := shifted_square (fun y => f (y,z)) 0
    simp only [zero_sub, neg_sq] at h
    refine (le_add_of_nonneg_right (sq_nonneg _)).trans (h.ge.trans ?_)
    apply mean_mono
    intro y
    simpa only [sq] using mul_le_of_le_one_right (hf (y,z)).1 (hf (y,z)).2
  · unfold mean
    exact Finset.sum_nonneg fun _ _ => by positivity

omit [Nonempty Y] in
theorem replica_switch (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm (Fintype.card X : ℝ)⁻¹ (Fintype.card Y : ℝ)⁻¹]

variable [Nonempty X]

def fiberDensity (g : X → Y) (y : Y) : ℝ :=
  (Fintype.card Y : ℝ) * mean (fun x => if y = g x then 1 else 0)

omit [Nonempty X] in
theorem pullback_density (g : X → Y) (f : Y → ℝ) :
    mean (fun y => fiberDensity g y * f y) = mean (fun x => f (g x)) := by
  have hy : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold fiberDensity
  simp only [mul_assoc, ← mean_right_mul, mean_scale]
  rw [replica_switch (fun y x => (if y = g x then 1 else 0) * f y)]
  simp only [ite_mul, one_mul, zero_mul]
  have e (x : X) : mean (fun y => if y = g x then f y else 0) =
      (Fintype.card Y : ℝ)⁻¹ * f (g x) := by simp [mean]
  simp only [e, mean_scale, mul_inv_cancel_left₀ hy]

theorem density_mean (g : X → Y) : mean (fiberDensity g) = 1 := by
  simpa only [mul_one, mean_const] using pullback_density g (fun _ => 1)

theorem collision_excess (g : X → Y) :
    mean (fun y => (fiberDensity g y - 1) ^ 2) =
      (Fintype.card Y : ℝ) *
        mean (fun x : X × X => if g x.1 = g x.2 then 1 else 0) - 1 := by
  have e := pullback_density g (fiberDensity g)
  rw [mean_pair]
  have h : mean (fun x => fiberDensity g (g x)) =
      (Fintype.card Y : ℝ) * mean (fun x => mean (fun a => if g a = g x then 1 else 0)) := by
    simp only [fiberDensity, mean_scale, eq_comm]
  simp only [sub_sq, one_pow, mul_one, mean_add, mean_sub, mean_scale, density_mean, mean_const]
  simp only [sq]
  rw [e,h]
  ring

theorem collision_transfer (g : X × Z → Y) (f : Y × Z → ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    (mean (fun u => f (g u, u.2)) - mean f) ^ 2 ≤
      mean (fun z => (Fintype.card Y : ℝ) *
        mean (fun x : X × X => if g (x.1,z) = g (x.2,z) then 1 else 0) - 1) * mean f := by
  let r := fun u : Y × Z => fiberDensity (fun x => g (x,u.2)) u.1
  have e := bounded_test_transfer r f (fun z => density_mean (fun x => g (x,z))) hf
  rw [mean_pair (fun u => r u * f u), mean_pair (fun u => (r u - 1) ^ 2)] at e
  rw [mean_pair (fun u => f (g u, u.2))]
  have a (z : Z) : mean (fun y => r (y,z) * f (y,z)) =
      mean (fun x => f (g (x,z),z)) :=
    pullback_density (fun x => g (x,z)) (fun y => f (y,z))
  have b (z : Z) : mean (fun y => (r (y,z) - 1) ^ 2) =
      (Fintype.card Y : ℝ) * mean (fun x : X × X =>
        if g (x.1,z) = g (x.2,z) then 1 else 0) - 1 :=
    collision_excess (fun x => g (x,z))
  simpa only [a,b] using e

end AkitaOriginal.Stock
