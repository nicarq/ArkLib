import Pool.WindowMeans
import Mathlib.Basic.Real.Basic

namespace PooledCost.PointTransfer

open Finset

variable {X I : Type} [Fintype X] [Fintype I]

theorem adaptive (w : X → ℝ) (f : X → I → ℝ) (b : I → ℝ) (t : X → I → ℝ)
    (h B : ℝ) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x i, 0 ≤ f x i)
    (ht : ∀ x i, t x i ≤ b i) (hb : ∀ i, 0 ≤ b i)
    (raw : ∀ i, ∑ x, w x * f x i ≤ h)
    (mass : ∑ i, b i ≤ B) (hh : 0 ≤ h) :
    ∑ x, w x * (∑ i, t x i * f x i) ≤ h * B := by
  calc
    _ ≤ ∑ x, w x * (∑ i, b i * f x i) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht x i) (hf x i)) (hw x)
    _ = ∑ i, (∑ x, w x * f x i) * b i := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i, h * b i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (raw i) (hb i)
    _ ≤ h * B := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left mass hh

theorem common (w : X → ℝ) (z t u y : X → ℝ)
    (a b c v : ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x)
    (hc : 0 ≤ c) (mass : ∑ x, w x ≤ 1) (hb : 0 ≤ b)
    (actual : ∀ x, z x ≤ t x * u x + b + c * y x)
    (cap : ∀ x, t x ≤ a) (mean : ∑ x, w x * y x ≤ 1)
    (retained : ∑ x, w x * u x = v) :
    ∑ x, w x * z x ≤ a*v+b+c := by
  have point : ∀ x, w x * z x ≤
      a*(w x*u x) + w x*b + c*(w x*y x) := by
    intro x
    have h := (actual x).trans (add_le_add_left
      (add_le_add_left (mul_le_mul_of_nonneg_right (cap x) (hu x)) b) (c*y x))
    exact (mul_le_mul_of_nonneg_left h (hw x)).trans_eq (by ring)
  apply (sum_le_sum (s:=univ) (fun x _ => point x)).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, retained]
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hb mass))
    (mul_le_of_le_one_right hc mean)

theorem finish (v a x y t : ℚ) (hv : 0 ≤ v)
    (base : a ≤ (72939685+83961038+2)/1000000000*v)
    (earlier : x ≤ (2383013+10304690)/1000000000*v)
    (later : y ≤ 246507138/1000000000*v)
    (last : t ≤ 38089/1000000*v) :
    a+x+y+t ≤ 454184779/1000000000*v := by
  linarith

end PooledCost.PointTransfer
