import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.PlaneQuartic

open Finset

variable {ι : Type}

def price (b c f s t x : ℚ) : ℚ := b*x + c*x^2 + f*(x^2-s*x-t)^2

def slope (b c f s t x : ℚ) : ℚ := b + 2*c*x + 2*f*(x^2-s*x-t)*(2*x-s)

theorem tangent (b c f s t x y : ℚ) (hf : 0 ≤ f) (hc : f*(2*t+s^2/2) ≤ c) :
    price b c f s t y + slope b c f s t y * (x-y) ≤ price b c f s t x := by
  have h₁ : 0 ≤ (x+y-s)^2 + 2*(y-s/2)^2 := by
    nlinarith only [sq_nonneg (x+y-s), sq_nonneg (y-s/2)]
  have h₂ := mul_nonneg (sq_nonneg (x-y)) (add_nonneg (sub_nonneg.mpr hc) (mul_nonneg hf h₁))
  unfold price slope
  nlinarith only [h₂]

theorem average (a : Finset ι) (w x : ι → ℚ) (b c f s t y : ℚ)
    (hw : ∀ i ∈ a, 0 ≤ w i) (mass : ∑ i ∈ a, w i = 1)
    (hy : ∑ i ∈ a, w i * x i = y)
    (hf : 0 ≤ f) (hc : f*(2*t+s^2/2) ≤ c) :
    price b c f s t y ≤ ∑ i ∈ a, w i * price b c f s t (x i) := by
  have h : ∑ i ∈ a, w i * price b c f s t y +
      ∑ i ∈ a, (w i * x i - w i * y) * slope b c f s t y ≤
      ∑ i ∈ a, w i * price b c f s t (x i) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h₁ := mul_le_mul_of_nonneg_left (tangent b c f s t (x i) y hf hc) (hw i hi)
    nlinarith only [h₁]
  simpa only [← sum_mul, sum_sub_distrib, mass, hy, one_mul, sub_self, zero_mul, add_zero] using h

def test (b c f k h μ d e y r u : ℚ) : ℚ :=
  f*u + (b*y+c*r+k*(y-h)^2-μ+e)^2/(4*d)

theorem majorant (a : Finset ι) (w x : ι → ℚ) (b c f s t k h μ d e y r u : ℚ)
    (hy : ∑ i ∈ a, w i * x i = y) (hr : ∑ i ∈ a, w i * (x i)^2 = r)
    (hu : ∑ i ∈ a, w i * ((x i)^2-s*x i-t)^2 = u)
    (hk : 0 ≤ k) (hd : 0 < d) :
    ∑ i ∈ a, w i * price b c f s t (x i) ≤ μ + d - e + test b c f k h μ d e y r u := by
  have h₀ : ∑ i ∈ a, w i * price b c f s t (x i) = y*b + r*c + u*f := by
    rw [← hy, ← hr, ← hu, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold price
    ring
  rw [h₀]
  unfold test
  have h₁ := mul_nonneg hk (sq_nonneg (y-h))
  let z := b*y+c*r+k*(y-h)^2-μ+e
  have h₂ : z ≤ d + z^2/(4*d) := by
    field_simp
    nlinarith only [sq_nonneg (z-2*d)]
  unfold z at h₂
  nlinarith only [h₁,h₂]

end PooledCost.PlaneQuartic
