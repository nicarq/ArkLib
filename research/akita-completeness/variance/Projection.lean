import Mathlib

open Finset

namespace ImageVariance

variable {K J : Type*} [Field K]

def firstTwo (s t : K) (h : s ≠ t) : K × K ≃ K × K where
  toFun z := (z.1+s*z.2,z.1+t*z.2)
  invFun z := (z.1-s*((z.2-z.1)/(t-s)),(z.2-z.1)/(t-s))
  left_inv := by
    rintro ⟨x,y⟩
    have h₁ : (x+t*y-(x+s*y))/(t-s) = y := by
      rw [div_eq_iff (sub_ne_zero.mpr h.symm)]
      ring
    dsimp
    rw [h₁]
    simp
  right_inv := by
    rintro ⟨x,y⟩
    have h₁ := div_mul_cancel₀ (y-x) (sub_ne_zero.mpr h.symm)
    apply Prod.ext <;> dsimp
    · ring
    · linear_combination h₁

def directions (s t : K) (c : J → K) (h : s ≠ t) :
    ((K × K) × (J → K)) ≃ ((K × K) × (J → K)) where
  toFun p := (firstTwo s t h p.1, fun j ↦ p.2 j+(p.1.1+c j*p.1.2))
  invFun q :=
    let z := (firstTwo s t h).symm q.1
    (z,fun j ↦ q.2 j-(z.1+c j*z.2))
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem directionSum [Fintype J] [Fintype K] [DecidableEq J]
    (s t : K) (c : J → K) (h : s ≠ t)
    (f : ((K × K) × (J → K)) → ℝ) :
    (∑ z : K × K, ∑ r : J → K, f (directions s t c h (z,r))) = ∑ p, f p := by
  rw [← Fintype.sum_prod_type' (fun z r ↦ f (directions s t c h (z,r)))]
  exact Fintype.sum_equiv (directions s t c h) _ _ (fun _ ↦ rfl)

theorem contractedRow [Fintype J] (u c r : J → K) (x y : K) :
    (∑ j, u j*(r j+x+c j*y)) =
    (∑ j, u j*r j)+(∑ j, u j)*x+(∑ j, u j*c j)*y := by
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem kernelSize [Fintype K] [DecidableEq K] (x y : K) (hx : x ≠ 0) :
    ∑ z : K × K, (if x*z.2 = y*z.1 then (1:ℕ) else 0) = Fintype.card K := by
  classical
  rw [Fintype.sum_prod_type]
  have h (a b : K) : x*b = y*a ↔ b = x⁻¹*(y*a) := by
    rw [← div_eq_inv_mul,eq_div_iff hx,mul_comm b x]
  simp [h]

theorem compressible (q : ℝ) (h : 4294967197 ≤ q) :
    2*10*(30*(1/q^2)+435*(1/q+1/q^2)) < 1 := by
  have hq : 0 < q := by linarith
  field_simp
  nlinarith only [h,sq_nonneg (q-4294967197)]

end ImageVariance
