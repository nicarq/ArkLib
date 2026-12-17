import Mathlib

open Finset

namespace ResponsePowers

theorem tangent (x t g d k : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k) :
    d*t^2+k*(g-t)^4+2*(d*t-2*k*(g-t)^3)*(x-t) ≤ d*x^2+k*(g-x)^4 := by
  have h : 0 ≤ (x-t)^2*(d+k*((g-x+(g-t))^2+2*(g-t)^2)) := by positivity
  linarith only [h]

theorem bracket (x g t d k l h : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (ht : x ≤ t) (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ g)
    (left : d*l ≤ 2*k*(g-l)^3) (right : h = t ∨ 2*k*(g-h)^3 ≤ d*h) :
    d*l^2+k*(g-h)^4 ≤ d*x^2+k*(g-x)^4 := by
  by_cases a : x ≤ l
  · have h₁ := tangent x l g d k hd hk
    have h₂ := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr left) (sub_nonpos.mpr a)
    have h₃ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hh) (by linarith : g-h ≤ g-l) 4) hk
    linarith only [h₁,h₂,h₃]
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (le_of_not_ge a) 2) hd
  by_cases b : x ≤ h
  · exact add_le_add m (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hh) (by linarith : g-h ≤ g-x) 4) hk)
  rcases right with eq|deriv
  · linarith
  have h₁ := tangent x h g d k hd hk
  have h₂ := mul_nonneg (sub_nonneg.mpr deriv) (sub_nonneg.mpr (le_of_not_ge b))
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlh 2) hd
  linarith only [h₁,h₂,h₃]

theorem energyPrice (x y g t d k l h : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x ≤ t) (hg : 0 ≤ g) (hxy : g ≤ x+y)
    (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ g) (left : d*l ≤ 2*k*(g-l)^3)
    (right : h = t ∨ 2*k*(g-h)^3 ≤ d*h) :
    d*l^2+k*(g-h)^4 ≤ d*x^2+k*y^4 := by
  apply (bracket (min x g) g t d k l h hd hk ((min_le_left x g).trans ht)
    hl hlh hh left right).trans
  apply add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_min hx hg) (min_le_left _ _) 2) hd)
  apply mul_le_mul_of_nonneg_left _ hk
  apply pow_le_pow_left₀ (sub_nonneg.mpr (min_le_right _ _))
  rcases le_total x g with a|a
  · rw [min_eq_left a]
    linarith
  · rw [min_eq_right a, sub_self]
    exact hy

theorem scaledFee (base price x y d k cost inv slope scale : ℝ)
    (hg : 0 ≤ price-base) (hc : 0 ≤ cost) (hi : 0 ≤ inv) (hs : 0 < scale)
    (charge : cost ≤ d*x^2+k*y^4) (ceil : scale ≤ inv*cost)
    (assigned : (price-base)*inv ≤ slope) :
    price ≤ base+(slope/scale)*(d*x^2+k*y^4) := by
  have s := mul_le_mul_of_nonneg_left ceil hg
  have e := mul_le_mul_of_nonneg_right assigned hc
  have h : 0 ≤ slope := (mul_nonneg hg hi).trans assigned
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [s,e,mul_le_mul_of_nonneg_left charge h]

theorem pointCorrection (a b c e f g h u v m n : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (fourth : c ≤ u^4) (third : |e| ≤ u^3) (small : |f| ≤ 1/1000)
    (second : a ≤ v) (base : b ≤ n) (bias : |g| ≤ m)
    (tail : |h| ≤ 2*n*Real.sqrt n) :
    c+4*e*f+6*a*b+4*g*h+4*n^2 ≤
      u^4+4*u^3/1000+6*v*n+8*m*n*Real.sqrt n+4*n^2 := by
  have h₁ : e*f ≤ u^3*(1/1000) := (le_abs_self (e*f)).trans (by
    rw [abs_mul]
    exact mul_le_mul third small (abs_nonneg _) (by positivity))
  have h₂ : g*h ≤ m*(2*n*Real.sqrt n) := (le_abs_self (g*h)).trans (by
    rw [abs_mul]
    exact mul_le_mul bias tail (abs_nonneg _) hm)
  linarith only [fourth,h₁,h₂,mul_le_mul second base hb (ha.trans second)]

end ResponsePowers
