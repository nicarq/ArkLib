import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace AkitaEdges

theorem kernelDet {K : Type*} [Field K] {a b x y u v : K}
    (h : a ≠ 0 ∨ b ≠ 0) (h₁ : a*x + b*y = 0) (h₂ : a*u + b*v = 0) :
    x*v - y*u = 0 := by
  rcases h with ha | hb
  · apply (mul_eq_zero.mp (show a*(x*v-y*u)=0 from by
      calc
        _ = (a*x+b*y)*v - (a*u+b*v)*y := by ring
        _ = 0 := by rw [h₁, h₂]; ring)).resolve_left ha
  · apply (mul_eq_zero.mp (show b*(x*v-y*u)=0 from by
      calc
        _ = (a*u+b*v)*x - (a*x+b*y)*u := by ring
        _ = 0 := by rw [h₁, h₂]; ring)).resolve_left hb

theorem evenImage {R : Type*} [CommRing R] (x y : R) :
    (x-y)+(x+y) = 2*x ∧ (x+y)-(x-y) = 2*y := by
  constructor <;> ring

theorem determinantWitnesses {I : Type*} (s : Finset I) (mass extension : I → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) (h : δ ≤ ∑ i ∈ s, mass i)
    (hn : ∀ i ∈ s, 0 ≤ mass i) (he : ∀ i ∈ s, δ ≤ extension i) :
    δ^2 ≤ ∑ i ∈ s, mass i * extension i := by
  calc
    δ^2 = δ*δ := by ring
    _ ≤ (∑ i ∈ s, mass i) * δ := mul_le_mul_of_nonneg_right h hd
    _ = ∑ i ∈ s, mass i * δ := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hn i hi)

theorem momentComparison {I : Type*} (s : Finset I) (f p : I → ℝ) (D : ℝ)
    (hp : (s.card : ℝ) * ∑ i ∈ s, p i ^ 2 = 1 + D) :
    (s.card : ℝ) * (∑ i ∈ s, p i * f i)^2 ≤
      (1 + D) * ∑ i ∈ s, f i ^ 2 := by
  rw [← hp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq s p f) (Nat.cast_nonneg _)

theorem costUnderClass {I : Type*} (s : Finset I) (p g bad : I → ℝ)
    (m d b v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hm : ∑ i ∈ s, p i ≤ m)
    (hd : ∑ i ∈ s, p i * g i ≤ d) (hb : ∑ i ∈ s, p i * bad i ≤ b) :
    ∑ i ∈ s, p i * (v*(1 + g i) + w*bad i) ≤ v*(m+d) + w*b := by
  simp_rw [show ∀ i, p i * (v*(1 + g i) + w*bad i) =
      v*(p i + p i*g i) + w*(p i*bad i) by intro i; ring]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hm hd) hv)
    (mul_le_mul_of_nonneg_left hb hw)

theorem budget (x h c v : ℕ) (hx : x ≤ 19830000) (hh : h ≤ 1300000)
    (hc : c ≤ 49152) (hv : v ≤ 3770848) : x+h+c+v ≤ 24950000 := by omega

#print axioms kernelDet
#print axioms evenImage
#print axioms determinantWitnesses
#print axioms momentComparison
#print axioms costUnderClass
#print axioms budget
end AkitaEdges
