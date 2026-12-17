import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace AkitaFour

theorem flipRecovers {K : Type*} [Field K] {x y a b : K}
    (ha : a ≠ 0) (stay : a*(1-x) = b*(1-y)) (flip : a*x = b*y) :
    a=b ∧ x=y := by
  have e : a=b := by
    calc
      a = a*(1-x) + a*x := by ring
      _ = b*(1-y) + b*y := by rw [stay, flip]
      _ = b := by ring
  exact ⟨e, mul_left_cancel₀ ha (by rw [flip, e])⟩

theorem momentFour {I : Type*} (s : Finset I) (p f : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i*f i)^4 ≤ (∑ i ∈ s, (p i)^2) * ∑ i ∈ s, (f i)^4 := by
  let a := ∑ i ∈ s, p i*f i
  have h : 0 ≤ ∑ i ∈ s, (p i*(f i)^2 - (2*a)*(p i*f i) + a^2*p i) := by
    apply sum_nonneg
    intro i hi
    rw [show p i*(f i)^2 - 2*a*(p i*f i) + a^2*p i = p i*(f i-a)^2 by ring]
    exact mul_nonneg (hp i hi) (sq_nonneg _)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs] at h
  have h₁ : a^2 ≤ ∑ i ∈ s, p i*(f i)^2 := by unfold a at *; nlinarith
  calc
    _ = (a^2)^2 := by dsimp [a]; ring
    _ ≤ (∑ i ∈ s, p i*(f i)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ _ := by
      have g := sum_mul_sq_le_sq_mul_sq s p (fun i => (f i)^2)
      simpa only [← pow_mul] using g

theorem smallScore (x c : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) (hc : 0 ≤ c) :
    (1+c*x)^4 ≤ 1+4*c*x+((1+c)^4-1-4*c)*x^2 := by
  have h₁ : 0 ≤ 4*c^3*x^2*(1-x) := by
    have := sub_nonneg.mpr h
    positivity
  have h₂ : 0 ≤ c^4*x^2*(1-x)*(1+x) := by
    have := sub_nonneg.mpr h
    positivity
  nlinarith only [h₁,h₂]

theorem tailPrice (w d : ℝ) (hw : 0 ≤ w) (hd : 1 ≤ d) :
    w*(1+d) ≤ 2*w*d := by nlinarith

theorem responseCap (t x h l : ℝ) (ht : 0 < t) (hl : t < l)
    (a b : ℝ) (hv : (l-t)*(x-h)*a ≤ 3/8*b) :
    t*(x-h)*a ≤ (3/8)*t/(l-t)*b := by
  apply le_of_mul_le_mul_left _ (show 0 < l-t by linarith)
  have he : l-t ≠ 0 := by linarith
  rw [show (l-t)*(3/8*t/(l-t)*b) = (3/8)*t*b by
    rw [← mul_assoc, mul_div_cancel₀ _ he]]
  nlinarith only [mul_le_mul_of_nonneg_left hv ht.le]

theorem budget (x h c v : ℕ) (hx : x ≤ 21940000) (hh : h ≤ 1300000)
    (hc : c ≤ 49152) (hv : v ≤ 1660848) : x+h+c+v ≤ 24950000 := by omega

#print axioms budget
#print axioms flipRecovers
#print axioms momentFour
#print axioms smallScore
#print axioms tailPrice
#print axioms responseCap
end AkitaFour
