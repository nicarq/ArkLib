import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace AkitaDense

theorem correction {V A B : Type*}
    [AddCommGroup V] [AddCommGroup A] [AddCommGroup B]
    (g : V →+ A) (f : V →+ B) :
    (∀ x, ∃ y, g y = g x ∧ f y = 0) ↔
    (∀ x, ∃ y, g y = 0 ∧ f y = f x) := by
  constructor
  · intro h x
    obtain ⟨y, hg, hf⟩ := h x
    exact ⟨x-y, by rw [map_sub, hg, sub_self], by rw [map_sub, hf, sub_zero]⟩
  · intro h x
    obtain ⟨y, hg, hf⟩ := h x
    exact ⟨x-y, by rw [map_sub, hg, sub_zero], by rw [map_sub, hf, sub_self]⟩

theorem reserve {V A B : Type*}
    [AddCommGroup V] [AddCommGroup A] [AddCommGroup B]
    (g : V →+ A) (f : V →+ B)
    (h : ∀ z, ∃ y, g y = 0 ∧ f y = z) (x : V) :
    ∃ y, g y = g x ∧ f y = 0 := by
  exact (correction g f).mpr (fun v => h (f v)) x

theorem localElimination {V A B U : Type*}
    [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
    (g : V →+ A) (f : V →+ B)
    (c : A →+ U) (d : B →+ U)
    (hg : ∀ z, ∃ x, g x = z ∧ f x = 0)
    (hf : ∀ z, ∃ x, g x = 0 ∧ f x = z)
    (h : ∀ x, c (g x) + d (f x) = 0) :
    (∀ a, c a = 0) ∧ (∀ b, d b = 0) := by
  constructor
  · intro a
    obtain ⟨x, hx, hy⟩ := hg a
    simpa only [hx, hy, map_zero, add_zero] using h x
  · intro b
    obtain ⟨x, hx, hy⟩ := hf b
    simpa only [hx, hy, map_zero, zero_add] using h x

theorem shiftedColumn {R : Type*} [CommRing R] (x y endCoeff t : R) :
    (x*y-(x^128+1)*endCoeff)*t=x*(y*t)-(x^128+1)*(endCoeff*t) := by ring

theorem injectiveShift {K : Type*} [Field K] (a b x y : K)
    (ha : a ≠ 0) (h : a*x+b=a*y+b) : x=y :=
  mul_left_cancel₀ ha (add_right_cancel h)

theorem countGap (k m : ℕ) (h : 8*k+1 ≤ m) : 4096*k + 512 ≤ 512*m := by
  omega

theorem exceptionBudget (mass cost d : ℝ) (hd : 0 < d)
    (hc : cost ≤ 1001/1000) (h : mass ≤ (64+18)*cost/(2^7*d)) :
    mass < 1/d := by
  refine lt_of_le_of_lt h ?_
  rw [← div_div]
  apply div_lt_div_of_pos_right _ hd
  linarith

theorem pairPrice (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem planeBudget (w u h c : ℝ) (he : 1024*h = w+u+2*c)
    (hc : 22*c ≤ w+121*u) :
    u+h ≤ (1+12/1024)*u + 12*w/(11*1024) := by
  linarith

theorem jointProbability (raw partials planes retries aux bad : ℝ)
    (hr : raw ≤ 3250/1000000) (hp : partials ≤ 1464/1000000)
    (hu : planes ≤ 129/1000000) (hl : retries ≤ 3/1000000)
    (ha : aux ≤ 1/2^74)
    (total : bad ≤ raw+partials+planes+retries+aux) :
    1-bad > 995/1000 := by linarith

end AkitaDense
#print axioms AkitaDense.correction
#print axioms AkitaDense.reserve
#print axioms AkitaDense.localElimination
#print axioms AkitaDense.shiftedColumn
#print axioms AkitaDense.injectiveShift
#print axioms AkitaDense.countGap
#print axioms AkitaDense.exceptionBudget
#print axioms AkitaDense.pairPrice
#print axioms AkitaDense.planeBudget
#print axioms AkitaDense.jointProbability
