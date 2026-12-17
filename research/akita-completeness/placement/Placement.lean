import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

namespace AkitaPlacement

theorem packedProjection {K : Type*} [Field K] (i a b c d : K) (hi : i*i = -1) :
    (a + d) + i * (b - c) = (a + i*b) - i * (c + i*d) := by
  linear_combination d * hi

theorem recoverProjection {K : Type*} [Field K] (i x y : K) (hi : i*i = -1) :
    x - i*y + i*(y - i*x) = 2*x := by
  linear_combination -x * hi

theorem normZero {K : Type*} [Field K] (i a b : K) (hi : i*i = -1)
    (h : a + i*b = 0) : a^2 + b^2 = 0 := by
  linear_combination (a - i*b) * h + b^2 * hi

theorem triangularCard {S D K : Type*} [Fintype S] {n d : ℕ}
    (x : S → Fin n → D) (hx : Function.Injective x)
    (enc : D → K) (he : Function.Injective enc)
    [AddCommGroup K] (shift : S → Fin n → K) (code : S → Fin d → Fin 256)
    (prior : ∀ s t j, (∀ k < j, x s k = x t k) → shift s j = shift t j)
    (pivots : ∀ s t j, code s = code t →
      (∀ k < j, enc (x s k) + shift s k = enc (x t k) + shift t k) →
      enc (x s j) + shift s j = enc (x t j) + shift t j) :
    Fintype.card S ≤ 256 ^ d := by
  have hcode : Function.Injective code := by
    intro s t hst
    have hh : ∀ m : ℕ, ∀ j : Fin n, j.val < m → x s j = x t j := by
      intro m
      induction m with
      | zero => exact fun j h ↦ (Nat.not_lt_zero _ h).elim
      | succ m ih =>
        intro j hj
        have prev : ∀ k < j, x s k = x t k :=
          fun k hk ↦ ih k (lt_of_lt_of_le hk (Nat.le_of_lt_succ hj))
        have eq := pivots s t j hst (by
          intro k hk
          rw [prev k hk, prior s t k (fun l hl ↦ prev l (lt_trans hl hk))])
        rw [prior s t j prev] at eq
        exact he (add_right_cancel eq)
    exact hx (funext fun j ↦ hh n j j.isLt)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hcode

theorem dualPairing {K : Type*} [Field K] {F : Type*} [Zero F]
    (f : K → F) (hf : ∃ t, f t ≠ 0) (x : K) (hx : x ≠ 0) :
    ∃ y, f (x * y) ≠ 0 := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨t / x, by rwa [mul_div_cancel₀ t hx]⟩

theorem shiftSeparation {K : Type*} [Field K] (htwo : (2 : K) ≠ 0)
    (i : K) (hi : i*i = -1) (a : ℕ → K)
    (hwrap : a 0 = i * (-(i * a 15)))
    (hstep : ∀ k < 15, a (k+1) = i * (i * a k)) :
    ∀ k < 16, a k = 0 := by
  have hs : ∀ k < 16, a k = (-1)^k * a 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < 15 := Nat.lt_of_succ_lt_succ hk
      rw [hstep k hk', ← mul_assoc, hi, ih (Nat.lt_succ_of_lt hk'), pow_succ]
      ring
  have hw : a 0 = a 15 := by rw [hwrap, mul_neg, ← mul_assoc, hi, neg_one_mul, neg_neg]
  have hz : 2 * a 0 = 0 := by
    have h := hs 15 (by decide)
    rw [← hw] at h
    linear_combination h
  intro k hk
  rw [hs k hk, (mul_eq_zero.mp hz).resolve_left htwo, mul_zero]

theorem sumOfPivotBounds (t v w r : ℕ) (hw : v ≤ t + w)
    (hr : 2*r + t ≤ 2*v) : 2*r ≤ t + 2*w := by
  omega

#print axioms shiftSeparation
#print axioms sumOfPivotBounds
#print axioms packedProjection
#print axioms recoverProjection
#print axioms normZero
#print axioms triangularCard
#print axioms dualPairing

end AkitaPlacement
