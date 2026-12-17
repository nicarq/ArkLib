import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset
namespace AkitaSuffix

theorem centeredFiber {Y : Type*} (s : Finset Y) (p : Y → ℝ) (m u : ℝ)
    (hp : ∑ y ∈ s, p y = m) (hu : (s.card : ℝ) * u = 1) :
    (∑ y ∈ s, (p y - m*u)^2) = (∑ y ∈ s, (p y)^2) - m^2*u := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    hp, sum_const, nsmul_eq_mul]
  nlinarith only [congrArg (fun v : ℝ => v * (m^2*u)) hu]

theorem l1FromSquares {I : Type*} (s : Finset I) (d : I → ℝ) (v : ℝ)
    (hv : ∑ i ∈ s, (d i)^2 ≤ v) :
    (∑ i ∈ s, |d i|)^2 ≤ (s.card : ℝ) * v := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |d i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

theorem fiberHash {A L Y : Type*} (a : Finset A) (l : Finset L) (s : Finset Y)
    (p : A → L → Y → ℝ) (m : L → ℝ) (u v : ℝ)
    (hp : ∀ i x, ∑ y ∈ s, p i x y = m x)
    (hu : (s.card : ℝ) * u = 1)
    (hc : (∑ i ∈ a, ∑ x ∈ l, ∑ y ∈ s, (p i x y)^2) ≤
      (a.card : ℝ) * ((∑ x ∈ l, (m x)^2*u) + v)) :
    (∑ i ∈ a, ∑ x ∈ l, ∑ y ∈ s, |p i x y - m x*u|)^2 ≤
      (a.card : ℝ) * l.card * s.card * (a.card * v) := by
  let d : (A × L) × Y → ℝ := fun z => p z.1.1 z.1.2 z.2 - m z.1.2*u
  have h : (∑ z ∈ (a ×ˢ l) ×ˢ s, (d z)^2) ≤ (a.card : ℝ)*v := by
    simp only [sum_product, d]
    simp_rw [fun i x => centeredFiber s (p i x) (m x) u (hp i x) hu]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  have hb := l1FromSquares _ d _ h
  simpa only [sum_product, d, card_product, Nat.cast_mul] using hb

theorem shiftBound {I : Type*} (s : Finset I) (p q f : I → ℝ) (B e : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ s, |f i| ≤ B)
    (he : ∑ i ∈ s, |p i - q i| ≤ e) :
    (∑ i ∈ s, p i * f i) ≤ (∑ i ∈ s, q i * f i) + e * B := by
  have hb : (∑ i ∈ s, (p i - q i)*f i) ≤ (∑ i ∈ s, |p i - q i|)*B := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  simp only [sub_mul, sum_sub_distrib] at hb
  linarith [mul_le_mul_of_nonneg_right he hB]

theorem ratioWitness {K : Type*} [Field K] (x y z w : K) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    let a := 1 / y
    let b := 1 / x
    let d := z * (a*b*w)
    1/b = x ∧ 1/a = y ∧ d/(a*b*w) = z := by
  dsimp
  exact ⟨by field_simp, by field_simp, by field_simp⟩

theorem budget (x h c v : ℕ) (hx : x ≤ 15260000) (hh : h ≤ 1300000)
    (hc : c ≤ 49152) (hv : v ≤ 8340848) :
    x + h + c + v ≤ 24950000 := by omega

#print axioms centeredFiber
#print axioms l1FromSquares
#print axioms fiberHash
#print axioms shiftBound
#print axioms ratioWitness
#print axioms budget

end AkitaSuffix
