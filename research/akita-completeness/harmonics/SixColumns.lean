import Mathlib

open Finset

namespace Harmonic

noncomputable def cubic (x : ℝ) : ℝ :=
  (1000*x-79)*(1000*x-410)*(1000*x-646)/192360060

noncomputable def multiplier (x : ℝ) : ℝ :=
  (1+cubic x)*1000*((1000*x)^2-135*(1000*x)+213284)/192360060

noncomputable def cost (x y : ℝ) : ℝ := cubic x^2 + y*multiplier x

theorem multiplierNonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ multiplier x := by
  have h₀ : 0 ≤ (1000*x)^2-1135*(1000*x)+348284 := by
    linarith only [sq_nonneg (2000*x-1135)]
  have h₁ : 0 ≤ 1+cubic x := by
    unfold cubic
    linarith only [mul_nonneg hx h₀]
  have h₂ : 0 ≤ (1000*x)^2-135*(1000*x)+213284 := by
    linarith only [sq_nonneg (2000*x-135)]
  unfold multiplier
  exact div_nonneg (mul_nonneg (mul_nonneg h₁ (by norm_num)) h₂) (by norm_num)

theorem polynomialIdentity (x : ℝ) : (1-x)*multiplier x = 1-cubic x^2 := by
  unfold multiplier cubic
  ring

theorem priceEnvelope (x y p : ℝ) (hx : 0 ≤ x) (hp : p ≤ 1) (hb : (1-x)*p ≤ y) :
    p ≤ cost x y := by
  have h := mul_le_mul_of_nonneg_right hb (multiplierNonneg x hx)
  rw [mul_right_comm, polynomialIdentity] at h
  unfold cost
  linarith only [h,mul_le_mul_of_nonneg_right hp (sq_nonneg (cubic x))]

noncomputable def expansion (a b : ℕ → ℝ) : ℝ :=
  (437811265123600*a 0 -
   14574947037920000*a 1 +
   168799088456000000*a 2 -
   832452560000000000*a 3 +
   1984793000000000000*a 4 -
   2270000000000000000*a 5 +
   1000000000000000000*a 6 +
   36564581418080000*b 0 +
   51139528456000000*b 1 -
   117659560000000000*b 2 +
   714793000000000000*b 3 -
   1270000000000000000*b 4 +
   1000000000000000000*b 5)/37002392683203600

theorem expansionIdentity (x y : ℝ) :
    cost x y = expansion (fun k ↦ x^k) (fun k ↦ y*x^k) := by
  unfold expansion cost multiplier cubic
  ring

theorem sixColumnLaw {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    cost (∑ i, a i) (∑ i, b i) =
      expansion (fun k ↦ ∑ t : Fin k → ι, ∏ i, a (t i))
        (fun k ↦ ∑ j, ∑ t : Fin k → ι, b j * ∏ i, a (t i)) := by
  rw [expansionIdentity]
  simp_rw [← Finset.mul_sum, ← Fintype.sum_pow, ← Finset.sum_mul]

theorem averagePrice {ι : Type*} [Fintype ι] (x y p w : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, p i ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, (1-x i)*p i ≤ y i) :
    ∑ i, w i*p i ≤ ∑ i, w i*cost (x i) (y i) := by
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (priceEnvelope (x i) (y i) (p i) (hx i) (hp i) (hb i)) (hw i)

end Harmonic
