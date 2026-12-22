import Pool.HalvedComponent
import Mathlib.Tactic.LinearCombination

namespace PooledCost.ScalarConflict

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem relation (a b : F) (f g : V →ₗ[F] F)
    (hit : ∀ x y, a • x + b • y = 0 → f x + g y = 0) :
    ∃ c d : F, (c ≠ 0 ∨ d ≠ 0) ∧
      (∀ x : V, a • (c • x) + b • (d • x) = 0) ∧
      (∀ x : V, c * f x + d * g x = 0) := by
  have choose : ∃ c d : F, (c ≠ 0 ∨ d ≠ 0) ∧ a*c + b*d = 0 := by
    by_cases z : a = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [z]⟩
    exact ⟨b,-a,Or.inr (neg_ne_zero.mpr z),by ring⟩
  obtain ⟨c, d, pos, eq⟩ := choose
  have vanish (x : V) : a • (c • x) + b • (d • x) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul, eq, zero_smul]
  refine ⟨c, d, pos, vanish, ?_⟩
  intro x
  simpa only [map_smul, smul_eq_mul] using hit (c • x) (d • x) (vanish x)

theorem recompose {I : Type} [Fintype I] (a b : F) (x y : I → F) (weight : I → F)
    (perDigit : ∀ i, a * x i + b * y i = 0) :
    a * (∑ i, weight i * x i) + b * (∑ i, weight i * y i) = 0 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  linear_combination weight i * perDigit i

theorem correct (s t : F) (h : t ≠ 0) (x : V) :
    s • x + t • (-(s / t) • x) = 0 := by
  rw [smul_smul, ← add_smul, mul_neg, mul_div_cancel₀ _ h, add_neg_cancel, zero_smul]

theorem cost (p bad : ℚ)
    (upper : p ≤ 2379460/10^9 + 200/199 * (701/10^9 + 1000421/10^6 * bad)) :
    p ≤ 2380165/10^9 + 1000421/995000 * bad := by
  linarith only [upper]

end PooledCost.ScalarConflict
