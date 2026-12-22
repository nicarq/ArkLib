import Pool.ChosenFiber
import Pool.PairClasses

namespace PooledCost.OpeningTranslation

variable {U B : Type} [Fintype U] [Fintype B] [AddGroup B]

omit [AddGroup B] [Fintype B] in
theorem cancel [DecidableEq B] (value : U → B) (bad : Finset B) (f phase : U → ℂ)
    (e : Equiv.Perm U) (same : ∀ u, value (e u) = value u)
    (constant : ∀ u, phase (e u) = phase u)
    (active : ∀ u, value u ∉ bad → phase u ≠ 1)
    (action : ∀ u, value u ∉ bad → f (e u) = phase u * f u) :
    ∑ u, f u = ∑ u, if value u ∈ bad then f u else 0 := by
  classical
  let g (u : U) := if value u ∈ bad then (0 : ℂ) else f u / (phase u - 1)
  have term (u : U) : f u - (if value u ∈ bad then f u else 0) = g (e u) - g u := by
    by_cases h : value u ∈ bad
    · simp [g, same, h]
    simp only [g, same, constant, ite_eq_right h, action u h, sub_zero]
    have hn : phase u - 1 ≠ 0 := sub_ne_zero.mpr (active u h)
    rw [← sub_div, ← sub_one_mul, mul_comm (phase u - 1), mul_div_cancel_right₀ _ hn]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp e g, sub_self]

theorem count (value : U → B) (bad : Finset B) (f phase : U → ℂ)
    (move : B → Equiv.Perm U) (translate : ∀ b u, value (move b u) = b + value u)
    (e : Equiv.Perm U) (same : ∀ u, value (e u) = value u)
    (constant : ∀ u, phase (e u) = phase u)
    (active : ∀ u, value u ∉ bad → phase u ≠ 1)
    (action : ∀ u, value u ∉ bad → f (e u) = phase u * f u)
    (bounded : ∀ u, (f u).re ≤ 1) :
    (Fintype.card B : ℝ) * (∑ u, f u).re ≤ bad.card * (Fintype.card U : ℝ) := by
  classical
  let q (b : B) (_ : U) := if b ∈ bad then (1 : ℝ) else 0
  have transfer := ChosenFiber.replace value q (fun _ => move) (fun _ _ _ => rfl)
    (fun _ d u _ => translate d u)
  rw [cancel value bad f phase e same constant active action, Complex.re_sum]
  refine le_trans (b := (Fintype.card B : ℝ) * ∑ u, q (value u) u) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h : value u ∈ bad <;> simp [q, h, bounded]
  rw [transfer, Finset.sum_comm]
  have hit : Finset.univ.filter (fun b => b ∈ bad) = bad := by ext; simp
  simp only [q, ← Finset.sum_filter, hit, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one]
  exact le_of_eq (mul_comm _ _)

theorem loss :
    ((4294967197 : ℕ)^256 + (9^146)^7 * 4294967197^12) * (2^170)^2 <
       4294967197^256 * 4294967197^12 := by
  decide

theorem prefixFee (p y x bad : ℚ) (retry :
    p ≤ 2307/10^9 + (200/199) * (1/65536 + x + y))
    (price : y ≤ 614555/10^9 + (1000421/10^6) * bad)
    (response : x ≤ 1735453/10^9) :
    p ≤ 2379460/10^9 + (1000421/995000) * bad := by
  linarith only [retry, price, response]

end PooledCost.OpeningTranslation
