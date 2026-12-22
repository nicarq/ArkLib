import Pool.DigitShear
import Pool.AffineMaskRows

namespace PooledCost.CubeAverage

open PrefixPhase AffineMaskRows

variable {U H : Type} [AddCommGroup U] [AddCommGroup H] [Fintype U] [Fintype H]

theorem shift (w : U → ℝ) (p : H → ℝ) (f : U → ℂ)
    (nonneg : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1) (constant : ∀ u v, w u = w v)
    (mass : ∑ i, p i = 1) (uniform : ∀ i j, p i = p j) (a : H →+ U) :
    power (avg w f) ≤ ∑ h, p h * (avg w (derivative f (a h))).re := by
  let s := fun i : H => Equiv.addRight (a i)
  have act (i : H) (u : U) : s i u = u + a i := rfl
  have comp (i j : H) (u : U) : s (i-j) (s j u) = s i u := by
    simp only [act, map_sub]
    abel
  have bound := DigitShear.difference w p s (fun i u => constant _ u)
    nonneg total mass uniform comp f
  simpa only [act, avg, paired, derivative, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] using bound

omit [AddCommGroup H] in
theorem square_step (p : H → ℝ) (g : H → ℂ) (pos : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (x : ℝ) (hx : 0 ≤ x)
    (h : x ≤ ∑ i, p i * (g i).re) :
    x^2 ≤ ∑ i, p i * power (g i) := by
  refine (pow_le_pow_left₀ hx h 2).trans ?_
  refine (real_average p (fun i => (g i).re) pos mass).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg (g i).im)) (pos i)

theorem cube (w : U → ℝ) (p : H → ℝ) (f : U → ℂ)
    (nonneg : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1) (constant : ∀ u v, w u = w v)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (uniform : ∀ i j, p i = p j)
    (a b c : H →+ U) :
    power (avg w f) ^ 4 ≤ ∑ i, p i * (∑ j, p j * (∑ k, p k *
      (avg w (derivative (derivative (derivative f (a i)) (b j)) (c k))).re)) := by
  let g (i : H) := derivative f (a i)
  have first : power (avg w f) ^ 2 ≤ ∑ i, p i * power (avg w (g i)) :=
    square_step p (fun i => avg w (g i)) pos mass _
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (shift w p f nonneg total constant mass uniform a)
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) first 2).trans ?_
  refine (real_average p (fun i => power (avg w (g i))) pos mass).trans ?_
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (pos i)
  refine (square_step p (fun j => avg w (derivative (g i) (b j))) pos mass _
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (shift w p (g i) nonneg total constant mass uniform b)).trans ?_
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (shift w p (derivative (g i) (b j)) nonneg total constant mass uniform c) (pos j)

omit [Fintype U] in
theorem cancellation (f : U → ℂ) (a b c : U)
    (affine : ∀ x, derivative (derivative f a) b x = 1) (x : U) :
    derivative (derivative (derivative f a) b) c x = 1 := by
  rw [derivative, affine, affine, map_one, mul_one]

end PooledCost.CubeAverage
