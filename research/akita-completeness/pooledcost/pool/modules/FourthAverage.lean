import Pool.CubeAverage

namespace PooledCost.FourthAverage

open PrefixPhase AffineMaskRows CubeAverage

variable {U H : Type} [AddCommGroup U] [AddCommGroup H] [Fintype U] [Fintype H]

omit [AddCommGroup H] in
theorem fourth (p : H → ℝ) (g : H → ℝ)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) :
    (∑ i, p i * g i)^4 ≤ ∑ i, p i * g i ^ 4 := by
  simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (real_average p g pos mass) 2).trans
    (real_average p (fun i => g i ^ 2) pos mass)

theorem box (w : U → ℝ) (p : H → ℝ) (f : U → ℂ)
    (nonneg : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1) (constant : ∀ u v, w u = w v)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (uniform : ∀ i j, p i = p j)
    (a b c d : H →+ U) :
    power (avg w f) ^ 8 ≤ ∑ i, p i * (∑ j, p j * (∑ k, p k * (∑ l, p l *
      (avg w (derivative (derivative (derivative (derivative f
        (a i)) (b j)) (c k)) (d l))).re))) := by
  let g (i : H) := derivative f (a i)
  have first : power (avg w f) ^ 2 ≤ ∑ i, p i * power (avg w (g i)) :=
    square_step p (fun i => avg w (g i)) pos mass _
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (shift w p f nonneg total constant mass uniform a)
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) first 4).trans ?_
  refine (fourth p (fun i => power (avg w (g i))) pos mass).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (cube w p (g i) nonneg total constant pos mass uniform b c d) (pos i)

omit [AddCommGroup H] in
theorem localize (w : U → ℝ) (p : H → ℝ) (f : U → ℂ)
    (nonneg : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1) (constant : ∀ u v, w u = w v)
    (mass : ∑ i, p i = 1) (step : H → U) :
    power (avg w f) ≤ ∑ i, ∑ j, p i * p j *
      (avg w (derivative f (step i - step j))).re := by
  let s := fun i : H => Equiv.addRight (step i)
  have act (i : H) (u : U) : s i u = u + step i := rfl
  have h := DigitShear.correlation w p s (fun i u => constant _ u) nonneg total mass f
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have same := DigitShear.preserve w (derivative f (step i - step j)) (s j)
    (fun u => constant _ u)
  rw [← same]
  have move (u : U) : u + step j + (step i - step j) = u + step i := by abel
  simp only [act, avg, paired, derivative, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    move, mul_neg, sub_neg_eq_add]

end PooledCost.FourthAverage
