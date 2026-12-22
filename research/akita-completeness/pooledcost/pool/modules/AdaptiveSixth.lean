import Pool.PointBox

namespace PooledCost.AdaptiveSixth

open PrefixPhase

variable {I B : Type} [Fintype I] [Fintype B]

theorem cube (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, w i * x i)^3 ≤ ∑ i, w i * x i^3 := by
  let a := ∑ i, w i * x i
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hx i))
  have step (i : I) : (3*a^2)*(w i*x i) ≤ w i*x i^3 + (2*a^3)*w i := by
    have t := mul_nonneg (hw i) (mul_nonneg (sq_nonneg (x i - a))
      (add_nonneg (hx i) (add_nonneg ha ha)))
    linarith only [t]
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h] at t
  change (3*a^2)*a ≤ _ at t
  change a^3 ≤ _
  linarith only [t]

theorem adaptive (w : I → ℝ) (pick : I → B) (g : B → I → ℂ) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (cap : ∀ b, ∑ i, w i * power (g b i)^3 ≤ d) :
    power (avg w (fun i => g (pick i) i)) ^ 3 ≤ Fintype.card B * d := by
  have pos (v : ℂ) : 0 ≤ power v := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (pow_le_pow_left₀ (pos _) (PointBox.average w _ hw h) 3).trans ?_
  refine (cube w _ hw h (fun i => pos _)).trans ?_
  exact SuffixChoice.adaptive w pick (fun b i => power (g b i)^3) d hw
    (fun _ _ => pow_nonneg (pos _) _) cap

end PooledCost.AdaptiveSixth
