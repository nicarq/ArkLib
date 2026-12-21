import Pool.ClimbPoint
import Pool.CenteredMajorant

namespace PooledCost.ClimbA

theorem bound_225199389 : Goal 225199389 := by
  apply ClimbB.centered_majorant
  intro m d hm hd
  let t : ℚ := 225199389 / 10 ^ 9
  let c : ℚ := 37 / 15000
  change ∃ L : ℚ, ∀ x : ℚ, 0 ≤ x + m →
    d * max (x - d) 0 ≤ t * x ^ 2 + L * x + c * (m + d) * d
  rcases le_total m (97 / 1000 * (m + d)) with lo | hi
  · rcases hm.eq_or_lt with h | h
    · subst m
      refine ⟨d, fun x hx => ?_⟩
      have bound : max (x - d) 0 ≤ x := max_le (by linarith) (by linarith)
      dsimp [t, c]
      linarith only [mul_le_mul_of_nonneg_left bound hd.le, sq_nonneg x, sq_nonneg d]
    let L := t * m + c * (m + d) * d / m
    refine ⟨L, fun x hx => ?_⟩
    have tilt : m * L = t * m ^ 2 + c * (m + d) * d := by
      unfold L
      rw [mul_add, mul_div_cancel₀ _ h.ne']
      ring
    have q := pointwise (m + d) m (x + m) h lo hx
    rw [add_sub_cancel_left, show x + m - (m + d) = x - d by ring] at q
    apply le_of_mul_le_mul_left _ h
    have tx := congrArg (fun y : ℚ => y * x) tilt
    dsimp [c, t] at q tx ⊢
    linarith only [q, tx]
  · let L := (1 / 2 - 2 * t) * d
    refine ⟨L, fun x _ => ?_⟩
    have budget : L ^ 2 ≤ 4 * t * c * (m + d) * d := by
      dsimp [L, t, c]
      linarith only [mul_le_mul_of_nonneg_right hi hd.le, sq_nonneg d]
    rcases le_total x d with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      have hs := sq_nonneg (2 * t * x + L)
      dsimp [L, t, c] at budget hs ⊢
      linarith only [budget, hs]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have hs := sq_nonneg (2 * t * x + L - d)
      dsimp [L, t, c] at budget hs ⊢
      linarith only [budget, hs]

end PooledCost.ClimbA
