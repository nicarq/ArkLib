import Pool.RetryGate

namespace PooledCost.JointRetry

open Independent EventPlanes

theorem hinge_geometric (N : ℚ) (hN : 0 < N) (z : ℤ) :
    max (N + z : ℚ) 0 ≤ N * ((N + 1)/N) ^ z := by
  have hb : 0 < (N+1) / N := div_pos (by linarith) hN
  refine max_le ?_ (mul_nonneg hN.le (zpow_nonneg hb.le z))
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add₀ hb.ne', zpow_one, ← mul_assoc]
    push_cast at ih ⊢
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hb.le)
    rw [← mul_div_assoc, le_div_iff₀ hN]
    linarith only [Nat.cast_nonneg (α := ℚ) i]
  | pred i ih =>
    rw [sub_eq_add_neg, zpow_add₀ hb.ne', zpow_neg_one,
      ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hb]
    push_cast at ih ⊢
    apply le_trans _ ih
    rw [← mul_div_assoc, div_le_iff₀ hN]
    linarith only [Nat.cast_nonneg (α := ℚ) i]

theorem grid_hinge {n m : ℕ} (w : Raw n) (v : Raw m) (z : Fin m → ℤ)
    (guide : Fin n → ℚ) (N c ρ err gap p : ℚ)
    (hN : 0 < N) (hr : 0 ≤ ρ)
    (transfer : mean w (fun i => max (guide i - (c - N)) 0) ≤
      ρ * mean v (fun i => max (N + z i : ℚ) 0) + err)
    (table : ρ * mean v (fun i => ((N+1)/N) ^ z i) ≤ p)
    (tv : err ≤ p * gap) :
    mean w (fun i => max (guide i - (c - N)) 0) ≤ p * ((c + gap) - (c - N)) := by
  have h := average_le v fun i => hinge_geometric N hN (z i)
  rw [mean_scale] at h
  linarith only [transfer, tv, mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_left table hN.le]

end PooledCost.JointRetry
