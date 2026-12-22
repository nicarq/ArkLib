import Pool.RetryGate

namespace PooledCost.LaneRisk

open Independent EventPlanes

variable {n : ℕ}

theorem line (x b : ℚ) (hx : 0 ≤ x) (h : x ≤ b) (m : ℕ) :
    b * ((1+x)^m - 1) ≤ x * ((1+b)^m - 1) := by
  have hb := hx.trans h
  induction m with
  | zero => simp
  | succ m ih =>
    have q := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by linarith)
    have g := one_le_pow₀ (show 1 ≤ 1 + b by linarith) (n := m)
    rw [pow_succ,pow_succ]
    have z := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h)) (sub_nonneg.mpr g)
    linarith only [q,z]

theorem product (u : Fin 16 → ℚ) (x : ℚ) (hx : 0 ≤ x) (h : x ≤ 1/5)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ x) :
    ∏ i, (1+u i) - 1 ≤ 88 * x := by
  have t : ∏ i, (1+u i) ≤ (1+x)^16 := by
    have grow : ∀ s : Finset (Fin 16), ∏ i ∈ s, (1+u i) ≤ (1+x)^s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', mul_comm]
        have v := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hu i))
        have a : 1 + u i ≤ 1 + x := by linarith only [hu' i]
        rw [mul_comm]
        exact v.trans (mul_le_mul_of_nonneg_right a (by positivity))
    simpa using grow Finset.univ
  linarith only [line x (1/5) hx h 16, t, hx]

theorem integrated (w : Raw n) (d : Fin n → ℚ) (u : Fin n → Fin 16 → ℚ)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i j, 0 ≤ u i j) (hu' : ∀ i j, u i j ≤ d i)
    (bound : mean w d ≤ 125/10^8) :
    mean w (fun i => if d i ≤ 1/5 then (∏ j, (1+u i j)) - 1 else 0) ≤ (11/1000)^2 := by
  calc
    _ ≤ mean w (fun i => 88 * d i) := by
      apply average_le
      intro i
      split
      · exact product (u i) (d i) (hd i) ‹_› (hu i) (hu' i)
      · exact mul_nonneg (by norm_num) (hd i)
    _ ≤ _ := by rw [mean_scale]; linarith only [bound]

theorem exceptional (w : Raw n) (d : Fin n → ℚ) (hd : ∀ i, 0 ≤ d i)
    (bound : mean w d ≤ 125/10^8) :
    16 * mean w (fun i => if d i ≤ 1/5 then 0 else 1) ≤ 1/10000 := by
  have test : mean w (fun i => if d i ≤ 1/5 then 0 else 1) ≤
      mean w (fun i => 5 * d i) := by
    apply average_le
    intro i
    split
    · exact mul_nonneg (by norm_num) (hd i)
    · rename_i h
      linarith only [h]
  rw [mean_scale] at test
  linarith only [test,bound]

end PooledCost.LaneRisk
