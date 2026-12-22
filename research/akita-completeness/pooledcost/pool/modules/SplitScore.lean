import Pool.ProposalSeries

namespace PooledCost.SplitScore

def correction (u v p : ℚ) :=
  (max (u - p) 0 + max (v - p) 0 - max (u + v - 2 * p) 0) / 2

theorem ordered (u v p m : ℚ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 2 * m = u + v) :
    0 ≤ correction u v p ∧
    2 * correction u v p * m ≤ p * (m - u) ∧
    2 * correction u v p * (1 - m) ≤ (1 - p) * (m - u) := by
  have base : 0 ≤ m - u := by linarith
  rcases le_total p u with h | h
  · have hz : correction u v p = 0 := by
      rw [correction, max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]
      ring
    rw [hz]
    exact ⟨le_rfl, by simpa using mul_nonneg hp base,
      by simpa using mul_nonneg (sub_nonneg.mpr hp') base⟩
  rcases le_total v p with h' | h'
  · have hz : correction u v p = 0 := by
      rw [correction, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    rw [hz]
    exact ⟨le_rfl, by simpa using mul_nonneg hp base,
      by simpa using mul_nonneg (sub_nonneg.mpr hp') base⟩
  rw [correction, max_eq_right (by linarith), max_eq_left (by linarith)]
  rcases le_total p m with t | t
  · rw [max_eq_left (by linarith)]
    have a := mul_nonneg (sub_nonneg.mpr t) hu
    have b := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 1 - u by linarith)
    refine ⟨by linarith, ?_, ?_⟩ <;> linarith [congrArg (fun x => m * x) hm]
  · rw [max_eq_right (by linarith)]
    have a := mul_nonneg (sub_nonneg.mpr t) (hu.trans huv)
    have b := mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr hv)
    refine ⟨by linarith, ?_, ?_⟩ <;> linarith [congrArg (fun x => p * x) hm]

theorem pointwise (u v p m : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 2 * m = u + v) :
    0 ≤ correction u v p ∧
    4 * (correction u v p)^2 * (m * (1 - m)) ≤ p * (1 - p) * (u - m)^2 := by
  suffices h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → 2 * m = a + b →
      0 ≤ correction a b p ∧
      4 * (correction a b p)^2 * (m * (1 - m)) ≤ p * (1 - p) * (a - m)^2 by
    rcases le_total u v with h' | h'
    · exact h u v hu h' hv' hm
    · have hc : correction u v p = correction v u p := by
        simp only [correction, add_comm]
      have hd : (u - m)^2 = (v - m)^2 := by
        rw [show u - m = -(v - m) by linarith, neg_sq]
      rw [hc, hd]
      exact h v u hv h' hu' (by linarith)
  intro a b ha hab hb h'
  obtain ⟨hc, hl, hr⟩ := ordered a b p m ha hab hb hp hp' h'
  have hs := mul_le_mul hl hr
    (mul_nonneg (mul_nonneg (by norm_num) hc) (show 0 ≤ 1 - m by linarith))
    (mul_nonneg hp (show 0 ≤ m - a by linarith))
  exact ⟨hc, by linarith only [hs]⟩

theorem split_average {n : ℕ} (w : Raw n) (u v : Fin n → ℚ) (p m N : ℚ)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, v i ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : ∀ i, 2 * m = u i + v i)
    (hN : 1 ≤ N) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hvar : (N - 1) * mean w (fun i => (u i - m)^2) ≤ m * (1 - m)) :
    4 * (N - 1) * mean w (fun i => (correction (u i) (v i) p)^2) ≤ p * (1 - p) := by
  have h : (4 * (m * (1 - m))) * mean w (fun i => (correction (u i) (v i) p)^2) ≤
      p * (1 - p) * mean w (fun i => (u i - m)^2) := by
    rw [← Independent.mean_scale, ← Independent.mean_scale]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    linarith only [(pointwise _ _ _ _ (hu i) (hu' i) (hv i) (hv' i) hp hp' (hm i)).2]
  apply le_of_mul_le_mul_left _ (mul_pos hm₀ (sub_pos.mpr hm₁))
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hN),
    mul_le_mul_of_nonneg_left hvar (mul_nonneg hp (sub_nonneg.mpr hp'))]

end PooledCost.SplitScore
