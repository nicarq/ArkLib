import Pool.ProposalSeries

namespace PooledCost.CycleScore

def least (s : ℕ → ℚ) (i : ℕ) : ℕ → ℚ
  | 0 => s i
  | n + 1 => min (s i) (least s (i + 1) n)

theorem include_last (s : ℕ → ℚ) (i n : ℕ) :
    least s i (n+1) = min (least s i n) (s (i+n+1)) := by
  induction n generalizing i with
  | zero => simp [least]
  | succ n ih =>
    rw [least, ih, ← min_assoc, ← least]
    rw [show i + 1 + n + 1 = i + (n+1) + 1 by omega]

theorem shift (s : ℕ → ℚ) (n : ℕ) (z : ℚ)
    (h : ∀ i, s (i+n+1) = s i + z) (i a : ℕ) :
    least s (i+n+1) a = least s i a + z := by
  induction a generalizing i with
  | zero => simpa [least] using h i
  | succ a ih =>
    rw [least, least, h, show i + n + 1 + 1 = i + 1 + n + 1 by omega, ih]
    rcases le_total (s i) (least s (i+1) a) with h' | h'
    · rw [min_eq_left (by linarith), min_eq_left h']
    · rw [min_eq_right (by linarith), min_eq_right h']

theorem cyclic (s : ℕ → ℚ) (n : ℕ) (z : ℚ)
    (h : ∀ i, s (i+n+1) = s i + z) :
    ∑ i ∈ Finset.range (n+1), max (least s (i+1) n - s i) 0 = max z 0 := by
  rcases le_total 0 z with hz | hz
  · have step : ∀ i, max (least s (i+1) n - s i) 0 =
        least s (i+1) n - least s i n := by
      intro i
      have eq := include_last s i n
      rw [least, h] at eq
      have low : least s i n ≤ s i := by
        cases n <;> simp [least]
      rw [min_eq_left (show least s i n ≤ s i + z by linarith)] at eq
      rw [← eq]
      rcases le_total (s i) (least s (i+1) n) with h' | h'
      · rw [min_eq_left h', max_eq_left (by linarith)]
      · rw [min_eq_right h', max_eq_right (by linarith), sub_self]
    have telescopes : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, (least s (i+1) n - least s i n) =
          least s k n - least s 0 n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    simp only [step]
    have span := shift s n z h 0 n
    rw [zero_add] at span
    rw [telescopes, span, max_eq_left hz]
    ring
  · rw [max_eq_right hz]
    apply Finset.sum_eq_zero
    intro i _
    apply max_eq_right
    have low : least s (i+1) n ≤ s (i+n+1) := by
      cases n with
      | zero => simp [least]
      | succ k =>
        rw [include_last, show i+1+k+1 = i+(k+1)+1 by omega]
        exact min_le_right _ _
    rw [h] at low
    linarith

theorem average {k : ℕ} (w : Raw k) (s : Fin k → ℕ → ℚ) (n : ℕ) (z : Fin k → ℚ)
    (h : ∀ j i, s j (i+n+1) = s j i + z j)
    (rot : ∀ i, i < n+1 →
      mean w (fun j => max (least (s j) (i+1) n - s j i) 0) =
        mean w (fun j => max (least (s j) 1 n - s j 0) 0)) :
    ((n : ℚ) + 1) * mean w (fun j => max (least (s j) 1 n - s j 0) 0) =
      mean w (fun j => max (z j) 0) := by
  calc
    _ = ∑ i ∈ Finset.range (n+1),
        mean w (fun j => max (least (s j) (i+1) n - s j i) 0) := by
      rw [Finset.sum_congr rfl (fun i hi => rot i (Finset.mem_range.mp hi))]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      unfold mean
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, cyclic _ _ _ (h j)]

end PooledCost.CycleScore
