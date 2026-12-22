import Pool.Guard
import Pool.IndicatorAverage

namespace PooledCost.LocalPrice

variable {n k : ℕ}

theorem gate_piece (w : Raw n) (gate x : Fin n → ℚ) (z : ℚ)
    (lo : ∀ i, 0 ≤ gate i) (hi : ∀ i, gate i ≤ 1) :
    mean w (fun i => gate i * x i) ≤
      mean w gate * z + mean w (fun i => max (x i - z) 0) := by
  unfold mean
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
  rw [← sub_le_iff_le_add', ← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (lo i)).trans
    (mul_le_of_le_one_left (le_max_right _ _) (hi i))

theorem common_gate (w : Raw n) (charge : Fin n → ℚ) (x : Fin k → Fin n → ℚ)
    (quote : Fin k → ℚ → ℚ) (a cap q : ℚ)
    (price : ∀ i, charge i ≤ max ((∑ j, x j i) - a) 0)
    (ceiling : ∀ i, charge i ≤ cap)
    (comparison : ∀ j z, mean w (fun i => max (x j i - z) 0) ≤ quote j z)
    (bound : ∀ p : ℚ, 0 ≤ p → p ≤ 1 →
      p * cap ≤ q ∨ ∃ z : Fin k → ℚ,
        (∑ j, (p * z j + quote j (z j))) - p * a ≤ q) :
    mean w charge ≤ q := by
  let gate : Fin n → ℚ := fun i => if 0 < charge i then 1 else 0
  have lo : ∀ i, 0 ≤ gate i := by intro i; unfold gate; split <;> norm_num
  have hi : ∀ i, gate i ≤ 1 := by intro i; unfold gate; split <;> norm_num
  have hl : 0 ≤ mean w gate := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (lo i)
  have hu : mean w gate ≤ 1 := by
    refine le_trans ?_ (Independent.mean_const w 1).le
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (w.nonneg i)
  rcases bound _ hl hu with hc | ⟨z, hz⟩
  · refine le_trans ?_ hc
    unfold mean
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    unfold gate
    split
    · rw [one_mul]; exact ceiling i
    · rw [zero_mul]; exact le_of_not_gt (by assumption)
  have hp : ∀ i, charge i ≤ gate i * ((∑ j, x j i) - a) := by
    intro i
    unfold gate
    split
    · rename_i hi
      rw [one_mul]
      exact (le_max_iff.mp (price i)).resolve_right (not_le.mpr hi)
    · rw [zero_mul]; exact le_of_not_gt (by assumption)
  calc
    _ ≤ mean w (fun i => gate i * ((∑ j, x j i) - a)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (w.nonneg i)
    _ = (∑ j, mean w (fun i => gate i * x j i)) - mean w gate * a := by
      simp only [mean, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_mul,
        mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := le_trans (sub_le_sub (Finset.sum_le_sum fun j _ =>
      (gate_piece w gate (x j) (z j) lo hi).trans
        (add_le_add le_rfl (comparison j (z j)))) le_rfl) hz

end PooledCost.LocalPrice
