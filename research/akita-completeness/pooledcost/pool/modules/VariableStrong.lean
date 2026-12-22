import Pool.VariableFee

namespace PooledCost.VariableStrong

open PooledCost.VariableFee

variable {n m : ℕ}

structure Fits (w : Raw n) (W U : Fin n → Fin m → ℚ) (T : Fin n → ℚ) : Prop where
  hw : ∀ i j, 0 ≤ W i j
  hu : ∀ i j, 0 ≤ U i j
  hW : ∀ i, ∑ j, W i j ≤ 850 * 10 ^ 9
  ht : ∀ i, ∑ j, W i j * fee (U i j) ≤ (∑ j, W i j) * T i
  full : 3074 * 10 ^ 12 ≤ mean w (fun i => margin (W i) (U i))
  restricted : mean w (fun i => hit (T i)) ≤ 51 / 1000 →
    33 * 10 ^ 12 ≤ mean w (fun i => kept (T i) (margin (W i) (U i)))

variable {w : Raw n} {W U : Fin n → Fin m → ℚ} {T : Fin n → ℚ}

theorem nonpositive (f : Fits w W U T) :
    mean w (fun i => kept (T i) (margin (W i) (U i))) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (w.nonneg i)
  dsimp [kept]
  split
  · exact le_rfl
  next hi =>
    apply nonpos_of_mul_nonpos_right _ (show 0 < tangentSlope by norm_num [tangentSlope])
    exact (point _ _ _ (f.hw i) (f.hu i) (f.ht i)).trans
      (mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun j _ => f.hw i j)
        (sub_nonpos.mpr (le_of_not_gt hi)))

theorem scaled (f : Fits w W U T) :
    tangentSlope * mean w (fun i => margin (W i) (U i)) ≤
    850 * 10 ^ 9 * mean w (fun i => max (T i - 1480) 0) := by
  have h : mean w (fun i => tangentSlope * margin (W i) (U i)) ≤
      mean w (fun i => 850 * 10 ^ 9 * max (T i - 1480) 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    exact (point _ _ _ (f.hw i) (f.hu i) (f.ht i)).trans
      ((mul_le_mul_of_nonneg_left (le_max_left _ 0)
        (Finset.sum_nonneg fun j _ => f.hw i j)).trans
        (mul_le_mul_of_nonneg_right (f.hW i) (le_max_right _ _)))
  rw [Independent.mean_scale, Independent.mean_scale] at h
  exact h

theorem estimates (f : Fits w W U T) :
    51 / 1000 < mean w (fun i => hit (T i)) ∧
    109 < mean w (fun i => max (T i - 1480) 0) := by
  constructor
  · by_contra! h
    linarith only [f.restricted h, nonpositive f]
  · have h := scaled f
    norm_num [tangentSlope] at h
    linarith only [h, f.full]

end PooledCost.VariableStrong
