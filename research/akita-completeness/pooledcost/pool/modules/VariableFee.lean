import Pool.WeightedTail

namespace PooledCost.VariableFee

variable {n m : ℕ}

def base (u : ℚ) : ℚ := 14 + 2424 / 1000000 * u

def fee (u : ℚ) : ℚ :=
  WeightedTail.rate * base u * WeightedTail.high u ^ 3

def tangentSlope : ℚ := 158508031726368207 / 5242880000000000000

theorem tangent (u : ℚ) (hu : 0 ≤ u) :
    1480 + tangentSlope * (u - 213500) ≤ fee u := by
  let x : ℚ := 371 / 100000 * u - 90
  let a : ℚ := 2424 / 3710
  let c : ℚ := 14 + 90 * a
  have h : x ≤ WeightedTail.high u := by
    unfold WeightedTail.high
    dsimp [x]
    linarith only [le_max_left (1286 / 1000000 * u - 104) 0]
  have hc : 0 ≤ x + 1404 := by dsimp [x]; linarith only [hu]
  have hk : 0 ≤ base u := by unfold base; linarith only [hu]
  have mon := mul_nonneg hk (mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ WeightedTail.high u ^ 2 + WeightedTail.high u * x + x ^ 2 by
      linarith only [sq_nonneg (WeightedTail.high u + x), sq_nonneg x,
        sq_nonneg (WeightedTail.high u)]))
  have ht := mul_nonneg (sq_nonneg (x - 702))
    (add_nonneg (mul_nonneg (show 0 ≤ a by norm_num [a])
      (add_nonneg (sq_nonneg (x + 702)) (show (0:ℚ) ≤ 2 * 702 ^ 2 by norm_num)))
      (mul_nonneg (show 0 ≤ c by norm_num [a, c]) hc))
  unfold tangentSlope fee WeightedTail.rate
  dsimp [base, x, c, a] at ht mon ⊢
  linarith only [mon, ht]

def margin (W U : Fin m → ℚ) : ℚ :=
  ∑ j, W j * (U j - 213500)

theorem point (W U : Fin m → ℚ) (T : ℚ)
    (hw : ∀ j, 0 ≤ W j) (hu : ∀ j, 0 ≤ U j)
    (ht : ∑ j, W j * fee (U j) ≤ (∑ j, W j) * T) :
    tangentSlope * margin W U ≤ (∑ j, W j) * (T - 1480) := by
  have h : ∑ j, (1480 * W j + tangentSlope * (W j * (U j - 213500))) ≤
      ∑ j, W j * fee (U j) := by
    apply Finset.sum_le_sum
    intro j _
    linarith only [mul_le_mul_of_nonneg_left (tangent (U j) (hu j)) (hw j)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  unfold margin
  linarith only [h, ht]

def hit (t : ℚ) : ℚ := if 1480 < t then 1 else 0

def kept (t x : ℚ) : ℚ := if 1480 < t then 0 else x

structure Fits (w : Raw n) (W U : Fin n → Fin m → ℚ) (T : Fin n → ℚ) : Prop where
  hw : ∀ i j, 0 ≤ W i j
  hu : ∀ i j, 0 ≤ U i j
  hW : ∀ i, ∑ j, W i j ≤ 850 * 10 ^ 9
  ht : ∀ i, ∑ j, W i j * fee (U i j) ≤ (∑ j, W i j) * T i
  full : 2400 * 10 ^ 12 ≤ mean w (fun i => margin (W i) (U i))
  restricted : mean w (fun i => hit (T i)) ≤ 1 / 25 →
    80 * 10 ^ 12 ≤ mean w (fun i => kept (T i) (margin (W i) (U i)))

theorem probability {w : Raw n} {W U : Fin n → Fin m → ℚ} {T : Fin n → ℚ}
    (f : Fits w W U T) :
    1 / 25 < mean w (fun i => hit (T i)) := by
  by_contra! h
  have h0 : mean w (fun i => kept (T i) (margin (W i) (U i))) ≤ 0 := by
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
  linarith only [f.restricted h, h0]

theorem excess {w : Raw n} {W U : Fin n → Fin m → ℚ} {T : Fin n → ℚ}
    (f : Fits w W U T) :
    85 < mean w (fun i => max (T i - 1480) 0) := by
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
  norm_num [tangentSlope] at h
  linarith only [h, f.full]

end PooledCost.VariableFee
