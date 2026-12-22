import Pool.SignedEvent

namespace PooledCost.SignedEvent

variable {n : ℕ}

structure Moments (w : Raw n) (u x : Fin n → ℚ) : Prop where
  mass : 996 / 1000 ≤ mean w u
  drift : -(78 / 1000) ≤ mean w (fun i => u i * x i)
  second_lo : 499 / 1000 ≤ mean w (fun i => u i * x i ^ 2)
  second_hi : mean w (fun i => u i * x i ^ 2) ≤ 757 / 1000
  fourth : mean w (fun i => u i * x i ^ 4) ≤ 159 / 100

def curve (a b c d x : ℚ) : ℚ := a + b * x + c * x ^ 2 + d * x ^ 4

theorem evaluate (w : Raw n) (u x : Fin n → ℚ) (a b c d : ℚ) :
    mean w (fun i => u i * curve a b c d (x i)) =
      a * mean w u + b * mean w (fun i => u i * x i) +
      c * mean w (fun i => u i * x i ^ 2) +
      d * mean w (fun i => u i * x i ^ 4) := by
  simp only [← Independent.mean_scale, ← Independent.mean_add]
  apply congrArg (mean w)
  funext i
  unfold curve
  ring

theorem tabulated_means (w : Raw n) (u x : Fin n → ℚ) (h : Moments w u x) :
    43132 ≤ mean w (fun i => u i * curve 79000 87000 (-38000) 0 (x i)) ∧
    23914 ≤ mean w (fun i => u i * curve 6350 94000 69700 (-6200) (x i)) ∧
    30000 ≤ mean w (fun i => u i * curve 62900 105500 (-32200) 0 (x i)) := by
  simp only [evaluate]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [h.mass, h.drift, h.second_hi]
  · linarith only [h.mass, h.drift, h.second_lo, h.fourth]
  · linarith only [h.mass, h.drift, h.second_hi]

theorem reduced_mean (w : Raw n) (u x correction : Fin n → ℚ)
    (h : Moments w u x) (he : mean w correction ≤ 1000) :
    22914 ≤ mean w (fun i =>
      u i * curve 6350 94000 69700 (-6200) (x i) - correction i) := by
  have hh := (tabulated_means w u x h).2.1
  simp only [mean, mul_sub, Finset.sum_sub_distrib] at hh he ⊢
  linarith only [hh, he]

theorem remainder (w : Raw n) (c : Columns n) (h : Fits w c 150000 1030 30000) :
    15 / 100 < mean w (fun i => hit (c.score i)) ∧
    292 < mean w (fun i => max (c.score i - 1480) 0) := by
  have h1 := integrate h _ _ (tail h)
  have h2 := integrate h _ _ (excess h 77 (by norm_num) (by norm_num))
  constructor
  · linarith only [h1]
  · linarith only [h2]

theorem variable_remainder (w : Raw n) (c : Columns n) (h : Fits w c 440000 400 22914) :
    23 / 1000 < mean w (fun i => hit (c.score i)) ∧
    30 < mean w (fun i => max (c.score i - 1480) 0) := by
  have h1 := integrate h _ _ (tail h)
  have h2 := integrate h _ _ (excess h 334 (by norm_num) (by norm_num))
  constructor
  · linarith only [h1]
  · linarith only [h2]

end PooledCost.SignedEvent
