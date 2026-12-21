import Pool.SplitParity

namespace PairedLanes

theorem split_mass : count PairedLanes.split = 944111616 := by
  let aggregate (f : ℕ → ℕ) := ∑ x, weight x * f (parity x)
  have fair (f : ℕ → ℕ) : aggregate f = 112 * (f 0 + f 1) := SplitCount.sum_parity f
  have expand : count PairedLanes.split =
      aggregate fun p => aggregate fun q => aggregate fun r => aggregate fun s =>
        if p + q + r + s == 2 then 1 else 0 := by
    simp only [count, PairedLanes.split, aggregate, Finset.mul_sum, mul_ite, mul_one, mul_zero,
      Nat.mul_assoc]
  rw [expand]
  simp only [fair]
  rfl

end PairedLanes
