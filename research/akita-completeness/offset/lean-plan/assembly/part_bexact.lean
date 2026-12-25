/-- The per-chain bound for the exact filter: the sum of the twelve rows at the values proved
for `outerFilter` (`C1.chain_le`). -/
def Bexact : ℝ := 0.395613374350

theorem Bexact_nonneg : 0 ≤ Bexact := by norm_num [Bexact]

theorem Bexact_le_B : Bexact ≤ B := by norm_num [Bexact, B]
