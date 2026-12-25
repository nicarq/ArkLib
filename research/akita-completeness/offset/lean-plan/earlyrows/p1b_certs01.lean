namespace EarlyRows

/-- The arithmetic of ρ_0: `5,242,880 (e^{-t₁²/2V} + e^{-t₂²/2V}) ≤ 0.0032792826` with
`V = 1024·71·64²`, `t₁ = 112,348` and `t₂ = 149,797`. -/
theorem cert0 : 5242880 * (1 / expLo (112348 ^ 2 / (2 * (1024 * (71 * 4096)))) +
    1 / expLo (149797 ^ 2 / (2 * (1024 * (71 * 4096))))) ≤ (3279282600 / 10 ^ 12 : ℚ) := by
  decide +kernel

/-- The arithmetic of ρ_1: `524,288 (e^{-t₁²/2V} + e^{-t₂²/2V}) ≤ 1.5·10^-9` with
`V = 110·31·4²`, `t₁ = 1,912` and `t₂ = 2,185`. -/
theorem cert1 : 524288 * (1 / expLo (1912 ^ 2 / (2 * (110 * (31 * 16)))) +
    1 / expLo (2185 ^ 2 / (2 * (110 * (31 * 16))))) ≤ (1500 / 10 ^ 12 : ℚ) := by
  decide +kernel

end EarlyRows
