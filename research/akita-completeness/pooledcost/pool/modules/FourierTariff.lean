import Pool.OppositePrice

namespace PooledCost.FourierTariff

variable {m n : ℕ}

theorem response (d : Reached m n)
    (h : OppositePrice.priced d (49/16) 130555206101) :
    10^9 * expected d ≤ 10660850270 := by
  exact (OppositePrice.price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

theorem aggregate (low mid : ℚ)
    (hl : low ≤ (14336 * 1024 - 7549488 +
      (1000421/10^6) * ((1/2^41 + 2 * 41664/2^35) * 7549488 +
      (1441 * 1442/2^30 + 1/2^25) * 191856)) * (5000000001/5000000000))
    (hm : mid ≤ 1024 * 9833414917/(2 * 10^6)) :
    low ≤ 7130966 ∧ mid ≤ 5034709 ∧ low + mid ≤ 12165675 := by
  have l : low ≤ 7130966 := hl.trans (by norm_num)
  have m' : mid ≤ 5034709 := hm.trans (by norm_num)
  exact ⟨l, m', by linarith only [l, m']⟩

end PooledCost.FourierTariff
