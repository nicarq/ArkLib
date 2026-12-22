import Pool.OppositePrice
import Pool.JointEnergyTail

namespace PooledCost.PacketTariff

theorem response {m n : ℕ} (d : Reached m n)
    (h : OppositePrice.priced d (49/16) 127291644525) :
    10^9 * expected d ≤ 10645216482 := by
  exact (OppositePrice.price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

theorem joint {I : Type*} [Fintype I] (m w l z : I → ℚ)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < w i → 21985299 ≤ l i + z i)
    (hl : ∑ i, m i * w i * l i ≤ 10968033 * ∑ i, m i * w i + 57526188/1000)
    (hz : ∑ i, m i * w i * z i ≤ 9175040 * ∑ i, m i * w i + 126696372/1000) :
    ∑ i, m i * w i ≤ 1/10 := by
  exact JointEnergyTail.event m w l z _ _ _ _ _ _ hm hw h hl hz (by norm_num) (by norm_num)

theorem low {I : Type*} [Fintype I] (m w l : I → ℚ)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < w i → 13396228 ≤ l i)
    (hl : ∑ i, m i * w i * l i ≤ 13242065 * ∑ i, m i * w i + 1541626/10^7) :
    ∑ i, m i * w i ≤ 1/10^6 := by
  apply JointEnergyTail.event m w l (fun _ => 0) 13396228 13242065 (1541626/10^7) 0 0 _ hm hw
  · simpa using h
  · exact hl
  · simp
  · norm_num
  · norm_num

end PooledCost.PacketTariff
