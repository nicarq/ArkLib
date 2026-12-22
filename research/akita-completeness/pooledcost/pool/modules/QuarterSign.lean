import Pool.BitPacketSpan
import Pool.IndicatorAverage
import Pool.EventPlanes

namespace PooledCost.QuarterSign

open Independent EventPlanes

def odd (z : ℤ) : ℚ := if z % 2 = 1 then 1 else 0
def twice (z : ℤ) : ℚ := if z % 4 = 2 then 1 else 0
def phase (z : ℤ) : ℚ := 1 - odd z - 2 * twice z

theorem cancellation (x y : ℤ) (h : (y-x) % 4 = 2) :
    phase x + phase y = 0 := by
  unfold phase odd twice
  split_ifs <;> first | omega | norm_num

theorem one (x : ℤ) : phase x ≤ 1 := by
  unfold phase odd twice
  split_ifs <;> norm_num

theorem mean_sign {n : ℕ} (w : Raw n) (x : Fin n → ℤ) (hit : Fin n → Bool)
    (flip : Equiv.Perm (Fin n))
    (weights : ∀ i, w.mass (flip i) = w.mass i)
    (change : ∀ i, hit i = true → (x (flip i) - x i) % 4 = 2) :
    mean w (fun i => phase (x i)) ≤ mean w (fun i => if hit i then 0 else 1) := by
  have swap : mean w (fun i => phase (x (flip i))) = mean w (fun i => phase (x i)) := by
    unfold mean
    calc
      _ = ∑ i, w.mass (flip i) * phase (x (flip i)) :=
        Finset.sum_congr rfl fun i _ => by rw [weights]
      _ = _ := Equiv.sum_comp flip (fun i => w.mass i * phase (x i))
  have h (i : Fin n) :
      phase (x i) + phase (x (flip i)) ≤ 2 * (if hit i then 0 else 1 : ℚ) := by
    split
    · rename_i yes
      rw [cancellation _ _ (change i yes), mul_zero]
    · linarith only [one (x i), one (x (flip i))]
  have hm := average_le w h
  rw [mean_add, mean_scale, swap] at hm
  linarith only [hm]

theorem count (x : Fin 128 → ℤ) :
    ∑ i, phase (x i) = 128 - (∑ i, odd (x i)) - 2 * ∑ i, twice (x i) := by
  simp only [phase, Finset.sum_sub_distrib, ← Finset.mul_sum]
  norm_num

theorem bound {m n : ℕ} (d : Reached m n)
    (h : OppositePrice.priced d (39/8) 148067920243) :
    10^9 * expected d ≤ 11392924065 := by
  exact (OppositePrice.price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.QuarterSign
