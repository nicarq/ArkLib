import Pool.BoundaryShift
import Pool.OverlapRows

namespace PooledCost.GuardPoint

theorem exceptional {I : Type} (r : I → ℕ) (t h d : ℕ)
    (together : ∀ i j, i ≠ j → d ≤ r i + r j)
    (joint : 2*t ≤ d) (small : h ≤ t) {i : I} (guard : r i < h) :
    ∀ j, i ≠ j → h ≤ r j ∧ d+1 ≤ h + r j := by
  intro j e
  have := together i j e
  omega

theorem root {F : Type} [Field F] (u v x : F)
    (line : u*(1-x) + v*x = 0) (nz : u ≠ 0 ∨ v ≠ 0) :
    u ≠ v ∧ x = u/(u-v) := by
  have eq : x*(u-v)=u := by linear_combination -line
  have ne : u ≠ v := by
    intro h
    rw [h, sub_self, mul_zero] at eq
    exact nz.elim (fun p => p (h.trans eq.symm)) (fun p => p eq.symm)
  exact ⟨ne, (eq_div_iff (sub_ne_zero.mpr ne)).mpr eq⟩

theorem mean {I : Type} [Fintype I] (mass zeros zero split : I → ℚ)
    (q loss : ℚ)
    (weights : ∀ i, 0 ≤ mass i) (unit : ∑ i, mass i = 1)
    (restricted : ∀ i, q*zeros i ≤ 1 + 110/q + (q-1)*zero i + 12*split i) :
    q*(∑ i, mass i*zeros i) - (1-loss) ≤
      110/q + loss + (q-1)*(∑ i, mass i*zero i) + 12*(∑ i, mass i*split i) := by
  have bounded : ∑ i, mass i * (q*zeros i) ≤ ∑ i, mass i *
      (1 + 110/q + (q-1)*zero i + 12*split i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (restricted i) (weights i)
  simp only [mul_add, mul_one, Finset.sum_add_distrib, mul_left_comm (mass _) q,
    mul_left_comm (mass _) (q-1), mul_left_comm (mass _) 12, ← Finset.mul_sum,
    ← Finset.sum_mul, unit] at bounded
  linarith only [bounded]

theorem projected (lost h z outside cells : ℕ)
    (support : z ≤ 256*(64-lost)+128*9)
    (overlap : 128*outside + z ≤ 32768)
    (cost : h ≤ z + 11*(64-lost) + outside + 320)
    (size : lost ≤ 21)
    (remaining : 8*256*(21-lost) ≤ cells+h) :
    8*3041 ≤ cells+8*224*lost := by omega

end PooledCost.GuardPoint
