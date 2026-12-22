import Pool.OrdinarySpan
import Pool.OppositePrice

namespace PooledCost.BitPacketSpan

open Polynomial

variable {F I : Type} [Field F] [Fintype I]

theorem bounded (p : F[X]) (q : I → F[X]) (n k : ℕ)
    (positive : 0 < n) (room : n ≤ k) (top : p.natDegree = n)
    (limits : ∀ i, (q i).natDegree ≤ n)
    (a : F[X]) (b : I → F[X]) (generate : p*a + ∑ i, q i * b i = 1)
    (t : F[X]) (bound : t.natDegree ≤ k+n) :
    ∃ x : F[X], ∃ y : I → F[X], x.natDegree ≤ k ∧ (∀ i, (y i).natDegree ≤ k) ∧
      p*x + ∑ i, q i * y i = t := by
  have size : p.natDegree ≠ 0 := by omega
  have ne : p ≠ 0 := fun h => size (by rw [h, natDegree_zero])
  have small := natDegree_mod_lt t size
  obtain ⟨x, y, hx, hy, rep⟩ := OrdinarySpan.bounded p q n positive top limits a b generate
    (t % p) (by omega)
  have div : t % p + p * (t / p) = t := EuclideanDomain.mod_add_div _ _
  have low : (t / p).natDegree ≤ k := by
    by_cases z : t / p = 0
    · simp [z]
    have h : (p * (t / p)).natDegree ≤ k + n := by
      rw [eq_sub_of_add_eq' div]
      exact (natDegree_sub_le _ _).trans (max_le bound (by omega))
    rw [natDegree_mul ne z, top] at h
    omega
  refine ⟨x + t / p, y, (natDegree_add_le _ _).trans (max_le (hx.trans room) low),
    fun i => (hy i).trans room, ?_⟩
  rw [mul_add, add_right_comm, rep, div]

theorem bound {m n : ℕ} (d : Reached m n)
    (h : OppositePrice.priced d (39/8) 157314212440) :
    10^9 * expected d ≤ 11420749470 := by
  exact (OppositePrice.price d _ _ (by norm_num) h).trans
    (by norm_num [alpha, beta, gamma, gap, scale])

end PooledCost.BitPacketSpan
