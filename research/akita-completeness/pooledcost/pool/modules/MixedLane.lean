import Pool.SparseTaps

namespace PooledCost.MixedLane

variable {D K A B G : Type}
  [Fintype D] [Fintype K] [Fintype A] [Fintype B] [AddCommGroup B] [AddCommGroup G]

theorem coset (f : G → ℝ) (T : A → G) (U : B →+ G) (r : D → G)
    (lift : D × K ≃ A)
    (absorb : ∀ i k, ∃ b, T (lift (i,k)) = r i + U b) :
    ∑ a, ∑ b, f (T a + U b) =
      (Fintype.card K : ℝ) * ∑ i, ∑ b, f (r i + U b) := by
  have h (i : D) (k : K) :
      ∑ b, f (T (lift (i,k)) + U b) = ∑ b, f (r i + U b) := by
    obtain ⟨z,hz⟩ := absorb i k
    simp_rw [hz, add_assoc, ← U.map_add]
    exact Equiv.sum_comp (Equiv.addLeft z) (fun b => f (r i + U b))
  rw [← Equiv.sum_comp lift, Fintype.sum_prod_type]
  simp_rw [h]
  simp [Finset.mul_sum]

theorem subgroup (f : G → ℝ) (T : A → G) (U : B →+ G) (r : D → G)
    (lift : D × K ≃ A) (inside : ∀ i k, T (lift (i,k)) - r i ∈ U.range) :
    ∑ a, ∑ b, f (T a + U b) =
      (Fintype.card K : ℝ) * ∑ i, ∑ b, f (r i + U b) := by
  refine coset f T U r lift ?_
  intro i k
  obtain ⟨b,hb⟩ := inside i k
  exact ⟨b, by rw [hb]; abel⟩

theorem weight (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ox : x ≤ 19963/10000) (oy : y ≤ 8065/10000) (oz : z ≤ 3087/10000) :
    (x+y+z)*x ≤ 8*(777/1000) ∧ (x+y+z)*y ≤ 4*(777/1000) ∧
      (x+y+z)*z ≤ 2*(777/1000) := by
  have a := add_le_add (add_le_add ox oy) oz
  exact ⟨(mul_le_mul a ox hx (by norm_num)).trans (by norm_num),
    (mul_le_mul a oy hy (by norm_num)).trans (by norm_num),
    (mul_le_mul a oz hz (by norm_num)).trans (by norm_num)⟩

end PooledCost.MixedLane
