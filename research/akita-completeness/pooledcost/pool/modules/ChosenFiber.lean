import Pool.DigitShear

namespace PooledCost.ChosenFiber

variable {U B : Type} [Fintype U] [Fintype B] [AddGroup B]

theorem replace (value : U → B) (f : B → U → ℝ) (move : B → B → Equiv.Perm U)
    (retained : ∀ b d u, f b (move b d u) = f b u)
    (increment : ∀ b d u, f b u ≠ 0 → value (move b d u) = d + value u) :
    (Fintype.card B : ℝ) * ∑ u, f (value u) u = ∑ b, ∑ u, f b u := by
  classical
  let hit (b : B) (u : U) := if value u = b then f b u else 0
  have changeVar (b d : B) :
      ∑ u, hit b u = ∑ u, if d = b - value u then f b u else 0 := by
    rw [← Equiv.sum_comp (move b d) (hit b)]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : f b u = 0
    · simp [hit,retained,h]
    · simp [hit,retained,increment b d u h,eq_sub_iff_add_eq]
  have branch (b : B) :
      (Fintype.card B : ℝ) * ∑ u, hit b u = ∑ u, f b u := by
    calc
      _ = ∑ _d : B, ∑ u, hit b u := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ d, ∑ u, if d = b - value u then f b u else 0 :=
        Finset.sum_congr rfl fun d _ => changeVar b d
      _ = ∑ u, f b u := by rw [Finset.sum_comm]; simp
  calc
    _ = (Fintype.card B : ℝ) * ∑ b, ∑ u, hit b u := by
      rw [Finset.sum_comm (f := fun b u => hit b u)]
      simp [hit]
    _ = ∑ b, ∑ u, f b u := by rw [Finset.mul_sum]; simp_rw [branch]

theorem ordinary (delta k s v : ℕ) (cap : delta ≤ 66) (missing : delta = 2*k + s)
    (capacity : 2048 + v + 22*k = 2*(1408-34) + delta) :
    150 + 44*s ≤ 4*v - 10 := by omega

theorem adaptive (delta k s v : ℕ) (cap : delta ≤ 66) (missing : delta = 2*k + s)
    (capacity : 2048 + v + 22*k = 2*(1408-6) + delta) :
    374 + 44*s ≤ 4*v - 10 := by omega

end PooledCost.ChosenFiber
