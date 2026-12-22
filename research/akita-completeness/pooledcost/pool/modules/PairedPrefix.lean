import Pool.ChosenFiber

namespace PooledCost.PairedPrefix

variable {U H T B : Type} [AddCommGroup U] [AddCommGroup H] [AddCommGroup T] [AddCommGroup B]

theorem lift (h : U →+ H) (t : U →+ T) (b : U →+ B)
    (first companion correction : H → U)
    (inside : ∀ z, h (first z) = z)
    (outside : ∀ z, h (companion z) = 0)
    (remote : ∀ z, h (correction z) = 0)
    (agree : ∀ z, b (first z) = b (companion z))
    (silent : ∀ z, b (correction z) = 0)
    (fix : ∀ z, t (first z) - t (companion z) = t (correction z)) :
    ∀ z, ∃ u, h u = z ∧ t u = 0 ∧ b u = 0 := by
  intro z
  refine ⟨first z - companion z - correction z, ?_, ?_, ?_⟩
  · simp [inside, outside, remote]
  · simp only [map_sub, fix, sub_self]
  · simp [agree, silent]

theorem uniform [Fintype U] [Fintype H] (h : U →+ H) (t : U →+ T) (b : U →+ B)
    (supply : ∀ z, ∃ u, h u = z ∧ t u = 0 ∧ b u = 0)
    (w : T → B → ℝ) (g : H → ℝ) :
    (Fintype.card H : ℝ) * ∑ u, w (t u) (b u) * g (h u) =
      (∑ u, w (t u) (b u)) * ∑ z, g z := by
  classical
  choose v hv using supply
  let change := fun (_ : H) z => Equiv.addLeft (v z)
  let test := fun z u => w (t u) (b u) * g z
  have action (x z : H) (u : U) : change x z u = v z + u := rfl
  have fixed (x z : H) (u : U) : test x (change x z u) = test x u := by
    simp only [test, action, map_add, (hv z).2.1, (hv z).2.2, zero_add]
  have translated (x z : H) (u : U) : test x u ≠ 0 → h (change x z u) = z + h u := by
    simp only [action, map_add, (hv z).1, implies_true]
  exact (ChosenFiber.replace h test change fixed translated).trans
    (by simp only [test, Finset.mul_sum, Finset.sum_mul])

theorem layout (j k : ℕ) (hj : j < 640) (hk : k < 8) :
    640 ≤ j+704 ∧ j+704 < 1408 ∧ ((j+704)*8+k)/88 < 128 ∧ ((j+704)*8+k)/11 < 1024 ∧
    ((j+704)*8+k)/88 = (j*8+k)/88 + 64 ∧
    ((j+704)*8+k)%88 = (j*8+k)%88 ∧
    ((j+704)*8+k)/11 = (j*8+k)/11 + 512 ∧
    ((j+704)*8+k)%11 = (j*8+k)%11 := by omega

end PooledCost.PairedPrefix
