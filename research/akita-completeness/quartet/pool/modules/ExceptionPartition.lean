import Pool.MarkAltTools

namespace PairedLanes.ExceptionAlt

def pairing (a b c d : Position) : Bool :=
  opposite a b && opposite c d && parity a != parity c

theorem pair_parts (a b c d : Position) (w : ℕ) :
    (if exceptional a b c d then w else 0) =
      (if pairing a b c d then w else 0) + (if pairing a c b d then w else 0) +
      (if pairing a d b c then w else 0) := by
  have disjoint (x y z : Position) (h : pairing a x y z) :
      ¬ pairing a y x z ∧ ¬ pairing a z x y := by
    simp only [pairing, opposite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at *
    exact ⟨fun t => t.2 h.1.1.1, fun t => t.2 h.1.1.1⟩
  change (if pairing a b c d || pairing a c b d || pairing a d b c then w else 0) = _
  by_cases h : pairing a b c d
  · simp [h, (disjoint b c d h).1, (disjoint b c d h).2]
  by_cases k : pairing a c b d
  · have r : ¬ pairing a d b c := by
      simp only [pairing, opposite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k ⊢
      exact fun t => t.2 (k.1.1.1.trans t.1.2.1.symm)
    simp [h, k, r]
  simp [h, k]

theorem count_parts (f g h k : MarkAlt.Event)
    (split : ∀ a b c d (w : ℕ), (if f a b c d then w else 0) =
      (if g a b c d then w else 0) + (if h a b c d then w else 0) +
      (if k a b c d then w else 0))
    (first : count h = count g) (second : count k = count g) :
    count f = count g + count g + count g := by
  have hsum : count f = count g + count h + count k := by
    unfold count
    simp only [split, Finset.sum_add_distrib]
  rw [hsum, first, second]

theorem partition : count exceptional = count pairing + count pairing + count pairing :=
  count_parts exceptional pairing (fun a b c d => pairing a c b d)
    (fun a b c d => pairing a d b c) pair_parts (MarkAlt.swap23 pairing)
    ((MarkAlt.swap34 (fun a b c d => pairing a c b d)).trans (MarkAlt.swap23 pairing))

end PairedLanes.ExceptionAlt
