import Pool.CounterFourth

namespace PairedLanes.Counter

def row (a : Position) : Finset Position := Finset.univ.filter (fun b => a.1 = b.1)

theorem mem_row {a b : Position} : b ∈ row a ↔ a.1 = b.1 := by
  simp [row]

theorem own_row (a : Position) : a ∈ row a := mem_row.mpr rfl

theorem row_weight {a b : Position} (h : b ∈ row a) : weight b = weight a := by
  simp [weight, mem_row.mp h]

theorem row_fresh (a : Position) (s : Finset Position) (h : s ⊆ row a) :
    ∑ x ∈ row a \ s, weight x = (8 - s.card) * weight a := by
  have ht := Finset.sum_sdiff h (f := weight)
  have hs : ∑ x ∈ s, weight x = s.card * weight a := by
    rw [Finset.sum_congr (s₂ := s) (g := fun _ => weight a) rfl
      (fun _ hx => row_weight (h hx))]
    simp
  have hr : ∑ d ∈ row a, weight d = 8 * weight a := by
    simpa only [row, Finset.sum_filter] using MarkAlt.row_sum a
  rw [hs, hr] at ht
  rw [Nat.sub_mul]
  omega

theorem outside_row (a : Position) :
    (∑ d ∈ Finset.univ \ row a, weight d) + 8 * weight a = 224 := by
  have h : ∑ d ∈ row a, weight d = 8 * weight a := by
    simpa only [row, Finset.sum_filter] using MarkAlt.row_sum a
  rw [← h, Finset.sum_sdiff (Finset.subset_univ (row a)), MarkUnion.total_weight]

end PairedLanes.Counter
