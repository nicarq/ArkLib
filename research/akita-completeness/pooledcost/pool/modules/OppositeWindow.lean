import Pool.FZeroWindow

namespace PooledCost.OppositeWindow

open Finset

def offsets (edge : Fin 2) (row : Fin 8) : Finset ℕ :=
  (range 8).filter fun j => 32 ≤ (43*(28 + 8*row.val + j) + 40 - edge.val) % 64

def extra (edge : Fin 2) (row : Fin 8) : Finset ℕ :=
  (offsets edge row).image fun j => (28 + 8*row.val + j) % 32

theorem excluded (edge : Fin 2) (row : Fin 8) {j u : ℕ}
    (hj : j ∈ offsets edge row) (hu : u < 32) :
    (28 + 8*row.val + j) % 64 ≠ 3 * (152 + edge.val + u) % 64 := by
  have h := (mem_filter.mp hj).2
  intro he
  have key (a : ℕ) :
      (43 * (a % 64) + (40 - edge.val)) % 64 = (43*a + (40 - edge.val)) % 64 := by
    rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  have q := congrArg (fun i => (43*i + (40 - edge.val)) % 64) he
  simp only [key] at q
  have hEq : 43*(3*(152 + edge.val + u)) + (40 - edge.val) =
      64*(307+2*(edge.val+u)) + u := by omega
  rw [hEq, Nat.add_mod (64*_) u 64, Nat.mul_mod_right, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (show u < 64 by omega)] at q
  rw [Nat.add_sub_assoc (show edge.val ≤ 40 by omega), q] at h
  exact Nat.not_le_of_lt hu h

theorem sizes (edge : Fin 2) (row : Fin 8) :
    3 ≤ (extra edge row).card + if row.val = 0 then 1 else 0 := by
  have hs : (offsets edge row).card = (extra edge row).card := by
    unfold extra
    symm
    apply card_image_of_injOn
    intro j hj k hk h
    have hj' := mem_range.mp (mem_filter.mp hj).1
    have hk' := mem_range.mp (mem_filter.mp hk).1
    dsimp only at h
    omega
  rw [← hs]
  fin_cases edge <;> fin_cases row <;> decide

theorem project (edge : Fin 2) (row : Fin 8) (r : Fin 4)
    (hr : row.val % 4 = r.val) :
    extra edge row ⊆ LowWindows.window r := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,by omega⟩

theorem count (edge : Fin 2) (pick : Fin 4 → Fin 8) (a : Finset (Fin 4))
    (hr : ∀ r, (pick r).val % 4 = r.val) :
    3 * a.card ≤ (a.biUnion fun r => extra edge (pick r)).card + 1 := by
  have hd : (↑a : Set (Fin 4)).PairwiseDisjoint fun r => extra edge (pick r) := by
    intro r _ s _ hrs
    exact disjoint_left.mpr fun x hx hy => hrs (LowWindows.distinct r s x
      (project edge (pick r) r (hr r) hx) (project edge (pick s) s (hr s) hy))
  rw [card_biUnion hd]
  have h : ∀ r ∈ a, 3 ≤ (extra edge (pick r)).card + if r = 0 then 1 else 0 := by
    intro r _
    have hs := sizes edge (pick r)
    have hh := hr r
    split_ifs at * <;> omega
  have hsum := sum_le_sum h
  rw [sum_add_distrib, sum_const, sum_ite_eq'] at hsum
  change a.card * 3 ≤ _ at hsum
  rw [mul_comm]
  exact hsum.trans (Nat.add_le_add_left (by split <;> omega) _)

end PooledCost.OppositeWindow
