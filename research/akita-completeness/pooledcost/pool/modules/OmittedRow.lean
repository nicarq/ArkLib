import Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace PooledCost.OmittedRow

def touches (a : Fin 60) (r : Fin 56) : Prop :=
  a.val = r.val ∨ a.val = r.val + 4

def separated (r s : Fin 56) : Prop :=
  r.val < s.val ∧ r.val + 4 ≠ s.val

def covered (bad : Fin 56 → Prop) : Prop :=
  ∃ a : Fin 60, ∀ r, bad r → touches a r

theorem common (bad : Fin 56 → Prop)
    (pair : ∀ r s, bad r → bad s → ¬ separated r s) : covered bad := by
  by_cases one : ∃ r, bad r
  · obtain ⟨r, hr⟩ := one
    by_cases two : ∃ s, bad s ∧ r ≠ s
    · obtain ⟨s, hs, hne⟩ := two
      refine ⟨⟨max r.val s.val, by omega⟩, ?_⟩
      intro t ht
      have rs := pair r s hr hs
      have sr := pair s r hs hr
      have rt := pair r t hr ht
      have tr := pair t r ht hr
      have ts := pair t s ht hs
      have st := pair s t hs ht
      unfold separated at *
      simp only [touches]
      omega
    · refine ⟨⟨r.val, by omega⟩, ?_⟩
      intro t ht
      have h : r = t := by
        by_contra hne
        exact two ⟨t, ht, hne⟩
      exact Or.inl (congrArg Fin.val h)
  · exact ⟨0, fun r hr => (one ⟨r, hr⟩).elim⟩

open scoped Classical

theorem mass {n : ℕ} (w : Raw n) (bad : Fin n → Fin 56 → Prop)
    {p : ℚ} (hp : 0 ≤ p)
    (two : ∀ r s, separated r s →
      mean w (fun i => if bad i r ∧ bad i s then 1 else 0) ≤ p) :
    mean w (fun i => if covered (bad i) then 0 else 1) ≤ 3136 * p := by
  let hit := fun i r s => if separated r s ∧ bad i r ∧ bad i s then (1 : ℚ) else 0
  have pos (i r s) : 0 ≤ hit i r s := by
    unfold hit
    split <;> norm_num
  calc
    _ ≤ ∑ i, w.mass i * (∑ r, ∑ s, hit i r s) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w.nonneg i)
      dsimp only
      split
      · exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => pos i r s
      · rename_i h
        obtain ⟨r, s, hr, hs, hsep⟩ : ∃ r s, bad i r ∧ bad i s ∧ separated r s := by
          by_contra hin
          exact h (common _ fun r s hr hs hsep => hin ⟨r, s, hr, hs, hsep⟩)
        have yes : hit i r s = 1 := ite_eq_left ⟨hsep, hr, hs⟩
        rw [← yes]
        refine le_trans (Finset.single_le_sum
          (fun t _ => pos i r t) (Finset.mem_univ s)) ?_
        exact Finset.single_le_sum (f := fun t => ∑ u, hit i t u)
          (fun t _ => Finset.sum_nonneg fun u _ => pos i t u) (Finset.mem_univ r)
    _ = ∑ r, ∑ s, mean w (fun i => hit i r s) := by
      simp only [Finset.mul_sum, mean]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _r : Fin 56, ∑ _s : Fin 56, p := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      by_cases h : separated r s
      · simpa only [hit, h, true_and] using two r s h
      · simpa [hit, h, mean] using hp
    _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]

end PooledCost.OmittedRow
