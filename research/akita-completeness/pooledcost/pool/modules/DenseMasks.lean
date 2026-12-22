import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order

namespace PooledCost.DenseMasks

variable {S M X : Type}

theorem extend (p : M → ℚ) (a : S → Finset M) (step : S → M → S)
    (remaining : S → ℕ) (chance : ℕ → S → ℚ)
    (δ : ℚ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hp : ∀ m, 0 ≤ p m)
    (enough : ∀ s, 0 < remaining s → δ ≤ ∑ m ∈ a s, p m)
    (drop : ∀ s m, m ∈ a s → remaining (step s m) < remaining s)
    (done : ∀ n s, remaining s = 0 → 1 ≤ chance n s)
    (more : ∀ n s, 0 < remaining s →
      ∑ m ∈ a s, p m * chance n (step s m) ≤ chance (n+1) s) :
    ∀ n s, remaining s ≤ n → δ^n ≤ chance n s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [pow_zero]
    exact done _ _ (by omega)
  | succ n ih =>
    intro s hs
    by_cases h : remaining s = 0
    · exact (pow_le_one₀ hd hd').trans (done _ _ h)
    have hpos : 0 < remaining s := by omega
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_right (enough s hpos) (pow_nonneg hd _)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum ?_).trans (more _ _ hpos)
    intro m hm
    have hstep := drop s m hm
    exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hp m)

theorem list [Fintype M] (p : M → ℚ) (samples : Finset X) (cand : M → Finset X)
    [DecidableEq X] (α : ℚ) (K : ℕ)
    (hp : ∀ m, 0 ≤ p m) (normal : ∑ m, p m = 1)
    (width : ∀ m, (cand m).card ≤ K)
    (covered : ∀ x ∈ samples, α ≤ ∑ m, if x ∈ cand m then p m else 0) :
    samples.card * α ≤ (K : ℚ) := by
  have h (m : M) : (∑ x ∈ samples, if x ∈ cand m then p m else 0) ≤ K * p m := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hp m)
    have sub : samples.filter (fun x => x ∈ cand m) ⊆ cand m :=
      fun x hx => (Finset.mem_filter.mp hx).2
    exact Nat.cast_le.mpr ((Finset.card_le_card sub).trans (width m))
  have total := Finset.sum_le_sum covered
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at total
  refine total.trans ((Finset.sum_le_sum (fun m _ => h m)).trans ?_)
  rw [← Finset.mul_sum, normal, mul_one]

end PooledCost.DenseMasks
