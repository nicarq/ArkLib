import Pool.AffineMaskRows

namespace PooledCost.AffineMaskBudget

open Finset

def gain (n : ℕ) : ℕ :=
  if n ≤ 4 then 1120*n
  else if n ≤ 8 then 4480 + 814*(n-4)
  else if n ≤ 16 then 7736 + 509*(n-8)
  else if n ≤ 24 then 11808 + 304*(n-16)
  else if n ≤ 32 then 14240 + 210*(n-24)
  else if n ≤ 40 then 15920 + 159*(n-32)
  else 17192 + 131*(n-40)

def capacity (n : ℕ) : ℕ :=
  if n < 2 then 0 else (2618 - 2720007 / gain n) / 10

def price (n : ℕ) : ℕ :=
  min (capacity n) (min (114 + (capacity n - 128)) (2*114))

theorem total : (∑ j ∈ range 44, price (j+1)) = 9429 := by
  decide

theorem threshold (n k d h g rank : ℕ) (dim : 3057 ≤ g)
    (rankBound : g ≤ rank + 32*h + 10*(128*k+d))
    (cheap : 114*k + d + 4*(h-14) < price n) :
    2 ≤ n ∧ 2720008 ≤ rank * gain n := by
  have large : 2 ≤ n := by
    by_contra! small
    simp [price, capacity, small] at cheap
  refine ⟨large, ?_⟩
  have pos : 0 < gain n := by
    unfold gain
    split_ifs <;> omega
  have paid : 1280*k + 10*d + 32*(h-14) + 9 < 10 * capacity n := by
    by_contra! contrary
    exact (Nat.not_lt_of_ge (AffineMaskRows.discrete k d h 114 (capacity n) contrary)) cheap
  rw [capacity, ite_eq_right (Nat.not_lt.mpr large)] at paid
  exact Nat.lt_mul_of_div_lt (show 2720007 / gain n < rank by omega) pos

variable {I : Type} [DecidableEq I]

def cost (K D : Finset I → ℕ) (h : I → ℕ) (S : Finset I) : ℕ :=
  114 * K S + D S + ∑ i ∈ S, 4*(h i - 14)

theorem select (U : Finset I) (K D : Finset I → ℕ) (h : I → ℕ)
    (size : U.card = 44) (native : K U ≤ 64) (extra : D U ≤ 2047)
    (groups : (∑ i ∈ U, 4*(h i-14)) ≤ 64)
    (km : Monotone K) (dm : Monotone D) :
    ∃ S ⊆ U, S.Nonempty ∧ ∀ i ∈ S, ∀ g rank : ℕ, 3057 ≤ g →
      g ≤ rank + 32*h i + 10*(128*(K S - K (S.erase i)) + (D S - D (S.erase i))) →
      2 ≤ S.card ∧ 2720008 ≤ rank * gain S.card := by
  have room : cost K D h U < ∑ j ∈ range U.card, price (j+1) := by
    rw [size, total, cost]
    omega
  obtain ⟨S, sub, ne, budget⟩ := AffineMaskRows.rows _ _ _ room
  refine ⟨S, sub, ne, ?_⟩
  intro i hi g rank dim rankBound
  refine threshold _ _ _ _ _ _ dim rankBound ?_
  have k := km (Finset.erase_subset i S)
  have d := dm (Finset.erase_subset i S)
  have each := budget i hi
  unfold cost at each
  rw [← Finset.sum_erase_add S (fun x => 4 * (h x - 14)) hi] at each
  omega

end PooledCost.AffineMaskBudget
