import Pool.AffineMaskBudget
import Pool.WindowChains

namespace PooledCost.OverlapRows

open Finset AffineMaskBudget

def target (bits n : ℕ) : ℕ := (32000 * bits + 7) / gain n + 1

def quota (g w bits n : ℕ) : ℕ :=
  if 100*n < 2*bits then 0 else min (2*w + 1280) (g - 448 - target bits n)

theorem totals :
    (∑ j ∈ range 44, quota 3041 832 55 (j+1)) = 103995 ∧
    (∑ j ∈ range 44, quota 2800 608 50 (j+1)) = 95241 := by
  decide

theorem charge (w k u price direct fixed : ℕ)
    (common : 8*1280 ≤ 8*w + price)
    (clipped : 8*(1280+u) ≤ 16*w + price)
    (frozen : fixed ≤ 16*w + price)
    (kind : (k = 0 ∧ direct = 0) ∨ (k = 1 ∧ direct ≤ 8*1280) ∨
      (k = 2 ∧ direct ≤ max fixed (8*(1280+u)))) :
    direct ≤ 8*w*k + price := by
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

theorem threshold (g w bits n k d h charge rank : ℕ)
    (positive : 0 < n)
    (common : 8*1280 ≤ 8*w + charge)
    (saving : 8*w*k + 10*d + 256*(h-14) + charge < 8*quota g w bits n)
    (valid : k ≤ 2 → 8*g ≤ rank + 256*h + 10*d + 8*w*k + charge) :
    2*bits ≤ 100*n ∧ k ≤ 2 ∧ 8*(32000*bits+8) ≤ rank * gain n := by
  have size : 2*bits ≤ 100*n := by
    by_contra! small
    simp [quota, small] at saving
  rw [quota, ite_eq_right (by omega : ¬100*n < 2*bits)] at saving
  have bound : k ≤ 2 := by
    by_contra! large
    have m := Nat.mul_le_mul_left (8*w) (show 3 ≤ k by omega)
    omega
  have rankBound := valid bound
  have htarget : 8 * target bits n ≤ rank := by omega
  have hn : 0 < gain n := by
    unfold gain
    split_ifs <;> omega
  have enough : 32000*bits + 8 ≤ target bits n * gain n :=
    Nat.lt_mul_of_div_lt (show (32000*bits+7)/gain n < target bits n by
      unfold target
      omega) hn
  refine ⟨size, bound, ?_⟩
  have scale := Nat.mul_le_mul_left 8 enough
  rw [← mul_assoc] at scale
  exact scale.trans (Nat.mul_le_mul_right _ htarget)

variable {I : Type} [DecidableEq I]

def cost (K D : Finset I → ℕ) (h price : I → ℕ) (w : ℕ) (S : Finset I) : ℕ :=
  8*w*K S + 10*D S + ∑ i ∈ S, (256*(h i-14) + price i)

theorem select (U : Finset I) (K D : Finset I → ℕ) (h price : I → ℕ) (g w bits : ℕ)
    (km : Monotone K) (dm : Monotone D)
    (common : ∀ i ∈ U, 8*1280 ≤ 8*w + price i)
    (room : cost K D h price w U < 8*∑ j ∈ range U.card, quota g w bits (j+1)) :
    ∃ S ⊆ U, S.Nonempty ∧ ∀ i ∈ S,
      2*bits ≤ 100*S.card ∧ K S - K (S.erase i) ≤ 2 ∧
      ∀ rank : ℕ, 8*g ≤ rank + 256*h i + 10*(D S - D (S.erase i)) +
        8*w*(K S - K (S.erase i)) + price i →
        8*(32000*bits+8) ≤ rank * gain S.card := by
  rw [mul_sum] at room
  obtain ⟨S, sub, ne, budget⟩ :=
    AffineMaskRows.rows _ (fun n => 8 * quota g w bits n) _ room
  refine ⟨S, sub, ne, ?_⟩
  intro i hi
  have each := budget i hi
  unfold cost at each
  rw [← sum_erase_add S (fun x => 256*(h x-14) + price x) hi] at each
  have k := km (erase_subset i S)
  have d := dm (erase_subset i S)
  have priced : 8*w*(K S-K (S.erase i)) + 10*(D S-D (S.erase i)) +
      256*(h i-14) + price i < 8*quota g w bits S.card := by
    rw [Nat.mul_sub, Nat.mul_sub]
    have := Nat.mul_le_mul_left (8*w) k
    omega
  have t := threshold g w bits S.card _ _ _ _ (8*g) (card_pos.mpr ne)
    (common i (sub hi)) priced (by intro; omega)
  refine ⟨t.1, t.2.1, ?_⟩
  intro rank hr
  exact (threshold g w bits S.card _ _ _ _ rank (card_pos.mpr ne)
    (common i (sub hi)) priced (fun _ => hr)).2.2

end PooledCost.OverlapRows
