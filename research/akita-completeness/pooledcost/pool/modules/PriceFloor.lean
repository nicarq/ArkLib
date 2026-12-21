import Pool.BandSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace PooledCost.Absolute

theorem column_floor {n : ℕ} (t : Tariff) (e : Energy n) (j : Fin 512)
    (p : ℕ) (hp : ∀ x, p ≤ t.cell (band j) x) :
    copies j * p ≤ (priced t e).W j := by
  apply le_min
  · calc
      _ = ∑ _ : Fin (copies j), p := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => hp (e.image j k)
  · exact Nat.mul_le_mul_left _ (hp _)

theorem priced_floor {n : ℕ} (t : Tariff) (e : Energy n)
    (h₀ : ∀ x, 3890937 ≤ t.cell 0 x)
    (h₁ : ∀ x, 4700020 ≤ t.cell 1 x)
    (h₂ : ∀ x, 2346248 ≤ t.cell 2 x)
    (h₃ : ∀ x, 2322353 ≤ t.cell 3 x) :
    7726610880 ≤ V (priced t e) := by
  let p : Fin 4 → ℕ := ![3890937, 4700020, 2346248, 2322353]
  have hp (i : Fin 4) : ∀ x, p i ≤ t.cell i x := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  have total : (7726610880 : ℕ) ≤ ∑ j, (priced t e).W j := calc
    _ = ∑ j, (if band j = 1 then 4 else 5) * p (band j) := by
      rw [band_sum (fun i => (if i = 1 then 4 else 5) * p i)]
      norm_num [p]
    _ ≤ _ := Finset.sum_le_sum fun j _ => column_floor t e j _ (hp _)
  unfold V
  rw [← Nat.cast_sum]
  exact_mod_cast total

end PooledCost.Absolute
