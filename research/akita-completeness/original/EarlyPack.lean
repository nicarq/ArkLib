import EarlyFold

open Finset
open scoped Classical

namespace AkitaOriginal.Stock

private def lane (i : ℕ) : Fin 32 × Fin 4 :=
  (⟨i / 4 % 32, Nat.mod_lt _ (by decide)⟩, ⟨i % 4, Nat.mod_lt _ (by decide)⟩)

private def pointMass (i : ℕ) (x : Fin 32 × Fin 4) : ℤ := if x = lane i then 1 else 0

private theorem coefficient_table :
    ∀ p : Fin 128, ∀ x : Fin 32 × Fin 4, EarlyRows.pc x p =
      let t := 4 * (p.val % 16)
      let j := p.val / 16 % 4
      if j = 0 then pointMass (t + p.val / 64 * 64) x
      else if p.val < 64 then pointMass (t + j) x + pointMass (t + 64 + (4 - j)) x
      else pointMass (t + 64 + j) x - pointMass (t + (4 - j)) x := by
  decide +kernel

private theorem lane_digit (y : Vector) (n i : ℕ) (hi : i < 128) :
    EarlyRows.lg (fun j => y (n * 128 + j.val)) (lane i) = y (n * 128 + i) := by
  simp only [EarlyRows.lg, lane]
  congr 1
  omega

theorem pack_grid (y : Vector) (n : ℕ) (p : Fin 128) :
    AkitaOffset.C1.pack (fun j => y (n * 128 + j.val)) p = pack y (n * 128 + p.val) := by
  have hp := p.isLt
  have hs : (n * 128 + p.val) % 128 = p.val := by omega
  have hd : (n * 128 + p.val) / 128 = n := by omega
  have ht : (n * 128 + p.val) % 16 = p.val % 16 := by omega
  have hj : (n * 128 + p.val) / 16 % 4 = p.val / 16 % 4 := by omega
  simp only [EarlyRows.pack_eq, coefficient_table, pack, hs, hd, ht, hj]
  split_ifs <;>
    simp only [pointMass, add_mul, sub_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
      sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] <;>
    repeat' rw [lane_digit _ _ _ (by omega)]
  all_goals simp only [Nat.add_assoc]

end AkitaOriginal.Stock
