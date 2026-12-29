import PoolAdmission

open Finset EarlyRows
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

private theorem grid_energy (l : Fin 128 → ℤ) :
    ∑ p, AkitaOffset.C1.pack l p ^ 2 =
      ∑ x : Fin 32 × Fin 4, (if x.2.val = 0 then (1 : ℤ) else 2) * lg l x ^ 2 := by
  calc
    _ = ∑ p : Fin 128, ∑ x : Fin 32 × Fin 4, ∑ y : Fin 32 × Fin 4,
        pc x p * pc y p * (lg l x * lg l y) := by
      refine sum_congr rfl fun p _ => ?_
      rw [pack_eq, sq, sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin 32 × Fin 4, ∑ y : Fin 32 × Fin 4,
        (∑ p : Fin 128, pc x p * pc y p) * (lg l x * lg l y) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by rw [sum_mul]
    _ = _ := by
      refine sum_congr rfl fun x _ => ?_
      simp_rw [pc_gram, ite_mul, zero_mul]
      rw [sum_ite_eq]
      simp only [mem_univ, ↓reduceIte, sq]

theorem packed_energy_le (l : Fin 128 → ℤ) (d : ℤ) (hl : ∀ j, |l j| ≤ d) :
    ∑ p, AkitaOffset.C1.pack l p ^ 2 ≤ 224 * d ^ 2 := by
  rw [grid_energy, ← pc_weight, sum_mul]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by split <;> decide)
  apply sq_le_sq.mpr
  exact le_trans (hl _) (le_abs_self _)

def cellSq (x : Vector) (cols r p : ℕ) : ℝ :=
  ∑ j : Fin 128, (sourceCell x cols r p j : ℝ) ^ 2

theorem cellSq_nn (x : Vector) (cols r p : ℕ) : 0 ≤ cellSq x cols r p :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cellSq_twist (x : Vector) (cols r p : ℕ) (k : Fin 128) :
    ∑ j, twistCell x cols r p k j ^ 2 = cellSq x cols r p :=
  sum_tw _ k (fun z => (z : ℝ) ^ 2) (by intro z; simp)

theorem pack_source_cell (z : Vector) (cols r p : ℕ) (j : Fin 128) :
    sourceCell (pack z) cols r p j =
      AkitaOffset.C1.pack (fun i => z ((r * cols + p) * 128 + i.val)) j := by
  rw [pack_grid]
  simp only [sourceCell, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem cellSq_le (z : Vector) (cols r p : ℕ) (d : ℤ)
    (h : ∀ j : Fin 128, |z ((r * cols + p) * 128 + j.val)| ≤ d) :
    cellSq (pack z) cols r p ≤ 224 * (d : ℝ) ^ 2 := by
  simp only [cellSq, pack_source_cell]
  exact_mod_cast packed_energy_le (fun j : Fin 128 => z ((r * cols + p) * 128 + j.val)) d h

theorem fourth_cells {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x) :
    (∀ i, |x i| ≤ 32) ∧ (∀ i p, cellSq x 256 i p ≤ 57344) ∧
      (∀ p, cellSq x 256 7 p ≤ 224) := by
  obtain ⟨y,m,_,rfl⟩ := reached_step (n := 3) hx
  let z := concat (foldParts ω.1 three (point r ω.2.1 3) y m)
  have hd : DigitSource 16 z := fold_digits (by decide) ω.1 _ rfl _ y m
  have hh (i : ℕ) : |z i| ≤ 16 := by
    have := hd i
    rw [abs_le]
    omega
  rw [next, ite_eq_right (by decide : level 3 ≠ root)]
  change (∀ i, |pack z i| ≤ 32) ∧ _ ∧ _
  refine ⟨fun i => ?_, fun i p => ?_, fun p => ?_⟩
  · unfold pack
    dsimp only
    split_ifs
    · exact (hh _).trans (by decide)
    · exact (abs_add_le _ _).trans ((add_le_add (hh _) (hh _)).trans (by decide))
    · exact (abs_sub _ _).trans ((add_le_add (hh _) (hh _)).trans (by decide))
  · exact (cellSq_le z 256 i p 16 (fun _ => hh _)).trans (by norm_num)
  · refine (cellSq_le z 256 7 p 1 (fun j => ?_)).trans (by norm_num)
    have h := third_binary ω.1 (point r ω.2.1 3) y m ((7 * 256 + p) * 128 + j.val) (by omega)
    rw [abs_le]
    exact ⟨h.1, h.2.le⟩

end AkitaOriginal.Stock
