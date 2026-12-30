import EntropyLaw
import Mathlib.Analysis.MeanInequalities

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock.Overflow

private theorem forty_average (w : Fin 40 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∏ i, w i ≤ ∑ i, (1 / 40 : ℝ) * w i ^ 40 := by
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 40 ↦ (1 / 40 : ℝ))
    (fun i ↦ w i ^ 40) (by intros; norm_num) (by norm_num)
    (fun i _ ↦ pow_nonneg (hw i) _)
  refine le_trans (le_of_eq ?_) h
  refine prod_congr rfl (fun i _ ↦ ?_)
  rw [← Real.rpow_natCast_mul (hw i)]
  norm_num

private theorem forty_blocks (f : Fin 8 → ℝ) (hf : ∀ i, 0 ≤ f i)
    (read : Fin 40 → (Fin 8 → Fin 8) ≃ (Fin 8 → Fin 8)) :
    (∑ y, ∏ b, ∏ i, f (read b y i)) ≤ (∑ j, f j ^ 40) ^ 8 := by
  let w (b : Fin 40) (y : Fin 8 → Fin 8) := ∏ i, f (read b y i)
  have hb (b : Fin 40) : (∑ y, w b y ^ 40) = (∑ j, f j ^ 40) ^ 8 := by
    unfold w
    simp_rw [← Finset.prod_pow]
    rw [(read b).sum_comp (fun y ↦ ∏ i, f (y i) ^ 40)]
    rw [← Fintype.prod_sum (κ := fun _ ↦ Fin 8) (fun _i y ↦ f y ^ 40)]
    simp
  calc
    _ ≤ ∑ y, ∑ b, (1 / 40 : ℝ) * w b y ^ 40 :=
      sum_le_sum (fun y _ ↦ forty_average (fun b ↦ w b y)
        (fun b ↦ prod_nonneg (fun i _ ↦ hf _)))
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum, hb]
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      norm_num

private theorem atom_survives {p lost l : ℝ}
    (inversion : 2 - l ≤ 8^8 * p)
    (bound : l ≤ 192 / 100) (exception : lost ≤ 1 / 2^60) :
    0 < p - lost := by
  linarith only [inversion, bound, exception]

private theorem middle_forces_mass {Ω : Type} [Fintype Ω] (w m : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (cap : ∀ i, m i ≤ 28672)
    (mean : 6300 ≤ ∑ i, w i * m i) {bad : ℝ} (small : bad ≤ 1 / 2^60) :
    1 / 30 < (∑ i, if 5500 < m i then w i else 0) - bad := by
  have h : ∑ i, w i * m i ≤ 5500 * (∑ i, w i) +
      (28672-5500) * (∑ i, if 5500 < m i then w i else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · linarith only [mul_le_mul_of_nonneg_left (cap i) (hw i)]
    · next he =>
        linarith only [mul_le_mul_of_nonneg_left (not_lt.mp he) (hw i)]
  rw [mass] at h
  linarith only [h, mean, small]

private theorem forced_rows (l m v : Fin 512 → ℤ)
    (small : ∀ j, 24712 ≤ l j) (total : ∑ j, l j ≥ 12957149)
    (cap : ∀ j, m j ≤ 28672) (large : 512*5500 < ∑ j, m j)
    (line : 150000 * (∑ j, (l j + m j)) - 1768803794624 ≤ ∑ j, v j) :
    597168555376 < ∑ j, v j ∧
    ∃ s : Finset (Fin 512), 22 ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, 58302 ≤ (l i + m i) + (l j + m j) := by
  rw [sum_add_distrib] at line
  refine ⟨by linarith only [line, total, large], ?_⟩
  let s := univ.filter (fun j ↦ 4439 ≤ m j)
  refine ⟨s, ?_, ?_⟩
  · have h : ∑ j, m j ≤ ∑ j : Fin 512, (4438 + if j ∈ s then 24234 else 0 : ℤ) := by
      apply sum_le_sum
      intro j _
      split
      · linarith only [cap j]
      · next h =>
          have hn : ¬ 4439 ≤ m j := by simpa [s] using h
          omega
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const] at h
    have fs : univ.filter (fun j ↦ j ∈ s) = s := by ext; simp
    rw [fs, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
    omega
  · intro i hi j hj
    have mi := (mem_filter.mp hi).2
    have mj := (mem_filter.mp hj).2
    linarith only [small i, small j, mi, mj]

private theorem counted_columns {I : Type} [Fintype I] (s : Finset I)
    (delta : I → ℤ) (room : ℤ) (nonneg : ∀ i, 0 ≤ delta i)
    (full : room < ∑ j ∈ s, delta j) (omitted : I → Finset I)
    (fits : ∀ i ∈ s, ∑ j ∈ omitted i, delta j ≤ room) :
    ∀ i ∈ s, ∃ j ∈ s, j ∉ omitted i := by
  intro i hi
  by_contra! h
  have sub : s ⊆ omitted i := fun j hj ↦ h j hj
  have le := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ ↦ nonneg j)
  exact (not_le_of_gt full) (le.trans (fits i hi))

set_option maxRecDepth 4096 in
private theorem retained_mass {cost mass : ℝ}
    (local_cost : mass * (22 / 30) ≤ cost)
    (budget : cost ≤ 4054 / 2 ^ 150) :
    mass < 1 / 2 ^ 137 := by
  linarith only [local_cost, budget]

#print axioms forty_blocks
#print axioms atom_survives
#print axioms middle_forces_mass
#print axioms forced_rows
#print axioms counted_columns
#print axioms retained_mass

end AkitaOriginal.Stock.Overflow
