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

#print axioms forty_blocks
#print axioms atom_survives
#print axioms middle_forces_mass

end AkitaOriginal.Stock.Overflow
