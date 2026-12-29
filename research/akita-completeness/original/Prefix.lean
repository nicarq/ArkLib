import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace AkitaOriginal

private theorem prefix_poly (x : ℝ) :
    1 + 0.246 * ((∑ i ∈ range 5, x ^ (2*i) / ((2*i).factorial : ℝ)) - 1) ≤
      ∑ i ∈ range 5, (0.13125 * x ^ 2) ^ i / (i.factorial : ℝ) := by
  let b j := (0.13125 : ℝ) ^ j / (j.factorial : ℝ) - 0.246 / ((2*j).factorial : ℝ)
  have quad (y : ℝ) (hy : 0 ≤ y) : 0 ≤ b 1 + b 2 * y + b 3 * y ^ 2 + b 4 * y ^ 3 := by
    let L := b 3 + 16 * b 4
    let h := b 2 + 16 * b 3 + 192 * b 4
    let c := b 1 + 8 * b 2 + 64 * b 3 + 512 * b 4
    have good : 0 < L ∧ 0 < b 4 ∧ h ^ 2 ≤ 4 * L * c := by
      norm_num [L, h, c, b, Nat.factorial]
    apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num) good.1 : 0 < 4 * L)
    have eq : (b 1 + b 2 * y + b 3 * y ^ 2 + b 4 * y ^ 3) * (4 * L) =
        (4 * L * c - h ^ 2) + (h + 2 * L * (y - 8)) ^ 2 + 4 * L * b 4 * y * (y - 8) ^ 2 := by
      unfold c h L
      ring
    rw [mul_comm (4 * L), eq]
    exact add_nonneg (add_nonneg (sub_nonneg.mpr good.2.2) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) good.1.le)
        good.2.1.le) hy) (sq_nonneg _))
  have H := mul_nonneg (sq_nonneg x) (quad (x ^ 2) (sq_nonneg x))
  norm_num [b, sum_range_succ, Nat.factorial] at H ⊢
  linarith only [H]

private theorem tail_coeff (i : ℕ) :
    (0.246 : ℝ) * (i+5).factorial ≤ 0.13125 ^ (i+5) * (2*(i+5)).factorial := by
  induction i with
  | zero => norm_num [Nat.factorial]
  | succ i ih =>
    rw [show i.succ+5 = i+5+1 by omega, show 2*(i+5+1) = 2*(i+5)+1+1 by omega,
      Nat.factorial_succ (i+5), Nat.factorial_succ (2*(i+5)+1), Nat.factorial_succ (2*(i+5)),
      pow_succ]
    push_cast
    have h : (i:ℝ) + 5 + 1 ≤ 0.13125 * (2*((i:ℝ)+5)+1+1) * (2*((i:ℝ)+5)+1) := by
      nlinarith [(Nat.cast_nonneg (α := ℝ) i)]
    rw [mul_left_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    exact le_of_eq (by ring)

theorem sparse_cosh (x : ℝ) :
    1 + 0.246 * (Real.cosh x - 1) ≤ Real.exp (0.13125 * x ^ 2) := by
  let a i := x ^ (2*i) / ((2*i).factorial : ℝ)
  let b i := (0.13125 * x ^ 2) ^ i / (i.factorial : ℝ)
  have A : HasSum (fun i => a (i+5)) (Real.cosh x - ∑ i ∈ range 5, a i) :=
    (hasSum_nat_add_iff 5).mpr (by rw [sub_add_cancel]; exact Real.hasSum_cosh _)
  have B : HasSum (fun i => b (i+5)) (Real.exp (0.13125 * x ^ 2) - ∑ i ∈ range 5, b i) :=
    (hasSum_nat_add_iff 5).mpr (by
      rw [sub_add_cancel, Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _)
  have t := hasSum_le (fun i => show (0.246 : ℝ) * a (i+5) ≤ b (i+5) from by
    unfold a b
    rw [mul_div_assoc', mul_pow, pow_mul]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have u := mul_le_mul_of_nonneg_right (tail_coeff i) (pow_nonneg (sq_nonneg x) (i+5))
    linarith only [u]) (A.mul_left 0.246) B
  unfold a b at t
  linarith only [t, prefix_poly x]

theorem support_transform {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (support : α → Finset ι)
    (inclusion : ∀ t : Finset ι, (∑ a, if t ⊆ support a then (1 : ℝ) else 0)
      ≤ Fintype.card α * (0.246 : ℝ) ^ t.card) (x : ι → ℝ) :
    (∑ a, ∏ i ∈ support a, Real.cosh (x i)) ≤
      Fintype.card α * Real.exp (0.13125 * ∑ i, x i ^ 2) := by
  let d i := Real.cosh (x i) - 1
  have hd (i : ι) : 0 ≤ d i := sub_nonneg.mpr (Real.one_le_cosh _)
  have coeff (s : Finset ι) :
      ∏ i ∈ s, Real.cosh (x i) =
      ∑ t ∈ (univ : Finset ι).powerset, (if t ⊆ s then (1 : ℝ) else 0) * ∏ i ∈ t, d i := by
    have erase : ((univ : Finset ι).powerset.filter fun t => t ⊆ s) = s.powerset := by
      ext t
      simp
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, erase, ← prod_one_add]
    simp [d]
  simp_rw [coeff]
  rw [sum_comm]
  refine le_trans (b := Fintype.card α * ∏ i, (1 + 0.246 * d i)) ?_ ?_
  · rw [prod_one_add, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_mul, prod_mul_distrib, prod_const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (inclusion t) (prod_nonneg fun i _ => hd i)
  · rw [mul_sum, Real.exp_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (hd i))) (fun i _ => sparse_cosh (x i))

end AkitaOriginal
