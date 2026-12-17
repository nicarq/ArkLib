import Moments

open Finset
open scoped Classical

namespace AkitaPivots

variable {I Ω : Type} [Fintype I] [DecidableEq I]

def parityTerm (a : I → Ω → ℝ) (w : Ω → ℝ) (b : I → Bool) (ω : Ω) : ℝ :=
  w ω * ∏ i, if b i then 2 * a i ω - 1 else 1

theorem productExpansion (a : I → Ω → ℝ) (w : Ω → ℝ) :
    ((2 : ℝ)^Fintype.card I) • (fun ω => w ω * ∏ i, a i ω) =
      ∑ b : I → Bool, parityTerm a w b := by
  funext ω
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp only [parityTerm, ← mul_sum]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun i b => if b then 2 * a i ω - 1 else 1)]
  simp [prod_mul_distrib]
  ring

theorem productError (a : I → Ω → ℝ) (w : Ω → ℝ)
    (diff : (Ω → ℝ) →ₗ[ℝ] ℝ) (cost : (I → Bool) → ℝ)
    (bound : ∀ b, |diff (parityTerm a w b)| ≤ cost b) :
    (2 : ℝ)^Fintype.card I * |diff (fun ω => w ω * ∏ i, a i ω)| ≤ ∑ b, cost b := by
  have pos : 0 < (2 : ℝ)^Fintype.card I := by positivity
  have move (g : Ω → ℝ) :
      (2 : ℝ)^Fintype.card I * |diff g| = |diff (((2 : ℝ)^Fintype.card I) • g)| := by
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos pos]
  rw [move, productExpansion, map_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => bound b)

def precedingTerm (a : I → Ω → ℝ) (w : Ω → ℝ) (b : I → Bool) (ω : Ω) : ℝ :=
  w ω * ∏ i, if b i then -a i ω else 1

theorem firstHitComparison (a : I → Ω → ℝ) (w : Ω → ℝ)
    (diff : (Ω → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ)
    (bound : ∀ b, |diff (precedingTerm a w b)| ≤ ε) :
    |diff (fun ω => w ω * ∏ i, (1-a i ω))| ≤ (2 : ℝ)^Fintype.card I * ε := by
  have expand : (fun ω => w ω * ∏ i, (1-a i ω)) = ∑ b, precedingTerm a w b := by
    funext ω
    rw [Finset.sum_apply]
    simp only [precedingTerm, ← mul_sum]
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool)
      (fun i b => if b then -a i ω else 1)]
    simp [sub_eq_add_neg, add_comm]
  rw [expand, map_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have total := sum_le_sum (s := univ) (fun b _ => bound b)
  simpa [nsmul_eq_mul] using total

theorem prefixCost (n : ℕ) (gap : ℕ → ℝ) (ε : ℝ)
    (bound : ∀ i < n, |gap i| ≤ (2 : ℝ)^i * ε) :
    |∑ i ∈ range n, gap i| ≤ ((2 : ℝ)^n-1)*ε := by
  have price (k : ℕ) : ∑ i ∈ range k, (2 : ℝ)^i * ε = ((2 : ℝ)^k-1)*ε := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [← price]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => bound i (mem_range.mp hi))

end AkitaPivots
