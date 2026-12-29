import PoolSecant

open Finset EarlyRows
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

private theorem mean_exp_sum {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (t : ι → α → ℝ) (θ : ℝ) :
    mean (fun a : ι → α => Real.exp (θ * ∑ i, t i (a i))) =
      ∏ i, mean (fun c => Real.exp (θ * t i c)) := by
  simp only [mul_sum, Real.exp_sum]
  simp only [mean, ← mul_sum]
  simpa only [uE, div_eq_inv_mul] using uE_pi (fun i c => Real.exp (θ * t i c))

def colCharge (x : Vector) (p : Fin 256) : ℝ :=
  32 * (1 + 1150000000 * ((∑ i : Fin 8, cellSq x 256 i.val p.val) / 401408))

theorem colCharge_nn (x : Vector) (p : Fin 256) : 0 ≤ colCharge x p := by
  have h := sum_nonneg (s := (univ : Finset (Fin 8))) (fun i _ => cellSq_nn x 256 i.val p.val)
  unfold colCharge
  positivity

def fourthScalar (x : Vector) (p : Fin 256) (k : Fin 128) (ρ : InnerTrials 4) : ℤ :=
  response four x (innerMask 4 ρ) (p.val * 128 + k.val)

theorem fourth_mgf (hc : 13 * #(AkitaFilter.shell 128 31) ≤ 20 * #core)
    {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x)
    (p : Fin 256) (k : Fin 128) {θ : ℝ} (ht : |θ| = 1 / 48) :
    mean (fun ρ => Real.exp (θ * (fourthScalar x p k ρ : ℝ))) ≤ colCharge x p := by
  have he (ρ : InnerTrials 4) : (fourthScalar x p k ρ : ℝ) =
      ∑ i : Fin 8, rowDot (twistCell x 256 i.val p.val k) (ρ i) :=
    response_grid (s := four) rfl rfl x ρ p k
  simp_rw [he]
  erw [mean_exp_sum (fun i : Fin 8 => rowDot (twistCell x 256 i.val p.val k))]
  obtain ⟨hb,hg,hl⟩ := fourth_cells hx
  refine le_trans ?_ (eight_secant (fun i : Fin 8 => cellSq x 256 i.val p.val)
    (fun i => cellSq_nn _ _ _ _) (fun i => hg _ _) (hl _))
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => cell_mgf hc hb ht _ _ _ _)
  unfold mean
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (Real.exp_pos _).le

private theorem overflow_cost :
    Real.exp (-(2016 / 48)) + Real.exp (-(2081 / 48)) ≤ 725 / 10 ^ 21 := by
  have h := add_le_add (exp_neg_le (x := 2016 / 48) (by norm_num))
    (exp_neg_le (x := 2081 / 48) (by norm_num))
  rw [← Rat.cast_add] at h
  rw [show ((2016 / 48 : ℚ) : ℝ) = 2016 / 48 by norm_num,
    show ((2081 / 48 : ℚ) : ℝ) = 2081 / 48 by norm_num] at h
  apply h.trans
  rw [show (725 / 10 ^ 21 : ℝ) = ((725 / 10 ^ 21 : ℚ) : ℝ) by norm_num,
    Rat.cast_le]
  decide +kernel

private theorem overflow_le (z : ℤ) :
    (if -2080 ≤ z ∧ z ≤ 2015 then (0 : ℝ) else 1) ≤
      Real.exp (-(2016 / 48)) * Real.exp ((1 / 48) * z) +
      Real.exp (-(2081 / 48)) * Real.exp ((-(1 / 48)) * z) := by
  rw [← Real.exp_add, ← Real.exp_add]
  split
  · positivity
  · rename_i hz
    rcases show 2016 ≤ z ∨ z ≤ -2081 by omega with hu | hd
    · have hu' : (2016 : ℝ) ≤ z := by exact_mod_cast hu
      exact (Real.one_le_exp_iff.mpr (by linarith only [hu'])).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hd' : (z : ℝ) ≤ -2081 := by exact_mod_cast hd
      exact (Real.one_le_exp_iff.mpr (by linarith only [hd'])).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)

def overflow (x : Vector) (p : Fin 256) (k : Fin 128) (ρ : InnerTrials 4) : ℝ :=
  if -2080 ≤ fourthScalar x p k ρ ∧ fourthScalar x p k ρ ≤ 2015 then 0 else 1

theorem overflow_mean (hc : 13 * #(AkitaFilter.shell 128 31) ≤ 20 * #core)
    {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x) (p : Fin 256) (k : Fin 128) :
    mean (overflow x p k) ≤ 725 / 10 ^ 21 * colCharge x p := by
  refine (mean_mono (fun ρ => overflow_le (fourthScalar x p k ρ))).trans ?_
  rw [mean_add, mean_scale, mean_scale]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right overflow_cost (colCharge_nn x p))
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (fourth_mgf hc hx p k (by norm_num)) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left (fourth_mgf hc hx p k (by norm_num)) (Real.exp_pos _).le)

end AkitaOriginal.Stock
