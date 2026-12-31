import RetainedBudget

open Finset
noncomputable section
namespace AkitaOriginal.Stock

private def probeMean {ι : Type} [Fintype ι] (w : ι → ℝ) (j : ι → ℕ) (n : ℕ) (p : ℝ) :=
  ∑ i, w i * p ^ j i * (1-p) ^ (n-j i)

private theorem probeFloor {ι : Type} [Fintype ι] (w : ι → ℝ) (j : ι → ℕ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hj : ∀ i, j i ≤ n)
    {u p : ℝ} (hu : 0 ≤ u) (hup : u ≤ p) (hp : p ≤ 1)
    (cover : 1 - 40*u ≤ probeMean w j n u) :
    (1 - 40*u) * (1-p)^n ≤ probeMean w j n p * (1-u)^n := by
  have hp' := sub_nonneg.mpr hp
  have hu' := sub_nonneg.mpr (hup.trans hp)
  refine le_trans (mul_le_mul_of_nonneg_right cover (pow_nonneg hp' n)) ?_
  unfold probeMean
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  let k := j i
  have he : k + (n-k) = n := Nat.add_sub_of_le (hj i)
  have hpow (x : ℝ) : x^n = x^k * x^(n-k) := by rw [← pow_add, he]
  have h := pow_le_pow_left₀ (mul_nonneg hu hp')
    (show u*(1-p) ≤ p*(1-u) by linarith only [hup]) k
  have hf := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (hw i) (pow_nonneg hu' (n-k))) (pow_nonneg hp' (n-k)))
  rw [hpow (1-p), hpow (1-u)]
  change w i * u^k * (1-u)^(n-k) * ((1-p)^k * (1-p)^(n-k)) ≤
    w i * p^k * (1-p)^(n-k) * ((1-u)^k * (1-u)^(n-k))
  simp only [mul_pow] at hf
  convert hf using 1 <;> ring

#print axioms probeFloor

end AkitaOriginal.Stock
