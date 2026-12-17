import DigitMix

open Finset
namespace AkitaMixed

theorem cosinePair (x y : ℝ) :
    (Real.cos (x+y) + Real.cos (x-y))/2 = Real.cos x * Real.cos y := by
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem cosineDomination (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi-x) :
    |Real.cos y| ≤ Real.cos x := by
  have hl := Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith : y ≤ Real.pi) hxy
  have hr := Real.cos_le_cos_of_nonneg_of_le_pi (hx.trans hxy)
    (by linarith : Real.pi-x ≤ Real.pi) hy
  rw [Real.cos_pi_sub] at hr
  exact abs_le.mpr ⟨hr,hl⟩

theorem productDomination {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (bound : ∀ i, |Real.cos (y i)| ≤ Real.cos (x i)) :
    |∏ i, Real.cos (y i)| ≤ ∏ i, Real.cos (x i) := by
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => bound i)

theorem middleMajorant (m c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ)
    (major : 1000*m ≤ 24980 - 28653*c₁ + 6376*c₂ - 3054*c₃ +
      1481*c₄ - 957*c₅ + 508*c₆ - 281*c₇)
    (h : 0 ≤ c₁) (h₂ : |c₂| ≤ c₁) (h₃ : |c₃| ≤ c₁) (h₄ : |c₄| ≤ c₁)
    (h₅ : |c₅| ≤ c₁) (h₆ : |c₆| ≤ c₁) (h₇ : |c₇| ≤ c₁) :
    m ≤ 2498/100 := by
  simp only [abs_le] at *
  linarith

theorem selectedMiddle (m p : ℝ) (hm : m ≤ 2498/100) (hp : 99528/100000 ≤ p) :
    m / p ≤ 251/10 := by
  rw [div_le_iff₀ (by linarith : 0 < p)]
  linarith

end AkitaMixed
