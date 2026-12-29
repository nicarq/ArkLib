import OAI.Combinatorics.EditApproximation.Probability.BernsteinFinite
import OAI.Combinatorics.BalancedRyser.Probability.WithoutReplacementCoupling

open MeasureTheory ProbabilityTheory Finset
open OAI.EditApproximation OAI.Balanced.WithoutReplacement

namespace AkitaOriginal

theorem support_statistic (f : Fin 128 → ℝ) {B : ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) :
    finiteVariance (univ.powersetCard 31) (fun s => ∑ i ∈ s, f i) ≤ 31 * B ^ 2 := by
  have hb := (hf 0).1.trans (hf 0).2
  have hn : 31 ≤ (univ : Finset (Fin 128)).card := by simp
  have h := finiteVariance_powersetCard_le univ 31 (fun s => ∑ i ∈ s, f i) hb hn
  norm_num at h
  apply h
  intro s _ a ha b hbs
  rw [Finset.sum_insert (by simp [hbs]), ← Finset.add_sum_erase s f ha, add_sub_add_right_eq_sub]
  exact abs_sub_le_iff.mpr ⟨by linarith [(hf a).2, (hf b).1], by linarith [(hf b).2, (hf a).1]⟩

def ImageScale (B V d : ℝ) : Prop :=
  (B = 85 ∧ V = 377644800 ∧ d = 272007) ∨
  (B = 341 ∧ V = 1409571072 ∧ d = 531255) ∨
  (B = 1365 ∧ V = 10883273856 ∧ d = 1489881)

theorem image_grid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → ℝ)
    {B V d : ℝ} (hs : ImageScale B V d) (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hc : ∀ i, (∫ ω, X i ω ∂μ) = 0) (hb : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ B)
    (hv : (∑ i, ∫ ω, (X i ω) ^ 2 ∂μ) ≤ V) :
    μ.real {ω | d ≤ ∑ i, X i ω} ≤ Real.exp (-96) := by
  have h : 0 < B ∧ 0 < V ∧ 0 < d ∧ -d ^ 2 / (2 * V + 2 / 3 * B * d) ≤ -96 := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  exact (finite_bernstein_upper μ X B V d h.1 h.2.1 h.2.2.1 hi hm hint hc hb hv).trans
    (Real.exp_le_exp.mpr h.2.2.2)

end AkitaOriginal
