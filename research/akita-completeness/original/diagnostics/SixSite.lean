import RetainedBudget
import Mathlib.Analysis.Convex.Jensen

open Finset
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock.Retained

private theorem grouped {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (σ : Fin 6 → Equiv.Perm ι) (hs : ∀ r i, w (σ r i) = w i)
    (d : ℝ) (u : Fin 6 → ι → ℝ) (F : ℝ → ℝ) (hc : ConvexOn ℝ Set.univ F) :
    F (d + ∑ r, ∑ i, w i * u r i) ≤ ∑ i, w i * F (d + ∑ r, u r (σ r i)) := by
  have he (r : Fin 6) : ∑ i, w i * u r (σ r i) = ∑ i, w i * u r i := by
    simpa only [hs] using Equiv.sum_comp (σ r) (fun i => w i * u r i)
  have h := hc.map_sum_le (t := univ) (fun i _ => hw i) ht
    (fun i _ => Set.mem_univ (d + ∑ r, u r (σ r i)))
  simp only [smul_eq_mul] at h
  convert h using 2
  simp only [mul_add, sum_add_distrib, ← sum_mul, ht, one_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  simp_rw [he]

private def reject : OutputTest := fun _ _ x => 1 - admission 3 x

private def selected (B : OutputTest) : OutputTest := fun u p x =>
  min 1 (retryWeight 4096 (admission 2 x) * B u p x)

private theorem transfer (f : Coefficients) (r : Query) (G B : OutputTest)
    (hu : UnitCost G) (hle : ∀ u p x, G u p x ≤ reject u p x)
    (hb : ∀ ω x, reached f r ω 2 = some x →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ B ω.1 ω.2.1 x) :
    outputMean f r 3 G ≤ outputMean f r 2 (selected B) := by
  have step : outputMean f r 3 G = outputMean f r 2 (full r 2 G) :=
    outputMean_step f r 2 (by decide) G
  rw [step]
  refine mean_mono fun ω => ?_
  cases he : reached f r ω 2 with
  | none => simp only [paid, le_refl]
  | some x =>
    refine le_min (hu.step r 2 _ _ _).2 ?_
    apply mul_le_mul_of_nonneg_left _ (retryWeight_nonneg 4096 (admission_bounds 2 x).2)
    refine le_trans ?_ (hb ω x he)
    refine mean_mono fun a => ?_
    cases trial x a with
    | none => simp only [paid, le_refl]
    | some m => exact hle ω.1 ω.2.1 (next ω.1 (level 2) (point r ω.2.1 2) x m)

private theorem both (f : Coefficients) (r : Query) (A : OutputInvariant) (B : OutputTest)
    (hb : ∀ ω x, reached f r ω 2 = some x →
      freshStep r 2 reject ω.1 ω.2.1 x ≤ B ω.1 ω.2.1 x) :
    exhaustion f r 3 ≤ outputMean f r 2 (selected B) ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ outputMean f r 2 (selected B) := by
  have h (u p x) : failure 3 u p x ≤ reject u p x := by
    obtain ⟨hn,hu⟩ := admission_bounds 3 x
    exact pow_le_of_le_one (sub_nonneg.mpr hu) (sub_le_self 1 hn) (by decide : 4096 ≠ 0)
  rw [mass_of_failure,first_passes f r A (by decide) (bill_bound _ _)]
  refine ⟨transfer f r _ B (unit_failure 3) h hb, transfer f r _ B (bill_bound _ _) ?_ hb⟩
  intro u p x
  rw [bill_eq]
  refine max_le (h _ _ _) ?_
  change 1 - 40 * admission 3 x ≤ 1 - admission 3 x
  linarith only [(admission_bounds 3 x).1]

#print axioms grouped
#print axioms transfer
#print axioms both

end AkitaOriginal.Stock.Retained
