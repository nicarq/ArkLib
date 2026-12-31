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

private theorem clipped_lower {α : Type} [Fintype α] [Nonempty α]
    (price energy miss : α → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hE : 448 * (21.5 - 0.02 - 0.0084) ≤ mean energy)
    (hm : mean miss ≤ 0.0047198061)
    (h : ∀ a, s * (energy a - 28672 * miss a - 650) ≤ price a) :
    s * (448 * (21.5 - 0.02 - 0.0084 - 64 * 0.0047198061) - 650) ≤ mean price := by
  have u := mean_mono h
  rw [mean_scale, mean_sub, mean_sub, mean_scale, mean_const] at u
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hE,hm]) hs) u

private theorem price_floor {α : Type} [Fintype α] [Nonempty α]
    (good : α → Prop) (cost : α → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hgood : (0.9999 : ℝ) ≤ mean (fun x => if good x then 1 else 0))
    (hn : ∀ x, 0 ≤ cost x) (h : ∀ x, good x →
      (488 / 512 * b / 10^9) *
        (448 * (21.5 - 0.02 - 0.0084 - 64 * 0.0047198061) - 650) ≤ cost x) :
    (29.6 ≤ b → 1 / 4096 < mean cost) ∧ (1054 ≤ b → 1 / 128 < mean cost) := by
  let L := (488 / 512 * b / 10^9) * (448 * (21.5 - 0.02 - 0.0084 - 64 * 0.0047198061) - 650)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (by norm_num)
  have u := mul_le_mul_of_nonneg_left hgood hL
  have v : L * 0.9999 ≤ mean cost := by
    refine le_trans u ?_
    rw [← mean_scale]
    refine mean_mono fun x => ?_
    split
    · rw [mul_one]
      apply h x
      assumption
    · rw [mul_zero]
      exact hn x
  dsimp [L] at v
  constructor <;> intro hmin <;> linarith only [v,hmin]

private def charge (U : OutputTest) : OutputTest :=
  fun u p x => min 1 (max 0 (40 * U u p x - 39))

private theorem fresh_mono {g j : OutputTest} (r : Query) (n : ℕ)
    (h : ∀ u p x, g u p x ≤ j u p x) (u : Tape) (p : Points) (x : Vector) :
    freshStep r n g u p x ≤ freshStep r n j u p x := by
  refine mean_mono fun a => ?_
  cases trial x a with
  | none => simp only [paid,le_refl]
  | some m => exact h _ _ _

private theorem at_output (f : Coefficients) (r : Query) (A : OutputInvariant)
    (U : OutputTest) (cert : ∀ u p x, 1 - admission 3 x ≤ U u p x)
    (cost : firstThree f r (charge U) ≤ 2.5792 / 2^136) :
    firstThree f r shortfall ≤ 2.5792 / 2^136 ∧
    law (standard A) f r 3 (bill (standard A) 3) ≤ 2.6 / 2^136 + 1 / 2^149 := by
  have h (u p x) : shortfall u p x ≤ charge U u p x := by
    unfold shortfall deficit charge
    refine le_min (max_le zero_le_one ?_) (max_le_max le_rfl ?_)
    · linarith only [(admission_bounds 3 x).1]
    · linarith only [cert u p x]
  have hs : firstThree f r shortfall ≤ 2.5792 / 2^136 := by
    refine le_trans ?_ cost
    rw [fresh_integral, fresh_integral]
    exact mean_mono fun u => mean_mono fun p =>
      fresh_mono r 0 (fresh_mono r 1 (fresh_mono r 2 h)) u p (native f)
  exact ⟨hs, third_bound f r A hs⟩

#print axioms at_output
#print axioms clipped_lower
#print axioms price_floor
#print axioms grouped
#print axioms transfer
#print axioms both

end AkitaOriginal.Stock.Retained
