import RetainedBudget

open Finset
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock

private theorem width (m u v : ℤ)
    (hp : m + u ≤ 495) (hn : -528 ≤ -m + v) (fixed : u = v) :
    m ≤ 511 := by omega

private theorem projected (m d u : ℤ)
    (hp : m + u ≤ 495) (hu : -d ≤ u) :
    m - d ≤ 495 := by omega

private theorem weighted {ι : Type} [Fintype ι] (w a b : ι → ℤ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, a i - b i ≤ 495) :
    2 * (∑ i, w i * a i) ≤ 495 * (∑ i, w i) + ∑ i, w i * (a i + b i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (h i) (hw i)]

private theorem common {α β ι : Type} [Fintype α] [Fintype β] [Nonempty β]
    [Fintype ι] (hit : α → β → ι → Prop) (p : α → ι → ℝ)
    (h : ∀ a i, (mean fun b => if hit a b i then 1 else 0) ≤ p a i) :
    (mean fun ab : α × β => if ∃ i, hit ab.1 ab.2 i then 1 else 0) ≤
      mean fun a => min 1 (∑ i, p a i) := by
  rw [mean_prod_left]
  refine mean_mono fun a => le_min ?_ ?_
  · rw [← mean_const (α := β) 1]
    refine mean_mono fun b => ?_
    simp only [mean_const]
    split <;> norm_num
  · refine le_trans ?_ (sum_le_sum fun i _ => h a i)
    have swap : (∑ i, mean fun b => if hit a b i then 1 else 0) =
        mean (fun b => ∑ i, if hit a b i then (1 : ℝ) else 0) := by
      simp only [mean,mul_sum]
      rw [sum_comm]
    rw [swap]
    refine mean_mono fun b => ?_
    have hn (i : ι) (_ : i ∈ univ) : (0 : ℝ) ≤ if hit a b i then 1 else 0 := by
      split <;> norm_num
    split
    · rename_i hex
      obtain ⟨i,hi⟩ := hex
      simpa only [hi, ↓reduceIte] using single_le_sum hn (mem_univ i)
    · exact sum_nonneg hn

#print axioms width
#print axioms projected
#print axioms weighted
#print axioms common

end AkitaOriginal.Stock
