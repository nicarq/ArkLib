import PoolTransfer
import EarlyFold

open Finset EarlyRows
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

theorem mean_sum_finite {α ι : Type} [Fintype α] [Fintype ι] (F : ι → α → ℝ) :
    mean (fun x => ∑ i, F i x) = ∑ i, mean (F i) := by
  simp only [mean, Finset.mul_sum]
  rw [sum_comm]

private theorem mean_uE {α : Type} [Fintype α] (F : α → ℝ) :
    mean F = uE α F := by
  rw [mean, ← mul_sum, uE, div_eq_inv_mul]

theorem mean_index {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]
    (i : ι) (f : α → ℝ) : mean (fun ρ : ι → α => f (ρ i)) = mean f := by
  rw [mean_uE, mean_uE]
  exact uE_eval i f

private theorem mean_cross_zero {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (f g : α → ℝ) (h : mean f = 0) :
    mean (fun ρ : ι → α => f (ρ i) * g (ρ j)) = 0 := by
  let q (l : ι) (x : α) := (if l = i then f x else 1) * (if l = j then g x else 1)
  have he (ρ : ι → α) : ∏ l, q l (ρ l) = f (ρ i) * g (ρ j) := by
    simp only [q, prod_mul_distrib]
    simp
  rw [mean_uE] at h ⊢
  have ht := uE_pi q
  simp only [he] at ht
  rw [ht]
  apply prod_eq_zero (mem_univ i)
  simpa [q, hij] using h

theorem mean_independent_sq {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]
    (f : ι → α → ℝ) (h : ∀ i, mean (f i) = 0) :
    mean (fun ρ : ι → α => (∑ i, f i (ρ i)) ^ 2) = ∑ i, mean (fun c => f i c ^ 2) := by
  simp only [sq, sum_mul_sum]
  rw [mean_sum_finite (fun i (ρ : ι → α) => ∑ j, f i (ρ i) * f j (ρ j))]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_sum_finite (fun j (ρ : ι → α) => f i (ρ i) * f j (ρ j)), sum_eq_single i]
  · exact mean_index i (fun c => f i c * f i c)
  · exact fun j _ hji => mean_cross_zero hji.symm (f i) (f j) (h i)
  · simp

def rowDot (t : Fin 128 → ℝ) (c : ↥core) := ∑ i : Fin 128, t i * (c.val i : ℝ)

theorem rowDot_mean (t : Fin 128 → ℝ) : mean (rowDot t) = 0 := by
  unfold rowDot
  rw [mean_sum_finite (fun i (c : ↥core) => t i * (c.val i : ℝ))]
  refine sum_eq_zero fun i _ => ?_
  rw [mean_scale, mean, ← mul_sum, ← sum_subtype core (fun _ => Iff.rfl)
    (fun c => (c i : ℝ)), ← Int.cast_sum, core_isotropic.mean]
  rw [Int.cast_zero, mul_zero, mul_zero]

theorem rowDot_second (t : Fin 128 → ℝ) :
    mean (fun c : ↥core => rowDot t c ^ 2) = 31 / 128 * ∑ i, t i ^ 2 := by
  have hp : 0 < (#core : ℝ) := by exact_mod_cast core_nonempty.card_pos
  unfold rowDot
  rw [mean, ← mul_sum, Fintype.card_coe, ← sum_subtype core (fun _ => Iff.rfl)
    (fun c => (∑ i, t i * (c i : ℝ)) ^ 2)]
  have hv := AkitaFilter.innerSet_second_moment rfl t
  change ∑ c ∈ core, (∑ i, t i * (c i : ℝ)) ^ 2 = (#core : ℝ) * (31 / 128) * ∑ i, t i ^ 2 at hv
  rw [hv, mul_assoc (#core : ℝ), inv_mul_cancel_left₀ hp.ne']

end AkitaOriginal.Stock
