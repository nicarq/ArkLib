import PoolMasks
import Uniform

open Finset AkitaAnnulus
open scoped Classical

noncomputable section
namespace AkitaOriginal.Stock

theorem uPr_mean {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    uPr Ω P = mean fun ω => if P ω then 1 else 0 := by
  rw [uPr_eq,cardP_eq]
  unfold mean
  rw [← mul_sum, ← sum_filter]
  simp [div_eq_mul_inv, mul_comm]

theorem stock_pool_short {n W : ℕ} (hs : PoolSize n W) :
    mean (fun a : RawPool n => if stockPool W a = none then 1 else 0) ≤ 1 / 2 ^ 79 := by
  have hh := pool_short hs stockFilter
  rw [uPr_mean] at hh
  apply le_trans _ hh
  apply mean_mono
  intro a
  have hp : stockPool W a = none ↔ #(univ.filter fun i => accB stockFilter (a i) = true) < W := by
    rw [← not_le, ← stockPool_isSome]
    cases stockPool W a <;> simp
  by_cases he : stockPool W a = none
  · simp [he,hp.mp he]
  · simp [he,mt hp.mpr he]

theorem pool_runout (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6) :
    mean (fun a : Attempt h => if masks a = none then 1 else 0) ≤ 1 / 2 ^ 79 := by
  rcases hh with rfl | rfl | rfl
  · simp only [masks, show ¬ 4 < 4 by decide, show 4 ≠ 0 by decide, ↓reduceIte]
    exact stock_pool_short size4
  · simp only [masks, show ¬ 5 < 4 by decide, show 5 ≠ 0 by decide, ↓reduceIte]
    exact stock_pool_short size5
  · simp only [masks, show ¬ 6 < 4 by decide, show 6 ≠ 0 by decide, ↓reduceIte]
    exact stock_pool_short size6

theorem stock_pool_full (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6) :
    1 - 1 / 2 ^ 79 ≤ mean (fun a : Attempt h => if masks a = none then 0 else 1) := by
  have he := sub_le_sub_left (pool_runout h hh) 1
  refine he.trans ?_
  rw [← mean_const (α := Attempt h) 1, ← mean_sub]
  apply mean_mono
  intro a
  split <;> norm_num [mean_const]

def tupleRows {W : ℕ} {I : Finset (Fin 128 → ℤ)} (ρ : Fin W → ↥I) : PoolRows W :=
  fun r => (ρ r).val

private theorem tuple_count (W : ℕ) (I : Finset (Fin 128 → ℤ)) (A : PoolRows W → Prop) :
    cardP (fun ρ : Fin W → ↥I => A (tupleRows ρ)) =
    #((Fintype.piFinset fun _ : Fin W => I).filter A) := by
  rw [cardP_eq]
  refine card_bij (fun ρ _ => tupleRows ρ) ?_ ?_ ?_
  · intro ρ h
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => (ρ r).property, (mem_filter.mp h).2⟩
  · intro ρ _ σ _ he
    exact funext fun r => Subtype.ext (congrFun he r)
  · intro t h
    obtain ⟨hi,ha⟩ := mem_filter.mp h
    exact ⟨fun r => ⟨t r, Fintype.mem_piFinset.mp hi r⟩,mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩

theorem pool_comparison {I : Finset (Fin 128 → ℤ)} (hi : I.Nonempty)
    {n W : ℕ} {g : ℝ} (hl : PoolLaw stockFilter I W n g) (hg : 0.9927 ≤ g)
    (A : PoolRows W → Prop) :
    0.9927 * mean (fun ρ : Fin W → ↥I => if A (tupleRows ρ) then 1 else 0) ≤
      mean (fun a : RawPool n => if ∃ m, stockPool W a = some m ∧
        ∃ t : PoolRows W, matchesRows m t ∧ A t then 1 else 0) := by
  rw [← uPr_mean, uPr_eq, tuple_count, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  push_cast
  have hp : 0 < (#I : ℝ) := by exact_mod_cast hi.card_pos
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hp W), mul_comm _ ((#I : ℝ) ^ W)]
  refine le_trans (mul_le_mul_of_nonneg_right hg (by positivity)) ?_
  refine (hl A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [uPr_mean]
  apply mean_mono
  intro a
  split
  · rename_i he
    obtain ⟨t,ht,_,ha⟩ := he
    obtain ⟨m,hm,hh⟩ := stockPool_selected ht
    exact le_of_eq (ite_eq_left ⟨m,hm,t,hh,ha⟩).symm
  · split <;> norm_num

end AkitaOriginal.Stock
