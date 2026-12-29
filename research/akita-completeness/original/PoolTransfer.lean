import PoolPrices
import ShellAnnulus

open Finset AkitaAnnulus
open scoped Classical

noncomputable section
namespace AkitaOriginal.Stock

instance : Nonempty ↥core := core_nonempty.to_subtype

abbrev InnerTrials (h : ℕ) := Fin (level h).blocks → ↥core

def innerMask (h : ℕ) (ω : InnerTrials h) := asMask (tupleRows ω)

private theorem factor_lower (W : ℕ) (hw : W ≤ 8) :
    (0.9927 : ℝ) ≤ (1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ W := by
  refine le_trans (b := (1 - 1 / 2 ^ 79 : ℝ) * (1 - 91 / 100000) ^ 8) (by norm_num) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hw) (by norm_num)

theorem raw_transfer {n : ℕ} {s : Level} (hs : PoolSize n s.blocks) (hw : s.blocks ≤ 8)
    (hd : s.degree = 128) (hc : s.carrier = 128)
    (x : Vector) (P : Vector → Prop) :
    0.9927 * mean (fun ρ : Fin s.blocks → ↥core =>
      if P (response s x (asMask (tupleRows ρ))) then 1 else 0) ≤
    mean (fun a : RawPool n =>
      if ∃ m, stockPool s.blocks a = some m ∧ P (response s x m) then 1 else 0) := by
  let A := fun t : PoolRows s.blocks => P (response s x (asMask t))
  refine (pool_comparison core_nonempty (core_law hs stockFilter Incidence.annulus128) (factor_lower _ hw) A).trans ?_
  apply mean_mono
  intro a
  split
  · rename_i good
    obtain ⟨m, hm, t, ht, ha⟩ := good
    have hpass : P (response s x m) := (response_selected hd hc x ht).symm ▸ ha
    exact le_of_eq (ite_eq_left ⟨m, hm, hpass⟩).symm
  · split <;> norm_num

theorem inner_transfer (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6)
    : transfer h (innerMask h) := by
  intro x P
  have hh0 : h ≠ 0 := by omega
  have he : ¬ h < 4 := by omega
  simp only [masks, he, hh0, ↓reduceIte]
  rcases hh with rfl | rfl | rfl
  · exact raw_transfer (s := four) size4 (by decide) rfl rfl x P
  · exact raw_transfer (s := five) size5 (by decide) rfl rfl x P
  · exact raw_transfer (s := terminal) size6 (by decide) rfl rfl x P

end AkitaOriginal.Stock
