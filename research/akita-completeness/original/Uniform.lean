import Fourth
import Exceptional
import StockPayload

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

theorem block_fourth (d v : ℝ) :
    13.07 * v ^ 2 + 35.66 * v * d + 15.87 * d ^ 2 ≤ 16.5 * (v + d) ^ 2 := by
  nlinarith only [sq_nonneg (d - 19 / 9 * v), sq_nonneg v]

variable {Ω : Type} [Fintype Ω]

def fourthBound (y : Ω → ℝ) : Prop :=
  mean (fun ω => y ω ^ 4) ≤ 16.5 * mean (fun ω => y ω ^ 2) ^ 2

theorem fourthBound_of_blocks (y : Ω → ℝ)
    {v d : ℝ} (h₂ : mean (fun ω => y ω ^ 2) = v + d)
    (h₄ : mean (fun ω => y ω ^ 4) ≤ 13.07 * v ^ 2 + 35.66 * v * d + 15.87 * d ^ 2) :
    fourthBound y := by
  rw [fourthBound,h₂]
  exact h₄.trans (block_fourth d v)

variable [Nonempty Ω]


theorem uniform_lower (y : Ω → ℝ) (hy : mean y = 0) (h₄ : fourthBound y) :
    0.464 / 16.5 ≤ mean (fun ω => if y ω ≤ 0 then 1 else 0) := by
  by_cases hv : 0 < mean (fun ω => y ω ^ 2)
  · have h := fourth_lower y hy hv (by norm_num : (0 : ℝ) < 16.5) rfl h₄
    exact le_trans (by norm_num) h
  have hc : 0 < (Fintype.card Ω : ℝ)⁻¹ := by positivity
  have hz (ω : Ω) : y ω = 0 := by
    have h := Finset.single_le_sum (f := fun a => (Fintype.card Ω : ℝ)⁻¹ * y a ^ 2)
      (fun _ _ => by positivity) (mem_univ ω)
    change _ ≤ mean (fun a => y a ^ 2) at h
    by_contra hn
    exact hv (lt_of_lt_of_le (mul_pos hc (sq_pos_of_ne_zero hn)) h)
  simp only [hz, le_refl, ↓reduceIte, mean_const]
  norm_num

def sourceNorm (h : ℕ) (x : Vector) : ℤ :=
  energy ((level h).blocks * (level h).columns * 128) x

def size (h : ℕ) : ℕ := (level h).columns * 128

def cap (h : ℕ) : ℤ :=
  if h = 4 then 776026197 else if h = 5 then 1457283367 else 1135350370

def centered (h : ℕ) (x : Vector) (m : Mask) : ℝ :=
  (energy (size h) (response (level h) x m) : ℝ) - 31 * sourceNorm h x

def encoded (h : ℕ) (z : Vector) : Prop :=
  if h = 6 then inRange 16384 (-32768) 32767 z
  else inRange (size h) (-2080) 2015 z

def transfer (h : ℕ) (μ : Ω → Mask) : Prop :=
  ∀ (x : Vector) (P : Vector → Prop),
    0.9927 * mean (fun ω => if P (response (level h) x (μ ω)) then 1 else 0) ≤
      mean (fun a : Attempt h =>
        if ∃ m, masks a = some m ∧ P (response (level h) x m) then 1 else 0)

theorem inner_admission (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6)
    (x : Vector) (μ : Ω → Mask) (pool : transfer h μ)
    (cut : 31 * sourceNorm h x ≤ cap h)
    (h₁ : mean (fun ω => centered h x (μ ω)) = 0)
    (h₄ : fourthBound (fun ω => centered h x (μ ω)))
    (cost : mean (fun ω => if centered h x (μ ω) ≤ 0 ∧
      ¬ encoded h (response (level h) x (μ ω)) then 1 else 0) ≤ 0.002937) :
    1 / 40 ≤ admission h x := by
  have hl := uniform_lower (fun ω => centered h x (μ ω)) h₁ h₄
  let P := fun m => admits h (response (level h) x m)
  have ok (m : Mask) (hm : centered h x m ≤ 0)
      (he : encoded h (response (level h) x m)) : P m := by
    have hn : energy (size h) (response (level h) x m) ≤ cap h := by
      apply le_trans _ cut
      unfold centered at hm
      exact_mod_cast sub_nonpos.mp hm
    change admits h (response (level h) x m)
    rcases hh with rfl | rfl | rfl
    · exact ⟨he, hn⟩
    · exact ⟨he, hn⟩
    · exact (terminal_admits _).mpr ⟨he, hn⟩
  have hb : mean (fun ω => if centered h x (μ ω) ≤ 0 then 1 else 0) ≤
      mean (fun ω => if P (μ ω) then 1 else 0) +
      mean (fun ω => if centered h x (μ ω) ≤ 0 ∧
        ¬ encoded h (response (level h) x (μ ω)) then 1 else 0) := by
    rw [← mean_add]
    apply mean_mono
    intro ω
    by_cases hy : centered h x (μ ω) ≤ 0
    · by_cases he : encoded h (response (level h) x (μ ω))
      · simp [hy, he, ok _ hy he]
      · simp only [hy, he, ↓reduceIte, true_and, not_false_eq_true]
        split <;> norm_num
    · simp only [hy, ↓reduceIte, false_and]
      split <;> norm_num
  refine le_trans ?_ ((pool x (admits h)).trans ?_)
  · linarith only [hl, cost, hb]
  · unfold admission
    apply mean_mono
    intro a
    split
    · rename_i hpass
      obtain ⟨m, hm, hp⟩ := hpass
      simp [trial, hm, show admits h _ from hp]
    · split <;> norm_num

end AkitaOriginal.Stock
