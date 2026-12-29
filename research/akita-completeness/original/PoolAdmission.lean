import PoolEnergy
import EarlyStock

open Finset EarlyRows
open scoped Classical
noncomputable section

namespace AkitaOriginal.Stock
attribute [local irreducible] AkitaFilter.shell

def rangeLoss (h : ℕ) (x : Vector) :=
  mean (fun ω : InnerTrials h =>
    if centered h x (innerMask h ω) ≤ 0 ∧ ¬ encoded h (response (level h) x (innerMask h ω))
      then (1 : ℝ) else 0)

theorem filtered_admission (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6)
    (x : Vector)
    (cut : 31 * sourceNorm h x ≤ cap h)
    (fourth : fourthBound (fun ω => centered h x (innerMask h ω)))
    (cost : rangeLoss h x ≤ 0.002937) : 1 / 40 ≤ admission h x :=
  inner_admission h hh x (innerMask h) (inner_transfer h hh)
    cut (centered_mean h hh x) fourth cost

theorem packed_bound {z : Vector} (hz : DigitSource 32 z) (i : ℕ) : |pack z i| ≤ 64 := by
  have hh (n : ℕ) : |z n| ≤ 32 := by
    have h := hz n
    norm_num at h
    rw [abs_le]
    omega
  unfold pack
  dsimp only
  split_ifs
  · exact (hh _).trans (by decide)
  · exact (abs_add_le _ _).trans ((add_le_add (hh _) (hh _)).trans (by decide))
  · exact (abs_sub _ _).trans ((add_le_add (hh _) (hh _)).trans (by decide))

theorem terminal_cells {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 6 = some x) : ∀ i, |x i| ≤ 64 := by
  obtain ⟨y,m,_,rfl⟩ := reached_step (n := 5) hx
  change ∀ i, |next ω.1 five (point r ω.2.1 5) y m i| ≤ 64
  rw [next,ite_eq_right (by decide : five ≠ root)]
  exact packed_bound (fold_digits (by decide) ω.1 _ rfl _ y m)

private theorem rowDot_bound (t : Fin 128 → ℝ) (ht : ∀ i, |t i| ≤ 64) (c : ↥core) :
    |rowDot t c| ≤ 31 * 64 := by
  obtain ⟨hc,hk⟩ := ((mem_core _).mp c.property).1
  unfold rowDot
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (i) : |t i * (c.val i : ℝ)| ≤ if c.val i ≠ 0 then 64 else 0 := by
    rcases hc i with he | he | he <;> simp [he,ht]
  refine (sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [← sum_filter, sum_const, hk]
  norm_num

theorem terminal_range (x : Vector) (hx : ∀ i, |x i| ≤ 64) (ρ : InnerTrials 6) :
    encoded 6 (response terminal x (innerMask 6 ρ)) := by
  have bound (p : Fin terminal.columns) (k : Fin 128) :
      |response terminal x (innerMask 6 ρ) (p.val * 128 + k.val)| ≤ 9920 := by
    have ht (r : Fin terminal.blocks) (j : Fin 128) :
        |twistCell x terminal.columns r.val p.val k j| ≤ 64 := by
      simp only [twistCell, tw_eq, sourceCell]
      split <;> simpa using (show |(x _ : ℝ)| ≤ 64 by exact_mod_cast hx _)
    have hh : |(response terminal x (innerMask 6 ρ) (p.val * 128 + k.val) : ℝ)| ≤ 9920 := by
      unfold innerMask
      erw [response_grid (s := terminal) rfl rfl x ρ p k]
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (fun r _ => rowDot_bound _ (ht r) (ρ r))).trans
      rw [sum_const, card_univ, Fintype.card_fin]
      norm_num [terminal]
    exact_mod_cast hh
  change inRange 16384 (-32768) 32767 (response terminal x (innerMask 6 ρ))
  intro i hi
  have hp : i / 128 < 128 := by have := mem_range.mp hi; omega
  have hb := bound ⟨_, hp⟩ ⟨i % 128,Nat.mod_lt _ (by decide)⟩
  dsimp only at hb
  rw [Nat.mul_comm, Nat.div_add_mod, abs_le] at hb
  omega

theorem terminal_range_loss {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 6 = some x) : rangeLoss 6 x = 0 := by
  have he (ρ : InnerTrials 6) : encoded 6 (response (level 6) x (innerMask 6 ρ)) :=
    terminal_range x (terminal_cells hx) ρ
  simp only [rangeLoss, he, not_true_eq_false, and_false, ↓reduceIte, mean_const]

theorem terminal_admission {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 6 = some x)
    (cut : 31 * sourceNorm 6 x ≤ cap 6)
    (fourth : fourthBound (fun ρ => centered 6 x (innerMask 6 ρ))) :
    1 / 40 ≤ admission 6 x := by
  apply filtered_admission 6 (by decide) x cut fourth
  rw [terminal_range_loss hx]
  norm_num

end AkitaOriginal.Stock
