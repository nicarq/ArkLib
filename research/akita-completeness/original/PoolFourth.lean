import PoolTail
import ShellBound

open Finset
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

private theorem overflow_nn (x : Vector) (p : Fin 256) (k : Fin 128) (ρ : InnerTrials 4) :
    0 ≤ overflow x p k ρ := by
  unfold overflow
  split <;> norm_num

theorem overflow_sum (x : Vector) (ρ : InnerTrials 4)
    (h : ¬encoded 4 (response (level 4) x (innerMask 4 ρ))) :
    1 ≤ ∑ p, ∑ k, overflow x p k ρ := by
  change ¬inRange 32768 (-2080) 2015 (response four x (innerMask 4 ρ)) at h
  unfold inRange at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hi' := not_imp.mp hi
  have hlt := mem_range.mp hi'.1
  let p : Fin 256 := ⟨i / 128, by omega⟩
  let k : Fin 128 := ⟨i % 128, Nat.mod_lt _ (by decide)⟩
  refine le_trans ?_ (single_le_sum (f := fun p => ∑ j, overflow x p j ρ)
    (fun p _ => sum_nonneg fun j _ => overflow_nn x p j ρ) (mem_univ p))
  refine le_trans ?_ (single_le_sum (f := fun j => overflow x p j ρ)
    (fun j _ => overflow_nn x p j ρ) (mem_univ k))
  have he : p.val * 128 + k.val = i := by dsimp [p,k]; omega
  simp only [overflow, fourthScalar, he, hi'.2, ↓reduceIte, le_refl]

private theorem union_mean {α : Type} [Fintype α]
    (cost : Fin 256 → ℝ) (F : Fin 256 → Fin 128 → α → ℝ)
    (h : ∀ p k, mean (F p k) ≤ 725 / 10 ^ 21 * cost p) :
    mean (fun ρ => ∑ p, ∑ k, F p k ρ) ≤ 128 * (725 / 10 ^ 21) * ∑ p, cost p := by
  rw [mean_sum_finite (fun p ρ => ∑ k, F p k ρ), mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mean_sum_finite (F p)]
  apply (sum_le_sum (s := univ) (fun k _ => h p k)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

private theorem core_fraction : 13 * #(AkitaFilter.shell 128 31) ≤ 20 * #core :=
  Eq.subst (motive := fun A : Finset (Fin 128 → ℤ) => 13 * #(AkitaFilter.shell 128 31) ≤ 20 * #A)
    (show AkitaFilter.innerSet 128 = core from rfl) (ShellBound.inner_mass (d := 128) rfl)

def rangeFailure (h : ℕ) (x : Vector) : ℝ :=
  mean fun ρ : InnerTrials h =>
    if encoded h (response (level h) x (innerMask h ρ)) then 0 else 1

theorem rangeLoss_le (h : ℕ) (x : Vector) : rangeLoss h x ≤ rangeFailure h x := by
  unfold rangeLoss rangeFailure
  refine mean_mono fun ρ => ?_
  split_ifs <;> norm_num
  rename_i hc he
  exact hc.2 he

private theorem fourth_union {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x) :
    rangeFailure 4 x ≤ 128 * (725 / 10 ^ 21) * ∑ p, colCharge x p := by
  refine le_trans ?_ (union_mean (colCharge x) (overflow x) (overflow_mean core_fraction hx))
  unfold rangeFailure
  refine mean_mono fun ρ => ?_
  split
  · exact sum_nonneg fun p _ => sum_nonneg fun k _ => overflow_nn x p k ρ
  · rename_i h
    exact overflow_sum x ρ h

theorem colCharge_sum (x : Vector) :
    ∑ p, colCharge x p =
      32 * (256 + 1150000000 * ((sourceNorm 4 x : ℝ) / 401408)) := by
  unfold colCharge sourceNorm
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    Nat.cast_ofNat, mul_one, ← mul_sum, ← sum_div, sum_comm, source_grid]
  rfl

theorem fourth_range_unconditional {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x) : rangeFailure 4 x ≤ 0.000875 := by
  have h := fourth_union hx
  obtain ⟨_, hg, hl⟩ := fourth_cells hx
  have hb (p : Fin 256) : (∑ r : Fin 8, cellSq x 256 r.val p.val) ≤ 401632 := by
    rw [Fin.sum_univ_castSucc (fun r : Fin 8 => cellSq x 256 r.val p.val)]
    refine (add_le_add (sum_le_sum (s := univ) (fun (r : Fin 7) _ =>
      hg r.castSucc.val p.val)) (hl p.val)).trans ?_
    norm_num
  have hh (p : Fin 256) : colCharge x p ≤ 32 * (1 + 1150000000 * (401632 / 401408)) := by
    unfold colCharge
    linarith only [hb p]
  refine le_trans (h.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ => hh p))
    (by norm_num))) ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat]
  norm_num

theorem fourth_range_loss {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x) (he : sourceNorm 4 x ≤ 28000000) :
    rangeFailure 4 x ≤ 0.000239 := by
  have h := fourth_union hx
  rw [colCharge_sum] at h
  have h' : (sourceNorm 4 x : ℝ) ≤ 28000000 := by exact_mod_cast he
  linarith only [h, h']

theorem fourth_range_cut {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x) (he : 31 * sourceNorm 4 x ≤ cap 4) :
    rangeFailure 4 x ≤ 0.000213 := by
  have h := fourth_union hx
  rw [colCharge_sum] at h
  change 31 * sourceNorm 4 x ≤ 776026197 at he
  have h' : (sourceNorm 4 x : ℝ) ≤ 25033103 := by
    exact_mod_cast (show sourceNorm 4 x ≤ 25033103 by omega)
  linarith only [h, h']

theorem fourth_admission {f : Coefficients} {r : Query} {ω : Coins} {x : Vector}
    (hx : reached f r ω 4 = some x)
    (cut : 31 * sourceNorm 4 x ≤ cap 4)
    (fourth : fourthBound (fun ρ => centered 4 x (innerMask 4 ρ))) :
    1 / 40 ≤ admission 4 x := by
  apply filtered_admission 4 (by decide) x cut fourth
  exact (rangeLoss_le _ _).trans (le_trans (fourth_range_cut hx cut) (by norm_num))

end AkitaOriginal.Stock
