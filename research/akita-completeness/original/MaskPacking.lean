import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Analysis.MeanInequalities

open Finset
open scoped Classical

namespace AkitaOriginal.Stock.MaskPacking

private theorem power_average {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ (∑ i, z i ^ k) / (k : ℝ) := by
  have h : 0 < (k : ℝ) := by exact_mod_cast hk
  have H := Real.geom_mean_le_arith_mean univ (fun _ => 1) (fun i => z i ^ k)
    (fun _ _ => zero_le_one) (by simpa using h) (fun i _ => pow_nonneg (hz i) _)
  simp only [Real.rpow_one, prod_pow, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at H
  rw [← Real.rpow_natCast_mul (prod_nonneg (fun i _ => hz i)), mul_inv_cancel₀ h.ne',
    Real.rpow_one] at H
  exact H

variable {E A X : Type} [Fintype E] [Fintype A] [Fintype X]

theorem fourier_sum (M : Matroid E) [M.Finite] {k : ℕ} (hk : 0 < k)
    (hs : ∀ S ⊆ M.E, k * (M.rank - M.rk S) ≤ (M.E \ S).ncard)
    (L : E → X → A) (hb : ∀ S, M.IsBase S →
      Function.Bijective (fun x : X => fun e : S => L e x))
    (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hu : ∀ a, f a ≤ 1) :
    ∑ x, ∏ e, f (L e x) ≤ (∑ a, f a ^ k) ^ M.rank := by
  obtain ⟨B, bases, disj⟩ := (M.exists_pairwiseDisjoint_isBase_iff k).mpr hs
  let T : Fin k → Finset E := fun i => (B i).toFinset
  let g := fun (i : Fin k) (x : X) => ∏ e ∈ T i, f (L e x)
  have bound (x : X) : ∏ e, f (L e x) ≤ (∑ i, g i x ^ k) / (k : ℝ) := by
    refine le_trans ?_ (power_average hk (fun i => g i x)
      (fun _ => prod_nonneg (fun _ _ => hf _)))
    have hd : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint T := by
      intro i _ j _ h
      exact Finset.disjoint_left.mpr fun a hi hj =>
        Set.disjoint_left.mp (disj h) (by simpa [T] using hi) (by simpa [T] using hj)
    dsimp [g]
    rw [← prod_biUnion hd, ← prod_sdiff (f := fun e => f (L e x))
      (subset_univ (univ.biUnion T))]
    apply mul_le_of_le_one_left (prod_nonneg (fun _ _ => hf _))
    simpa using (prod_le_prod₀ (s := univ \ univ.biUnion T)
      (fun e _ => hf (L e x)) (fun e _ => hu (L e x)))
  have eqsum (i : Fin k) : ∑ x, g i x ^ k = (∑ a, f a ^ k) ^ M.rank := by
    let e := Equiv.ofBijective _ (hb (B i) (bases i))
    have hc : Fintype.card (B i) = M.rank := by
      simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using
        (bases i).ncard_eq_rank
    calc
      _ = ∑ y : (B i → A), ∏ a, f (y a) ^ k := by
        apply Fintype.sum_equiv e
        intro x
        dsimp [g]
        rw [← prod_pow, prod_subtype (T i) (p := fun a => a ∈ B i) (by simp [T])]
        rfl
      _ = _ := by
        rw [← Fintype.prod_sum (κ := fun _ : B i => A) (fun _ a => f a ^ k)]
        simp [hc]
  refine le_trans (sum_le_sum (fun x _ => bound x)) ?_
  rw [← sum_div, sum_comm]
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  simp only [eqsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hp.ne']

end AkitaOriginal.Stock.MaskPacking
