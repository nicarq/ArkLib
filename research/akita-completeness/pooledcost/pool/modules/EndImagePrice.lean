import Pool.RetryMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PooledCost.EndImagePrice

theorem word (d : Fin 8 → ℤ) (lo : ∀ t, -8 ≤ d t) (hi : ∀ t, d t ≤ 7)
    (code : 99 ≤ ∑ t, (d t + 8) * 16 ^ t.val) :
    (15 : ℚ) ≤ ∑ t, (64 - (d t : ℚ)^2) := by
  have pos (t : Fin 8) : 0 ≤ 64 - (d t : ℚ)^2 := by
    have h₁ : (-8 : ℚ) ≤ d t := by exact_mod_cast lo t
    have h₂ : (d t : ℚ) ≤ 7 := by exact_mod_cast hi t
    nlinarith
  have ex : ∃ t, -7 ≤ d t := by
    by_contra! hh
    have e : ∀ t, d t + 8 = 0 := by
      intro t
      have a := lo t
      have b := hh t
      omega
    simp [e] at code
  obtain ⟨t, ht⟩ := ex
  have a : (-7 : ℚ) ≤ d t := by exact_mod_cast ht
  have b : (d t : ℚ) ≤ 7 := by exact_mod_cast hi t
  have c : (15 : ℚ) ≤ 64 - (d t : ℚ)^2 := by nlinarith
  exact c.trans (Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ t))

def energy (w : Fin 128 → ℚ) (d : Fin 128 → Fin 8 → ℤ) (t : Fin 8) : ℚ :=
  ∑ j, w j * (d j t : ℚ)^2

theorem packed (w : Fin 128 → ℚ) (hw : ∀ j, 0 ≤ w j) (tot : ∑ j, w j = 224)
    (d : Fin 128 → Fin 8 → ℤ) (lo : ∀ j t, -8 ≤ d j t) (hi : ∀ j t, d j t ≤ 7)
    (code : ∀ j, 99 ≤ ∑ t, (d j t + 8) * 16 ^ t.val) :
    (3360 : ℚ) ≤ ∑ t, min 3360 (14336 - energy w d t) := by
  have eqn (t : Fin 8) :
      14336 - energy w d t = ∑ j, w j * (64 - (d j t : ℚ)^2) := by
    simp only [energy, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, tot]
    norm_num
  by_cases large : ∃ t, 3360 ≤ 14336 - energy w d t
  · obtain ⟨t, ht⟩ := large
    have pos (k : Fin 8) : 0 ≤ min 3360 (14336 - energy w d k) := by
      refine le_min (by norm_num) ?_
      rw [eqn]
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (hw j)
      have h₁ : (-8 : ℚ) ≤ d j k := by exact_mod_cast lo j k
      have h₂ : (d j k : ℚ) ≤ 7 := by exact_mod_cast hi j k
      nlinarith
    exact (le_min le_rfl ht).trans
      (Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ t))
  push Not at large
  simp only [min_eq_right (large _).le]
  simp only [eqn]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (word (d j) (lo j) (hi j) (code j)) (hw j))
  simp only [Finset.mul_sum, ← Finset.sum_mul, tot] at h
  linarith only [h]

theorem price (q loss x : Fin 8 → ℚ) (u r v : ℚ) (hr : 0 ≤ r)
    (physical : (3360 : ℚ) ≤ ∑ t, loss t)
    (bill : ∀ t, q t + r * loss t ≤ u + v * x t) :
    ∑ t, q t ≤ 8 * u - 3360 * r + v * ∑ t, x t := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bill j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith only [h, mul_le_mul_of_nonneg_left physical hr]

theorem image (w : Fin 128 → ℚ) (hw : ∀ j, 0 ≤ w j) (tot : ∑ j, w j = 224)
    (d : Fin 128 → Fin 8 → ℤ) (lo : ∀ j t, -8 ≤ d j t) (hi : ∀ j t, d j t ≤ 7)
    (code : ∀ j, 99 ≤ ∑ t, (d j t + 8) * 16 ^ t.val)
    (q x : Fin 8 → ℚ) (u r v : ℚ) (hr : 0 ≤ r)
    (bill : ∀ t, q t + r * min 3360 (14336 - energy w d t) ≤ u + v * x t) :
    ∑ t, q t ≤ 8 * u - 3360 * r + v * ∑ t, x t :=
  price q _ x u r v hr (packed w hw tot d lo hi code) bill

theorem radius (q x : Fin 64 → Fin 8 → ℚ) (u : Fin 64 → ℚ)
    (threshold slope floor : ℚ) (pos : 0 < slope)
    (support : ∀ i, ∑ t, q i t ≤ u i + slope * ∑ t, x i t)
    (payment : threshold ≤ ∑ i, ∑ t, q i t)
    (test : ∑ i, u i + slope * (512 * floor ^ 4) ≤ threshold) :
    floor ^ 4 ≤ (∑ i, ∑ t, x i t) / 512 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => support i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 512)]
  apply le_of_mul_le_mul_left _ pos
  linarith only [h,payment,test]

end PooledCost.EndImagePrice
