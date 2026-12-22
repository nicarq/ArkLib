import Pool.RawCost
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

namespace PooledCost.ImageSpread

def average (x : Fin 4 → ℚ) : ℚ := (∑ i, x i) / 4

def test (u d a b x y : ℚ) : ℚ :=
  max (u + a - y) 0 / a + max (x - y - (d - b)) 0 / b

variable {u d a b : ℚ}

theorem test_nonneg (ha : 0 < a) (hb : 0 < b) (x y : ℚ) :
    0 ≤ test u d a b x y :=
  add_nonneg (div_nonneg (le_max_right _ _) ha.le) (div_nonneg (le_max_right _ _) hb.le)

theorem cover (ha : 0 < a) (hb : 0 < b) (x y : Fin 4 → ℚ)
    (bad : average y < u ∨ d < average x - average y) :
    4 ≤ ∑ r, test u d a b (x r) (y r) := by
  unfold test
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  unfold average at bad
  rcases bad with h | h
  · apply le_add_of_le_of_nonneg _ (div_nonneg
      (Finset.sum_nonneg fun _ _ => le_max_right _ _) hb.le)
    apply (le_div_iff₀ ha).mpr
    refine le_trans ?_ (Finset.sum_le_sum fun _ _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith
  · apply le_add_of_nonneg_of_le
      (div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _) ha.le)
    apply (le_div_iff₀ hb).mpr
    refine le_trans ?_ (Finset.sum_le_sum fun _ _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith

variable {n : ℕ}

theorem tail (w : Raw n) (bad : Fin n → Bool)
    (x y : Fin n → Fin 8 → Fin 4 → ℚ) (p : ℚ)
    (ha : 0 < a) (hb : 0 < b)
    (hit : ∀ i, bad i = true → ∃ j, average (y i j) < u ∨
      d < average (x i j) - average (y i j))
    (layer : ∀ j r, mean w (fun i => test u d a b (x i j r) (y i j r)) ≤ p) :
    mean w (fun i => if bad i then 1 else 0) ≤ 8 * p := by
  suffices h : 4 * mean w (fun i => if bad i then 1 else 0) ≤
      ∑ _j : Fin 8, ∑ _r : Fin 4, p by
    norm_num [Finset.sum_const, nsmul_eq_mul] at h
    linarith
  let f := fun i j r => test u d a b (x i j r) (y i j r)
  have nonneg (i j r) : 0 ≤ f i j r := test_nonneg ha hb _ _
  calc
    _ ≤ ∑ i, w.mass i * (∑ j, ∑ r, f i j r) := by
      rw [mean, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
      split
      · rename_i hi
        obtain ⟨j, hj⟩ := hit i hi
        rw [mul_one]
        exact (cover ha hb _ _ hj).trans (Finset.single_le_sum
          (f := fun j => ∑ r, f i j r) (fun j _ => Finset.sum_nonneg
            fun r _ => nonneg i j r) (Finset.mem_univ j))
      · rw [mul_zero]
        exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun r _ => nonneg i j r
    _ = ∑ j, ∑ r, mean w (fun i => f i j r) := by
      simp only [Finset.mul_sum, mean]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => layer j r

theorem price (h : Prefix n) (s z : Fin 512 → ℚ) (hs : ∀ j, 0 ≤ s j)
    (physical : mean h.raw (proposal h) ≤ ∑ j, (h.W j : ℚ) * (s j + beta * z j)) :
    response h ≤ gamma / gap * multiplier h.xD *
      ∑ j, (h.W j : ℚ) * (s j + beta * max (z j - 1) 0) := by
  have hb : 0 ≤ beta := by norm_num [beta]
  apply mul_le_mul_of_nonneg_left _ (RawCost.factor_nonneg h.xD)
  apply max_le
  · apply le_trans (sub_le_sub physical (le_refl (credit h)))
    unfold credit V
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm beta (h.W j : ℚ), ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [add_sub_assoc, ← mul_sub_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hb) _
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (hs j) (mul_nonneg hb (le_max_right _ _)))

end PooledCost.ImageSpread
