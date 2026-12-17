import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

open Finset

namespace AkitaExterior

theorem cyclicMean {α : Type*} [Fintype α] [AddCommGroup α] (x w : α → ℝ) :
    ∑ r, ∑ i, w i * x (r - i) = (∑ i, w i) * ∑ r, x r := by
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ => rfl

theorem rotationMean {ι : Type*} [Fintype ι] (x w : ι → ZMod 128 → ℝ)
    (hw : ∀ i, ∑ k, w i k = 31) :
    ∑ r, ∑ i, ∑ k, w i k * x i (r - k) = 31 * ∑ i, ∑ r, x i r := by
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => by rw [cyclicMean, hw]

theorem correction (A B C n k extraLo extraHi : ℝ) (hn : 0 < n)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ua : A ≤ 31 - k) (ub : B ≤ n) (uc : C ≤ 128 - n)
    (lp : 0 ≤ extraLo) (up : 0 ≤ extraHi)
    (ll : 31*n - 126*k ≤ extraLo) (uu : 126*k - 31*n ≤ extraHi) :
    31*(A+B+C) - (31*(128-n)+extraLo) ≤ 126*(A+k*B/n) ∧
    126*(A+k*B/n) ≤ 31*(A+B+C) + 95*(31-k) + extraHi := by
  have lower : 31*B - 126*(k*B/n) ≤ extraLo := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ll hb, mul_le_mul_of_nonneg_left ub lp]
  have upper : 126*(k*B/n) - 31*B ≤ extraHi := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right uu hb, mul_le_mul_of_nonneg_left ub up]
  constructor <;> linarith

theorem chordPoint {f : ℝ → ℝ} {l h x : ℝ} (hf : ConvexOn ℝ (Set.Icc l h) f)
    (hlh : l < h) (hx : x ∈ Set.Icc l h) :
    (h-l) * f x ≤ (h-x)*f l + (x-l)*f h := by
  have hd := sub_pos.mpr hlh
  have ha := div_nonneg (sub_nonneg.mpr hx.2) hd.le
  have hb := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hsum : (h-x)/(h-l)+(x-l)/(h-l) = 1 := by field_simp; ring
  have hid : (h-x)/(h-l)*l+(x-l)/(h-l)*h = x := by field_simp; ring
  have hi := hf.2 (Set.left_mem_Icc.mpr hlh.le) (Set.right_mem_Icc.mpr hlh.le) ha hb hsum
  simp only [smul_eq_mul, hid] at hi
  field_simp at hi
  linarith

theorem chordSum {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {l h : ℝ}
    (hf : ConvexOn ℝ (Set.Icc l h) f) (hlh : l < h) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc l h) :
    (h-l) * ∑ i, f (p i) ≤
      (Fintype.card ι * h - ∑ i, p i)*f l + ((∑ i, p i) - Fintype.card ι * l)*f h := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => chordPoint hf hlh (hp i)).trans_eq ?_
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

end AkitaExterior
