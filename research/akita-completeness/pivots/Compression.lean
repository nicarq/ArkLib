import Fresh
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace AkitaPivots

variable {H U Y : Type} [Fintype U] [Fintype Y]
    (f : H → U → Y)

noncomputable def load (h : H) (y : Y) : ℝ :=
  ∑ u, if f h u = y then 1 else 0

theorem sumLoad (h : H) (g : Y → ℝ) :
    ∑ y, load f h y * g y = ∑ u, g (f h u) := by
  simp only [load, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

variable (M N : ℝ) (cardU : (Fintype.card U : ℝ) = (M*N))
    (cardY : (Fintype.card Y : ℝ) = N)

include cardU cardY in
theorem squareLoad (h : H) :
    ∑ y, (load f h y - M)^2 = (∑ u, load f h (f h u)) - M^2*N := by
  have total : ∑ y, load f h y = (M*N) := by
    simpa [cardU] using sumLoad f h (fun _ => 1)
  simp_rw [sub_sq, sq (load f h _), sum_add_distrib, sum_sub_distrib]
  rw [sumLoad f h (load f h), ← sum_mul, ← mul_sum, total, sum_const,
      card_univ, nsmul_eq_mul, cardY]
  ring

variable [Fintype H] (pos : 0 < N)
    (collision : ∀ u v, v ≠ u →
        (∑ h, if f h v = f h u then (1 : ℝ) else 0) = (Fintype.card H : ℝ) / N)

omit [Fintype Y] in
include pos cardU collision in
theorem loadOnInput (u : U) :
    ∑ h, load f h (f h u) ≤ Fintype.card H * (1 + M) := by
  let d : ℝ := Fintype.card H / N
  have hd : 0 ≤ d := by unfold d; positivity
  have hx : (M*N) * d = Fintype.card H * M := by
    unfold d
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity), mul_comm]
  unfold load
  rw [sum_comm]
  calc
    _ ≤ ∑ v : U, ((if v = u then (Fintype.card H : ℝ) else 0) + d) := by
      apply sum_le_sum
      intro v _
      by_cases h : v = u
      · subst v
        simpa using hd
      · rw [collision u v h, ite_eq_right h, zero_add]
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, cardU, hx]
      simp [mul_add]

include pos cardU cardY collision in
theorem compressionL2 :
    ∑ h, ∑ y, (load f h y - M)^2 ≤ Fintype.card H * (M*N) := by
  simp_rw [squareLoad f M N cardU cardY]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
  have all := sum_le_sum (s := univ) (fun u _ => loadOnInput f M N cardU pos collision u)
  rw [sum_const, card_univ, nsmul_eq_mul, cardU] at all
  linarith only [all]

include pos cardU cardY collision in
theorem compressionVariation (s : ℝ) :
    2*s * (∑ h, ∑ y, |load f h y - M|) ≤ Fintype.card H * (M*N + N*s^2) := by
  have term (h : H) (y : Y) :
      2*s * |load f h y - M| ≤ (load f h y - M)^2 + s^2 := by
    have aux := sq_nonneg (|load f h y - M| - s)
    rw [sub_sq, sq_abs] at aux
    linarith only [aux]
  simp_rw [mul_sum]
  calc
    _ ≤ ∑ h, ∑ y, ((load f h y - M)^2 + s^2) :=
      sum_le_sum fun h _ => sum_le_sum fun y _ => term h y
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, cardY]
      linarith only [compressionL2 f M N cardU cardY pos collision]

include pos cardU cardY collision in
theorem compressionEvent (s : ℝ) (sp : 0 ≤ s)
    (w : H → Y → ℝ) (rangeW : ∀ h y, 0 ≤ w h y ∧ w h y ≤ 1) :
    4*s * |∑ h, ∑ y, (load f h y - M) * w h y| ≤ Fintype.card H * (M*N + N*s^2) := by
  have mass (h : H) : ∑ y, (load f h y - M) = 0 := by
    have total : ∑ y, load f h y = (M*N) := by
      simpa [cardU] using sumLoad f h (fun _ => 1)
    rw [sum_sub_distrib, total, sum_const, card_univ, nsmul_eq_mul, cardY]
    ring
  have change (h : H) :
      2 * ∑ y, (load f h y - M) * w h y =
      ∑ y, (load f h y - M) * (2*w h y - 1) := by
    conv_lhs => rw [← sub_zero (_ * _), ← mass h, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun y _ => by ring)
  have double (x : ℝ) : 4*s * |x| = 2*s * |2*x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  rw [double, mul_sum]
  simp_rw [change]
  apply le_trans _ (compressionVariation f M N cardU cardY pos collision s)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro h _
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro y _
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr (by constructor <;> linarith [(rangeW h y).1, (rangeW h y).2])

end AkitaPivots
