import EntropyLaw
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Real
noncomputable section
namespace AkitaOriginal.Stock.Overflow

private def ratio (x : ℝ) := sinh x / cosh x

private theorem increasing_from_zero (f g : ℝ → ℝ) (df : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (f' := g) (f := f) (fun t _ ↦ (df t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (df t).hasDerivWithinAt) (fun t ht ↦ hg t (interior_subset ht))
  exact hm (by simp) (mem_Ici.mpr hx) hx

private theorem lower_ratio (x : ℝ) (hx : 0 ≤ x) :
    ratio x + ratio x ^ 3 / 3 + ratio x ^ 5 / 5 ≤ x := by
  let f (y : ℝ) := y - ratio y - ratio y ^ 3 / 3 - ratio y ^ 5 / 5
  have df (y : ℝ) : HasDerivAt f (ratio y ^ 6) y := by
    have hr : HasDerivAt ratio (1 - ratio y ^ 2) y := by
      have hy := (cosh_pos y).ne'
      convert (hasDerivAt_sinh y).div (hasDerivAt_cosh y) hy using 1
      · rfl
      unfold ratio
      field_simp
    convert (((hasDerivAt_id' y).sub hr).sub ((hr.pow 3).div_const 3)).sub
      ((hr.pow 5).div_const 5) using 1
    ring
  have h := increasing_from_zero f (fun y ↦ ratio y ^ 6) df (fun y _ ↦ by positivity) x hx
  have h0 : f 0 = 0 := by simp [f, ratio]
  rw [h0] at h
  unfold f at h
  linarith only [h]

private theorem fifth_bound (x : ℝ) (hx : 0 ≤ x) :
    ratio x + ratio x ^ 4 ≤ x * (1 + ratio x ^ 5) := by
  have ht : 0 ≤ ratio x := div_nonneg (sinh_nonneg_iff.mpr hx) (cosh_pos _).le
  calc
    _ ≤ (ratio x + ratio x ^ 3 / 3 + ratio x ^ 5 / 5) * (1 + ratio x ^ 5) := by
      generalize ratio x = t at ht ⊢
      have idn : (t + t^3 / 3 + t^5 / 5) * (1 + t^5) - (t + t^4) =
          t^3 * ((t-1/2)^2 * (t+1) + (t-5/8)^2 / 5 + 1/192) + t^8/3 + t^10/5 := by ring
      rw [← sub_nonneg, idn]
      positivity
    _ ≤ _ := mul_le_mul_of_nonneg_right (lower_ratio x hx) (by positivity)

private theorem moment_deriv (x : ℝ) (hx : 0 ≤ x) :
    cosh x ^ 4 * sinh x + sinh x ^ 4 * cosh x ≤ x * (cosh x ^ 5 + sinh x ^ 5) := by
  have h := mul_le_mul_of_nonneg_right (fifth_bound x hx) (pow_nonneg (cosh_pos x).le 5)
  have hy := (cosh_pos x).ne'
  unfold ratio at h
  field_simp at h
  linarith only [h]

private theorem fifth_moment_nonneg (x : ℝ) (hx : 0 ≤ x) :
    cosh x ^ 5 + sinh x ^ 5 ≤ exp (5 * x ^ 2 / 2) := by
  let f (t : ℝ) := -((cosh t ^ 5 + sinh t ^ 5) * exp (-(5 * t ^ 2 / 2)))
  let g (t : ℝ) := (t * (cosh t ^ 5 + sinh t ^ 5) -
    (cosh t ^ 4 * sinh t + sinh t ^ 4 * cosh t)) * (5 * exp (-(5 * t ^ 2 / 2)))
  have df (t : ℝ) : HasDerivAt f (g t) t := by
    have h1 := ((hasDerivAt_cosh t).pow 5).add ((hasDerivAt_sinh t).pow 5)
    have h2 := ((((hasDerivAt_id' t).pow 2).const_mul 5).div_const 2).neg.exp
    convert (h1.mul h2).neg using 1
    unfold g
    simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply]
    ring
  have hg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t :=
    mul_nonneg (sub_nonneg.mpr (moment_deriv t ht)) (by positivity)
  have h := increasing_from_zero f g df hg x hx
  have h0 : f 0 = -1 := by simp [f]
  rw [h0] at h
  unfold f at h
  rw [neg_le_neg_iff, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at h
  exact h

private theorem fifth_moment (x : ℝ) :
    cosh x ^ 5 + |sinh x| ^ 5 ≤ exp (5 * x ^ 2 / 2) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg (sinh_nonneg_iff.mpr h)]
    exact fifth_moment_nonneg x h
  · have h1 := fifth_moment_nonneg (-x) (neg_nonneg.mpr h)
    rw [cosh_neg, sinh_neg, neg_sq] at h1
    rwa [abs_of_nonpos (sinh_nonpos_iff.mpr h)]

#print axioms fifth_moment

open Finset
open scoped Classical

private def factor (v : ℝ) (b : Bool) : ℝ :=
  (if b then |sinh v| else cosh v) / exp (v ^ 2 / 2)

private theorem factor_pos (v : ℝ) (b : Bool) : 0 ≤ factor v b := by
  cases b <;> simp only [factor, Bool.false_eq_true, ↓reduceIte]
  · exact div_nonneg (cosh_pos v).le (exp_pos _).le
  · positivity

private theorem factor_sum (v : ℝ) : (∑ b, factor v b ^ 5) ≤ 1 := by
  rw [Fintype.sum_bool]
  simp only [factor, Bool.false_eq_true, ↓reduceIte, div_pow, ← add_div]
  rw [div_le_one (by positivity), ← exp_nat_mul, add_comm]
  convert fifth_moment v using 2
  norm_num
  ring_nf

private theorem five_average (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∏ i, w i ≤ ∑ i, (1 / 5 : ℝ) * w i ^ 5 := by
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin 5 ↦ (1 / 5 : ℝ))
    (fun i ↦ w i ^ 5) (by intros; norm_num) (by norm_num)
    (fun i _ ↦ pow_nonneg (hw i) _)
  refine le_trans (le_of_eq ?_) h
  refine prod_congr rfl (fun i _ ↦ ?_)
  rw [← Real.rpow_natCast_mul (hw i)]
  norm_num

private theorem five_blocks {ι : Type} [Fintype ι] (u : Fin 5 → ι → ℝ)
    (read : Fin 5 → (ι → Bool) ≃ (ι → Bool)) :
    (∑ y, ∏ b, ∏ i, factor (u b i) (read b y i)) ≤ 1 := by
  let w (b : Fin 5) (y : ι → Bool) := ∏ i, factor (u b i) (read b y i)
  have hb (b : Fin 5) : (∑ y, w b y ^ 5) ≤ 1 := by
    unfold w
    simp_rw [← Finset.prod_pow]
    rw [(read b).sum_comp (fun y ↦ ∏ i, factor (u b i) (y i) ^ 5)]
    rw [← Fintype.prod_sum (κ := fun _ ↦ Bool) (fun i y ↦ factor (u b i) y ^ 5)]
    exact prod_le_one₀ (fun i _ ↦ sum_nonneg (fun j _ ↦ pow_nonneg (factor_pos _ _) _))
      (fun i _ ↦ factor_sum _)
  calc
    _ ≤ ∑ y, ∑ b, (1 / 5 : ℝ) * w b y ^ 5 := by
      exact sum_le_sum (fun y _ ↦ five_average (fun b ↦ w b y)
        (fun b ↦ prod_nonneg (fun i _ ↦ factor_pos _ _)))
    _ ≤ ∑ _b : Fin 5, (1 / 5 : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by norm_num) (hb b)
    _ = 1 := by norm_num

#print axioms five_blocks

private def tilt (v : ℝ) (s : Bool) : ℝ :=
  exp (if s then v else -v) / (2 * exp (v ^ 2 / 2))

private def phase (b s : Bool) : ℝ := if b && !s then -1 else 1

private theorem tilt_abs (v : ℝ) (b : Bool) :
    |∑ s, phase b s * tilt v s| = factor v b := by
  rw [Fintype.sum_bool]
  cases b <;> norm_num [phase, tilt, factor, cosh_eq, sinh_eq]
  · rw [abs_of_pos (by positivity)]
    ring
  · rw [← sub_eq_add_neg, show exp v / (2 * exp (v ^ 2 / 2)) - exp (-v) / (2 * exp (v ^ 2 / 2)) =
        ((exp v - exp (-v)) / 2) / exp (v ^ 2 / 2) by ring, abs_div, abs_of_pos (exp_pos _)]

private theorem tilted_atoms {ι : Type} [Fintype ι] (u : Fin 5 × ι → ℝ)
    (read : Fin 5 → (ι → Bool) ≃ (ι → Bool))
    (sign : (ι → Bool) → ℝ) (hs : ∀ y, |sign y| ≤ 1)
    (mass : (Fin 5 × ι → Bool) → ℝ)
    (expansion : ∀ a, mass a = ∑ y, sign y *
      ∏ i : Fin 5 × ι, phase (read i.1 y i.2) (a i)) :
    (∑ a, mass a * ∏ i, tilt (u i) (a i)) ≤ 1 := by
  simp_rw [expansion, Finset.sum_mul]
  rw [sum_comm]
  refine le_trans ?_ (five_blocks (fun b j ↦ u (b,j)) read)
  refine sum_le_sum fun y _ ↦ ?_
  simp_rw [mul_assoc, ← prod_mul_distrib]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (κ := fun _ ↦ Bool)
      (fun i s ↦ phase (read i.1 y i.2) s * tilt (u i) s)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hs y)).trans ?_
  rw [Finset.abs_prod, Fintype.prod_prod_type]
  simp only [tilt_abs, le_refl]

#print axioms tilted_atoms

private theorem projection_tail {Ω : Type} [Fintype Ω]
    (w x : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (V t : ℝ) (hV : 0 < V) (ht : 0 ≤ t)
    (mgf : ∀ u : ℝ, ∑ a, w a * exp (u * x a) ≤ exp (u ^ 2 * V / 2)) :
    (∑ a, if t ≤ |x a| then w a else 0) ≤ 2 * exp (-(t^2 / (2*V))) := by
  let q := t / V
  have hq : 0 ≤ q := div_nonneg ht hV.le
  have major (a : Ω) :
      (if t ≤ |x a| then w a else 0) * exp (q*t) ≤
        w a * exp (q*x a) + w a * exp (-q*x a) := by
    have hw' := hw a
    split
    next h =>
      refine le_trans (b := w a * exp (q * |x a|)) (mul_le_mul_of_nonneg_left ?_ hw') ?_
      · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)
      · rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ hw'
        rcases le_total 0 (x a) with h'|h'
        · rw [abs_of_nonneg h']
          exact le_add_of_nonneg_right (exp_pos _).le
        · rw [abs_of_nonpos h', mul_neg, neg_mul]
          exact le_add_of_nonneg_left (exp_pos _).le
    next => rw [zero_mul]; positivity
  have h := sum_le_sum (s := univ) (fun a _ ↦ major a)
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at h
  refine (mul_le_mul_iff_left₀ (exp_pos (q*t))).mp ?_
  refine (h.trans (add_le_add (mgf q) (mgf (-q)))).trans ?_
  rw [neg_sq, ← two_mul, mul_assoc, ← exp_add]
  exact le_of_eq (by unfold q; congr 2; field_simp; ring)

#print axioms projection_tail
end AkitaOriginal.Stock.Overflow
