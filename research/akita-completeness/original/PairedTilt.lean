import Normalized

open Finset

noncomputable section

namespace AkitaOriginal.Stock

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def weightedExp (w a : X → ℝ) : ℝ := ∑ x, w x * Real.exp (a x)

theorem weightedExp_nonneg (w a : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ weightedExp w a :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_pos _).le

theorem weightedExp_cauchy (w a b : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    weightedExp w (fun x => (a x + b x) / 2) ^ 2 ≤ weightedExp w a * weightedExp w b := by
  let v (g : X → ℝ) (x : X) := Real.sqrt (w x) * Real.exp (g x / 2)
  have h (g f : X → ℝ) (x : X) :
      v g x * v f x = w x * Real.exp ((g x + f x) / 2) := by
    unfold v
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw x), ← Real.exp_add, add_div]
  have d (g : X → ℝ) (x : X) : v g x ^ 2 = w x * Real.exp (g x) := by
    rw [sq, h, add_self_div_two]
  simpa only [weightedExp, h, d] using sum_mul_sq_le_sq_mul_sq univ (v a) (v b)

def expMarginal (w : X → ℝ) (g : X → Y) (a : X → ℝ) (v b : Y → ℝ) : Prop :=
  ∀ f : Y → ℝ, weightedExp w (fun x => a x + f (g x)) ≤
    weightedExp v (fun y => b y + f y)

theorem paired_marginals (w : X → ℝ) (g : X → Y) (h : X → Z) (r : Z → Y)
    (left right : X → ℝ) (v a b : Y → ℝ) (u c d : Z → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, r (h x) = g x)
    (hl : expMarginal w g left v b) (hr : expMarginal w h right u d) :
    weightedExp w (fun x => (a (g x) + c (h x) + left x + right x) / 2) ^ 2 ≤
      weightedExp v a * weightedExp u (fun z => c z + b (r z) + d z) := by
  let l : X → ℝ := fun x => left x + (a (g x) - b (g x))
  let k : X → ℝ := fun x => right x + (c (h x) + b (r (h x)))
  have he (x : X) : a (g x) + c (h x) + left x + right x = l x + k x := by
    unfold l k
    rw [hg]
    ring
  simp_rw [he]
  have el : weightedExp w l ≤ weightedExp v a := by
    simpa only [l, add_sub_cancel] using hl (fun y => a y - b y)
  have er : weightedExp w k ≤ weightedExp u (fun z => c z + b (r z) + d z) := by
    refine (hr (fun z => c z + b (r z))).trans_eq ?_
    exact congrArg (weightedExp u) (funext fun z => add_comm _ _)
  exact (weightedExp_cauchy w l k hw).trans <|
    mul_le_mul el er (weightedExp_nonneg w k hw) ((weightedExp_nonneg w l hw).trans el)

omit [Fintype Y] in
theorem paired_price (u : Z → ℝ) (c d : Z → ℝ) (b : Y → ℝ) (r : Z → Y)
    (K : ℝ) (hu : ∀ z, 0 ≤ u z) (h : ∀ z, 0 < u z → (b (r z) + d z) / 2 ≤ K) :
    weightedExp u (fun z => c z + b (r z) + d z) ≤
      weightedExp u c * Real.exp (2 * K) := by
  unfold weightedExp
  rw [sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rcases (hu z).eq_or_lt with hz | hz
  · simp [← hz]
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h z hz])) (hu z)

end AkitaOriginal.Stock
