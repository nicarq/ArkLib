import SignEnergy

open Real Matrix Finset

noncomputable section

namespace SignEnergy

def fee (x : ℝ) := x + x^2/2 + x^3/3 + x^4/(4*(1-x))

theorem feeBound (x : ℝ) (hx : 0 ≤ x) (h : x < 1) : -log (1-x) ≤ fee x := by
  let f := fun t : ℝ => fee t + log (1-t)
  have df (t : ℝ) (ht : t ∈ Set.Icc 0 x) :
      HasDerivAt f (t^4 / (4*(1-t)^2)) t := by
    have ht' : 0 < 1-t := sub_pos.mpr (lt_of_le_of_lt ht.2 h)
    have id : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
    have hd := id.const_sub 1
    have hp : HasDerivAt (fun y : ℝ => 4*(1-y)) (4 * (-1)) t := hd.const_mul 4
    have der := (((id.add ((id.fun_pow 2).div_const 2)).add
        ((id.fun_pow 3).div_const 3)).add
        ((id.fun_pow 4).div hp (mul_pos (by norm_num) ht').ne')).add (hd.log ht'.ne')
    convert der using 1
    · rfl
    norm_num
    field_simp
    ring
  have mono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (df t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (df t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(df t (interior_subset ht)).deriv]
    positivity
  have H := mono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have z : f 0 = 0 := by norm_num [f, fee]
  rw [z] at H
  unfold f at H
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem restoreLog {C : Form ι} {l : List (ι → ℝ)}
    (h : (residual C l).PosDef) : log (residual C l).det ≤ log C.det := by
  induction l generalizing C with
  | nil => exact le_rfl
  | cons a l ih =>
    have hC := previous h
    rw [residual] at h ⊢
    have inc := volume hC a (previous h)
    have ha : 0 ≤ energy C a := by
      simpa only [energy, star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg a
    exact (ih h).trans (by linarith)

theorem feeSum (C D : Form ι) (d s t : ι → ℝ) (l : List (ι → ℝ))
    (pd : (residual D l).PosDef)
    (source : C.det = ∏ i, d i) (factor : (residual D l).det = ∏ i, s i)
    (hd : ∀ i, 0 < d i) (hs : ∀ i, 0 < s i)
    (low : ∀ i, 0 ≤ t i) (high : ∀ i, t i < 1)
    (rounding : ∀ i, 1 - t i ≤ s i / d i) :
    log C.det - log D.det ≤ ∑ i, fee (t i) := by
  refine le_trans (sub_le_sub_left (restoreLog pd) (log C.det)) ?_
  rw [source, factor, log_prod (fun i _ => (hd i).ne'), log_prod (fun i _ => (hs i).ne'),
    ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have h := log_le_log (sub_pos.mpr (high i)) (rounding i)
  rw [log_div (hs i).ne' (hd i).ne'] at h
  linarith [feeBound (t i) (low i) (high i)]

theorem certificateTail {ι : Type*} [Fintype ι] [LinearOrder ι] (a padding : List (ι → ℝ))
    (w t : ι → ℝ) (hw : ∀ i, 0 < w i) (c k : ℝ) (hc : 0 < c)
    (L : Form ι) (tri : L.IsLowerTriangular) (diag : ∀ i, 0 < L i i)
    (factor : residual (residual (diagonal (fun i => c / w i)) a) padding = L * Lᵀ)
    (low : ∀ i, 0 ≤ t i) (high : ∀ i, t i < 1)
    (rounding : ∀ i, 1 - t i ≤ (L i i)^2 / (c / w i))
    (cost : ∑ i, fee (t i) ≤ k) :
    average (fun x => if c*(k+52) < ∑ i, w i * (x i)^2 then 1 else 0) a 0 ≤ exp (-26) := by
  have dp : 0 < L.det := by
    rw [det_of_isLowerTriangular L tri]
    exact prod_pos (fun i _ => diag i)
  have hu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr dp.ne')
  have pd : (residual (residual (diagonal (fun i => c / w i)) a) padding).PosDef := by
    rw [factor, ← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.mul_conjTranspose_self L (vecMul_injective_iff_isUnit.mpr hu)
  have det : (residual (residual (diagonal (fun i => c / w i)) a) padding).det =
      ∏ i, (L i i)^2 := by
    rw [factor, det_mul, det_transpose, det_of_isLowerTriangular L tri, prod_pow, sq]
  have bound := feeSum _ _ _ _ t padding pd (det_diagonal (d := fun i => c / w i)) det
    (fun i => div_pos hc (hw i)) (fun i => pow_pos (diag i) _) low high rounding
  exact pairTail a w hw c k hc _ rfl (previous pd) (bound.trans cost)

end SignEnergy
