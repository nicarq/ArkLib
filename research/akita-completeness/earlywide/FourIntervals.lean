import Mathlib

open Finset

namespace AkitaIntervals

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def corr (u v : G → ℝ) (z : G) : ℝ := ∑ x, u x * v (x + z)

noncomputable def energy (u : G → ℝ) : ℝ := ∑ z, (corr u u z) ^ 2

theorem mixed (u v : G → ℝ) :
    ∑ z, (corr u v z) ^ 2 = ∑ t, corr u u t * corr v v t := by
  simp only [sq, corr, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    ext t
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ z, ∑ t, u x * v (x + z) * (u (x + t) * v (x + t + z)) := by
      refine sum_congr rfl fun z _ => ?_
      symm
      refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun t => ?_
      exact mul_comm _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
      intro z
      change _ = u x * u (x + t) * (v (x + z) * v (x + z + t))
      rw [show x + t + z = x + z + t by abel]
      ring

omit [AddCommGroup G] in
theorem twiceDot (a b : G → ℝ) :
    2 * ∑ i, a i * b i ≤ (∑ i, (a i) ^ 2) + ∑ i, (b i) ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (a i - b i)]

theorem pair (u v : G → ℝ) {r : ℝ} (hu : energy u ≤ r) (hv : energy v ≤ r) :
    ∑ z, (corr u v z) ^ 2 ≤ r := by
  rw [mixed]
  unfold energy at hu hv
  linarith [twiceDot (corr u u) (corr v v)]

theorem four (u v w d : G → ℝ) {r : ℝ} (hu : energy u ≤ r) (hv : energy v ≤ r)
    (hw : energy w ≤ r) (hd : energy d ≤ r) :
    ∑ z, corr u v z * corr w d z ≤ r := by
  linarith [twiceDot (corr u v) (corr w d), pair u v hu hv, pair w d hw hd]

theorem affine (u : G → ℝ) (f : G ≃+ G) (k : G) :
    energy (fun x => u (f x + k)) = energy u := by
  refine Fintype.sum_equiv f.toEquiv _ _ fun z => ?_
  refine congrArg (· ^ 2) ?_
  refine Fintype.sum_equiv (f.toEquiv.trans (Equiv.addRight k)) _ _ fun x => ?_
  change u (f x + k) * u (f (x + z) + k) = u (f x + k) * u (f x + k + f z)
  rw [map_add, add_right_comm]

theorem sumAtom (u v w d : G → ℝ) (b : G) {r : ℝ}
    (hu : energy u ≤ r) (hv : energy v ≤ r) (hw : energy w ≤ r) (hd : energy d ≤ r) :
    (∑ x, ∑ y, ∑ z, u x * v y * (w z * d (b - (x + y + z)))) ≤ r := by
  have hu' : energy (fun x => u (-x)) ≤ r := by
    simpa using (affine u (AddEquiv.neg G) 0).le.trans hu
  have hd' : energy (fun x => d (-x + b)) ≤ r := by
    exact (affine d (AddEquiv.neg G) b).le.trans hd
  refine le_of_eq_of_le ?_ (four _ v w _ hu' hv hw hd')
  unfold corr
  simp only [sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun x => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
  refine sum_congr rfl fun z _ => ?_
  change _ = u (- -x) * v (-x + (x + y)) * (w z * d (-(z + (x + y)) + b))
  rw [neg_neg, neg_add_cancel_left, show -(z + (x + y)) + b = b - (x + y + z) by abel]

theorem product {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → G → ℝ) :
    energy (fun x : ι → G => ∏ i, u i (x i)) = ∏ i, energy (u i) := by
  unfold energy
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_pow]
  refine congrArg (· ^ 2) ?_
  unfold corr
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← prod_mul_distrib]
  rfl

end AkitaIntervals
