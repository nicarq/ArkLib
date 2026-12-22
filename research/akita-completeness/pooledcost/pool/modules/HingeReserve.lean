import Pool.ShiftedReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PooledCost.HingeReserve

def base (t x : ℚ) : ℚ := 1+x+t/5*x^2

def gain (t : ℚ) : ℚ := 1+3*t/5

def amount (t s x : ℚ) : ℚ := base t x + gain t * max (x-s) 0

theorem floor_price (t x : ℚ) (ht : 5 ≤ t) : 3/4 ≤ base t x := by
  unfold base
  linarith only [sq_nonneg (x+1/2),mul_le_mul_of_nonneg_right ht (sq_nonneg x)]

theorem bound (t s x r : ℚ) (ht : 5 ≤ t) (hs : t*s = t-5) :
    multiplier (x+r) ≤ amount t s x + t*max r 0 := by
  have pos : 0 ≤ t := by linarith only [ht]
  have k : 0 ≤ gain t := by unfold gain; linarith only [ht]
  have basic : base t x ≤ amount t s x := by
    unfold amount
    exact le_add_of_nonneg_right (mul_nonneg k (le_max_right _ _))
  have finish : 5 ≤ amount t s x + t*(4/5-x) := by
    have inc := mul_le_mul_of_nonneg_left (le_max_left (x-s) 0) k
    unfold amount base
    unfold gain at *
    linarith only [inc, hs, congrArg (fun u => u*x) hs, congrArg (fun u => u*s) hs,
      mul_nonneg pos (sq_nonneg (x-s))]
  refine ShiftedReserve.segment x r _ t pos
    (by linarith only [basic, floor_price t x ht]) ?_ ?_ finish
  · intro hx
    rcases le_total x s with small | large
    · have h := mul_le_mul_of_nonneg_left basic (show 0 ≤ 1-x by linarith only [hx])
      unfold base at h
      linarith only [h,congrArg (fun u => u*x^2) hs,
        mul_nonneg (mul_nonneg pos (sq_nonneg x)) (sub_nonneg.mpr small)]
    have h := mul_le_mul_of_nonneg_left finish (show 0 ≤ 1-x by linarith only [hx])
    linarith only [h, hs, congrArg (fun u => u*x) hs,
      mul_nonneg pos (mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr hx))]
  · intro hx
    linarith only [finish,mul_le_mul_of_nonneg_left hx pos]

theorem combine {I : Type} [Fintype I] (t s r : ℚ) (w v y : I → ℚ)
    (ht : 5 ≤ t) (hs : t*s = t-5) (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (price : ∀ i, max (v i-s) 0 ≤ y i) :
    multiplier ((∑ i, w i*v i)+r) ≤
      (∑ i, w i*(base t (v i)+gain t*y i)) + t*max r 0 := by
  let x := ∑ i, w i*v i
  have sq (i : I) : 2*x*(w i*v i) ≤ x^2*w i+w i*(v i)^2 := by
    linarith only [mul_nonneg (hw i) (sq_nonneg (x-v i))]
  have combined := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sq i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, total] at combined
  have var : x^2 ≤ ∑ i, w i*(v i)^2 := by
    change 2*x*x ≤ x^2*1+∑ i, w i*(v i)^2 at combined
    linarith only [combined]
  have hinge : max (x-s) 0 ≤ ∑ i, w i*y i := by
    refine max_le ?_ (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hw i) ((le_max_right _ _).trans (price i))))
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (price i)) (hw i))
    simp_rw [mul_sub] at h
    rwa [Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul] at h
  refine (bound t s x r ht hs).trans (add_le_add_left ?_ _)
  unfold amount base
  simp_rw [mul_add, mul_one, mul_left_comm (w _) (t/5), mul_left_comm (w _) (gain t)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,total]
  have hp : 0 ≤ t/5 := by linarith only [ht]
  have k : 0 ≤ gain t := by unfold gain; linarith only [ht]
  dsimp [x] at *
  linarith only [mul_le_mul_of_nonneg_left var hp,mul_le_mul_of_nonneg_left hinge k]

end PooledCost.HingeReserve
