import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace AkitaEnvelope

theorem firstAcceptance (x : ℝ)
    (heq : x = 1/4294967296 + (99/4294967296)*x) :
    x = 1/4294967197 := by linarith

theorem contradictionKernel {K : Type*} [Field K] (a b c d x y : K)
    (h : a*x+b*y=0) (g : c*x+d*y=0) (nz : x ≠ 0 ∨ y ≠ 0) :
    a*d-b*c=0 := by
  rcases nz with hx | hy
  · apply mul_right_cancel₀ hx
    calc
      _ = d*(a*x+b*y)-b*(c*x+d*y) := by ring
      _ = _ := by rw [h,g]; ring
  · apply mul_right_cancel₀ hy
    calc
      _ = a*(c*x+d*y)-c*(a*x+b*y) := by ring
      _ = _ := by rw [h,g]; ring

theorem combinedCollision (p r s : ℝ) (hp : 1/2^22 ≤ p) (hr : p-2/2^24 ≤ r)
    (hs : p-1/2^24 ≤ s) : 6/2^48 ≤ r*s := by
  have u : (2:ℝ)/2^24 ≤ r := by linarith
  have v : (3:ℝ)/2^24 ≤ s := by linarith
  have w := mul_le_mul u v (by norm_num) (by linarith)
  linarith

theorem window (v d : ℕ) (hv : v ≤ 16) (hd : 63 ≤ d) :
    let k := (v+7)/8
    k ≤ 2 ∧ 16*v ≤ 128*k ∧ 128*(k+7) ≤ 16*(v+d) := by
  dsimp
  omega

theorem cancelQuotient {K : Type*} [CommRing K]
    (z c u a r n s t : K) (h : z = a*c+n*s) (g : r = a*u-n*t) :
    z*u-c*r=n*(s*u+c*t) := by
  rw [h,g]
  ring

theorem chord {ι : Type*} [Fintype ι] (x y : ι → ℝ) (b e : ℝ)
    (hy : ∀ i, y i ≤ 1 + b*x i) (hb : 0 ≤ b) (h : ∑ i, x i ≤ e) :
    ∑ i, y i ≤ Fintype.card ι + b*e := by
  calc
    _ ≤ ∑ i, (1 + b*x i) := Finset.sum_le_sum (fun i _ => hy i)
    _ = Fintype.card ι + b*(∑ i, x i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left h hb) _

theorem suffix (e t b : ℝ) (hc : e ≤ 256) (ht : 0 ≤ t)
    (hb : b ≤ 1 + (3102821/100000/128)*e*t) :
    b ≤ 1 + (3102821/100000/128)*256*t := by nlinarith

theorem affineTrial (e p : ℝ)
    (h : p ≤ 3102821/100000*e/776026197 + 1126939/1000000000 + 1/2^79) :
    p ≤ 1 + (3102821/100000/776026197)*(e-24980000) := by linarith

theorem integrateRetries (p e t : ℝ)
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (hs : e ≤ 24980000 → p ≤ 3102821/100000*e/776026197 + 1126939/1000000000 + 1/2^79)
    (ht : 0 ≤ t) (hmax : t ≤ 163/1000000) :
    p^4096 ≤ Real.exp (t*(e-24980000)) := by
  by_cases h : e ≤ 24980000
  · let a : ℝ := 3102821/100000/776026197
    have h₁ : p ≤ Real.exp (a*(e-24980000)) := by
      apply le_trans _ (Real.add_one_le_exp _)
      simpa [add_comm, a] using affineTrial e p (hs h)
    have h₂ := pow_le_pow_left₀ hp h₁ 4096
    rw [← Real.exp_nat_mul] at h₂
    refine h₂.trans (Real.exp_le_exp.mpr ?_)
    have hx : t ≤ (4096:ℝ)*a := by unfold a; linarith
    push_cast
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr h)]
  · refine (pow_le_one₀ hp hu).trans ?_
    exact Real.one_le_exp_iff.mpr (mul_nonneg ht (by linarith))

theorem corrected {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, e i ≤ 1540) :
    (∑ i ∈ s, w i*(e i-1029/2)) ≤ (2051/2)*(∑ i ∈ s, w i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_nonneg (hw i hi) (sub_nonneg.mpr (he i hi))]

theorem fullBudget (w d : ℝ) (hw : w ≤ 1100000000) (hd : d ≤ 21) :
    989/1000000*w + 2051/2*d ≤ 1110000 := by linarith

theorem energyShift (w d e y : ℝ)
    (hx : e ≤ y+49152+989/1000000*w+d)
    (hc : 989/1000000*w+d ≤ 1087900) :
    e-24980000 ≤ y-23842948 := by linarith

#print axioms firstAcceptance
#print axioms contradictionKernel
#print axioms combinedCollision
#print axioms window
#print axioms cancelQuotient
#print axioms chord
#print axioms suffix
#print axioms affineTrial
#print axioms integrateRetries
#print axioms corrected
#print axioms fullBudget
#print axioms energyShift
end AkitaEnvelope
