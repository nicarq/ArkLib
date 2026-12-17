import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
namespace AkitaHigh

theorem splitEnergy (z u h : ℝ) (hs : z = 32*h+u) :
    1024*h^2 = z^2+u^2+z+2*(-z*(u+1/2)) := by
  rw [hs]
  ring

theorem centeredPair (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem localPenalty {I : Type*} (s : Finset I) (z l : I → ℝ)
    (hl : ∑ i ∈ s, l i ^ 2 ≤ 53816) :
    (∑ i ∈ s, z i * l i)^2 ≤ 53816 * ∑ i ∈ s, z i ^ 2 := by
  have hz : 0 ≤ ∑ i ∈ s, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ i ∈ s, z i ^ 2) * ∑ i ∈ s, l i ^ 2 := sum_mul_sq_le_sq_mul_sq s z l
    _ ≤ (∑ i ∈ s, z i ^ 2) * 53816 := mul_le_mul_of_nonneg_left hl hz
    _ = _ := by ring

theorem penaltyDerivative (x a c : ℝ) :
    (1+2*c*x)+(1+x+c*x^2)*(2*a*x-1) =
    x*(2*c-1+2*a+(2*a-c)*x+2*a*c*x^2) := by ring

theorem signExcess (p m r b y : ℝ) (hp : 0 ≤ p) (hr : r ≤ b)
    (hy : y ≤ m) (h : m ≤ r*(1-p)+b*p) :
    max (y-r) 0 ≤ (b-r)*p := by
  apply max_le
  · linarith
  · exact mul_nonneg (sub_nonneg.mpr hr) hp

theorem cutoff (W U D R H : ℝ) (ident : 1024*H=W+U+D+2*R)
    (hw : W ≤ 752500000) (hu : U ≤ 11000000)
    (hd : D^2 ≤ 114688*W) (hr : R ≤ 48757000) :
    H ≤ 850000 := by
  have d : D ≤ 9300000 := by nlinarith [sq_nonneg (D-9300000)]
  linarith

theorem reverseCutoff (W U D R H : ℝ) (ident : 1024*H=W+U+D+2*R)
    (hw : W ≤ 1077097727) (hu : 0 ≤ U)
    (hd : D^2 ≤ 114688*W) (hr : -57172308 ≤ R) (hh : H ≤ 850000) :
    W < 996000000 := by
  have d : -11120000 ≤ D := by nlinarith only [hw, hd, sq_nonneg (D+11120000)]
  linarith

theorem twoRows (Z T P C : ℕ) (hz : Z ≤ 224*(2*92*250+6*512))
    (ht : T ≤ 8*1290000) (hp : P ≤ 8*344960) (hc : C ≤ 49152) :
    Z+T+P+C+79040 ≤ 24200000 := by omega

#print axioms splitEnergy
#print axioms centeredPair
#print axioms localPenalty
#print axioms penaltyDerivative
#print axioms signExcess
#print axioms cutoff
#print axioms reverseCutoff
#print axioms twoRows
end AkitaHigh
