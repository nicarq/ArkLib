import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AkitaOpenings

theorem activeOpeningSlots {b d : ℕ}
    (h : b = 327 ∨ b = 492 ∨ b = 703 ∨ b = 891 ∨ b = 1010 ∨ b = 359)
    (hd : d < 11) (hhigh : (11*b+d)/8 < 640) :
    (11*b+d)/8 = 449 ∨ (11*b+d)/8 = 450 ∨
    (11*b+d)/8 = 493 ∨ (11*b+d)/8 = 494 := by omega

theorem rowsFromOpenings (b : ℕ) (hb : b = 327 ∨ b = 1010) (d : ℕ) (hd : d < 11) :
    (b = 327 ∧ (15360+(11*b+d)/8)/256 = 61 ∧
      ((15360+(11*b+d)/8)%256 = 193 ∨ (15360+(11*b+d)/8)%256 = 194)) ∨
    (b = 1010 ∧ (15360+(11*b+d)/8)/256 = 65) := by omega

theorem newRows (d : ℕ) (hd : d < 32) :
    (12288 + 32*17 + d)/1024 = 12 ∧
    (12288 + 32*40 + d)/1024 = 13 ∧
    (12288 + 32*65 + d)/1024 = 14 ∧
    (∀ j : ℕ, j < 128 → (15808 + 128*61+j)/1024 = 23) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro j hj
  omega

theorem freshSlot {R : Type*} [CommRing R] (a u b : R) (hu : a*u = 1) :
    Function.Bijective (fun x : R => a*x+b) := by
  constructor
  · intro x y h
    have hs : a*x=a*y := add_right_cancel h
    calc
      x = (a*u)*x := by rw [hu, one_mul]
      _ = u*(a*x) := by ring
      _ = u*(a*y) := by rw [hs]
      _ = y := by rw [← mul_assoc, mul_comm u a, hu, one_mul]
  · intro y
    use u*(y-b)
    change a*(u*(y-b))+b=y
    rw [← mul_assoc, hu, one_mul, sub_add_cancel]

theorem rowException (m0 m1 m2 m3 m4 im bad p u : ℝ)
    (hb : bad ≤ m0 + m1 + m2 + m3 + m4 + im)
    (h0 : m0 ≤ 14*p) (h1 : m1 ≤ 14*p)
    (h2 : m2 ≤ 12*p) (h3 : m3 ≤ 12*p) (h4 : m4 ≤ 12*p)
    (h5 : im ≤ u) : bad ≤ 64*p + u := by linarith

theorem floorStep (s t : ℕ) (h : s ≤ 16*t) : s/16 ≤ t := by omega

theorem positivePart (w m h : ℝ) (hm : m ≤ h) :
    (max 0 (w-h))^2 ≤ (w-m)^2 := by
  by_cases hw : 0 ≤ w-h
  · rw [max_eq_right hw]
    nlinarith
  · rw [max_eq_left (le_of_not_ge hw), zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem conditionalSquare {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (x : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hy : ∑ i ∈ s, w i * y i = 0) :
    ∑ i ∈ s, w i * (x + y i)^2 = x^2 + ∑ i ∈ s, w i * (y i)^2 := by
  calc
    _ = ∑ i ∈ s, (x^2 * w i + 2*x*(w i*y i) + w i*(y i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hw, hy]
      ring

theorem energyGap (w h x p m c e : ℝ)
    (hw : h ≤ 1191000000) (hx : x ≤ 20984545 + 430000) (hm : m ≤ 1382978)
    (hc : c ≤ 49152) (he : e ≤ x + 12/(11*1024)*w + p + c)
    (hbad : 24900000 < e) :
    784500 < 12/(11*1024)*max 0 (w-h) + (p-m) := by
  linarith [le_max_right (0:ℝ) (w-h)]

theorem squareBudget (w p bad : ℝ)
    (hw : w ≤ (1001/400)*201000000000000)
    (hp : p ≤ 176196389)
    (hb : bad*784500^2 ≤ (12/(11*1024))^2*w + p) :
    bad ≤ 1214/1000000 := by linarith

theorem conditionalGuarantee (a b c d bad : ℝ)
    (ha : a ≤ 1214/1000000) (hb : b ≤ 55/1000000)
    (hc : c ≤ 3/1000000) (hd : d ≤ 1/1000000)
    (hs : bad ≤ a+b+c+d) : 1-bad ≥ 998727/1000000 := by linarith

end AkitaOpenings

#print axioms AkitaOpenings.activeOpeningSlots
#print axioms AkitaOpenings.rowsFromOpenings
#print axioms AkitaOpenings.newRows
#print axioms AkitaOpenings.freshSlot
#print axioms AkitaOpenings.rowException
#print axioms AkitaOpenings.floorStep
#print axioms AkitaOpenings.positivePart
#print axioms AkitaOpenings.conditionalSquare
#print axioms AkitaOpenings.energyGap
#print axioms AkitaOpenings.squareBudget
#print axioms AkitaOpenings.conditionalGuarantee
