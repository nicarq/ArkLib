import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AkitaPlacement

theorem signedRoot (s t : ℤ) (hs : -6 ≤ s ∧ s ≤ 6) (ht : -2 ≤ t ∧ t ≤ 2) :
    -64 ≤ s*t ∧ s*t < 64 := by
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  constructor <;> nlinarith

theorem responseBand (k : ℕ) (hk : k < 2560) :
    (12288 + 32 * (6*k/256)) / 1024 = if k < 1366 then 12 else 13 := by
  split <;> omega

theorem commitmentBand (b d : ℕ) (hb : b ≤ 708) (hd : d < 11) :
    64 ≤ (16768+11*b+d)/256 ∧ (16768+11*b+d)/256 < 96 := by omega

theorem openingBand (b d : ℕ) (hb : 745 ≤ b) (h : b < 1024) (hd : d < 11) :
    64 ≤ (15360+(11*b+d)/8)/256 ∧ (15360+(11*b+d)/8)/256 < 96 := by omega

theorem imageBand (r j : ℕ) (hr : 61 ≤ r ∧ r ≤ 68) (hj : j < 64) :
    (15808+128*r+j)/1024 = 23 := by omega

theorem highSlots (a b d : ℕ) (ha : a ≤ 56) (hb : b ≤ 66) (hd : d ≤ 18) :
    180 ≤ 320-(a+b+d) := by omega

theorem tripleMiss (m x : ℝ) :
    (m-x)*(m-x-1)*(m-x-2) =
    m*(m-1)*(m-2) - 3*(m-1)*(m-2)*x + 3*(m-2)*x*(x-1) - x*(x-1)*(x-2) := by
  ring

theorem preserveLastImage {R : Type*} [CommRing R] (c u t : R)
    (hc : u*c=1) (h : c*t=0) : t=0 := by
  calc
    t = (u*c)*t := by rw [hc,one_mul]
    _ = 0 := by rw [mul_assoc,h,mul_zero]

theorem isolateDigit {R : Type*} [CommRing R] (a b u : R) (f : R → R)
    (h : (a-b)*u=1) (hf : ∀ x, f ((a-b)*x)=0) : ∀ y, f y=0 := by
  intro y
  have e := hf (u*y)
  rwa [← mul_assoc,h,one_mul] at e

theorem rankBits (a b k : ℕ) (h : 32*k+4 ≤ 4*a+b) :
    32*(128*k)+512 ≤ 512*a+128*b := by omega

theorem unionCost (p : ℝ) (hp : p ≤ 1001/1000) : 8*255*p < 2048 := by linarith

theorem energyGap (w h x p m c e : ℝ)
    (hw : h ≤ 1205000000) (hx : x ≤ 20984545 + 430000) (hm : m ≤ 1382978)
    (hc : c ≤ 49152) (he : e ≤ x + 12/(11*1024)*w + p + c)
    (hbad : 24900000 < e) :
    769500 < 12/(11*1024)*max 0 (w-h) + (p-m) := by
  linarith [le_max_right (0:ℝ) (w-h)]

theorem squareBudget (w p bad : ℝ)
    (hw : w ≤ (1001/350)*205000000000000)
    (hp : p ≤ 176196389)
    (hb : bad*769500^2 ≤ (12/(11*1024))^2*w + p) :
    bad ≤ 1422/1000000 := by linarith

theorem conditionalGuarantee (a b c d bad : ℝ)
    (ha : a ≤ 1422/1000000) (hb : b ≤ 63/1000000)
    (hc : c ≤ 3/1000000) (hd : d ≤ 1/1000000)
    (hs : bad ≤ a+b+c+d) : 1-bad ≥ 998511/1000000 := by linarith

end AkitaPlacement

#print axioms AkitaPlacement.signedRoot
#print axioms AkitaPlacement.responseBand
#print axioms AkitaPlacement.commitmentBand
#print axioms AkitaPlacement.openingBand
#print axioms AkitaPlacement.imageBand
#print axioms AkitaPlacement.highSlots
#print axioms AkitaPlacement.tripleMiss
#print axioms AkitaPlacement.preserveLastImage
#print axioms AkitaPlacement.isolateDigit
#print axioms AkitaPlacement.rankBits
#print axioms AkitaPlacement.unionCost
#print axioms AkitaPlacement.energyGap
#print axioms AkitaPlacement.squareBudget
#print axioms AkitaPlacement.conditionalGuarantee
