import Mathlib

open Finset

namespace AkitaShiftPrice

theorem slotDigits : ∀ s : Fin 11,
    8*s.val % 11 ≤ 2 ↔ ∀ i : Fin 8, (8*s.val+i.val) % 11 < 10 := by decide

theorem distinctResidues (x y i j : ℤ) (hx : 0 ≤ x) (hX : x < 16)
    (hy : 0 ≤ y) (hY : y < 16) (hi : 0 ≤ i) (hI : i < 128)
    (hj : 0 ≤ j) (hJ : j < 128)
    (he : (x - 16*i) % 2048 = (y - 16*j) % 2048) : x=y ∧ i=j := by
  omega

theorem lateNorm (z : ℤ) (hz : |z| ≤ 1549^40)
    (hd : (4294967197:ℤ)^20 ∣ z) : z=0 := by
  by_contra hn
  have h : (4294967197:ℤ)^20 ∣ |z| := by
    rcases le_total 0 z with h'|h'
    · rwa [abs_of_nonneg h']
    · rwa [abs_of_nonpos h',dvd_neg]
  have hle := Int.le_of_dvd (abs_pos.mpr hn) h
  exact (not_le_of_gt (show (1549:ℤ)^40 < 4294967197^20 by norm_num)) (hle.trans hz)

theorem fixedOrbit {K : Type*} [Field K] (x w : K) (hw : w ≠ 1) (hx : x=w*x) :
    x=0 := by
  have : (w-1)*x=0 := by rw [sub_mul,one_mul,← hx,sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw)

theorem bigLabel (k l r s : ℤ) (hk : 4 ≤ k) (hK : k ≤ 60)
    (h : |k+l-128*r| ≤ 3) : 4 ≤ |k-l-128*s| := by
  rw [abs_le] at h
  rw [le_abs]
  omega

theorem packedPair (k l : ℤ) : (k+l)^2+(k-l)^2=2*(k^2+l^2) := by ring

theorem oneSiteWeight (s : ℝ) (h : s ≤ 32) :
    5335/100 ≤ 2*(121*245/1000+5*190/1000)-s*245/1000 := by linarith

theorem weightedConditional {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i) {c : ℝ} (hf : ∀ i ∈ s, |f i| ≤ c) :
    |∑ i ∈ s, w i*f i*g i| ≤ c * ∑ i ∈ s, w i*|g i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul,abs_mul,abs_of_nonneg (h i hi),← mul_assoc,mul_comm c]
  gcongr
  · exact h i hi
  · exact hf i hi

theorem crossTrace (ta tb e a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htb : 0 ≤ tb) (ha' : ta ≤ a^2) (hb' : tb ≤ b^2)
    (h : e^2 ≤ ta*tb) : tb+2*e ≤ b^2+2*a*b := by
  have he : e^2 ≤ (a*b)^2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul ha' hb' htb (sq_nonneg _))
  have he' : e ≤ a*b := by nlinarith [mul_nonneg ha hb]
  linarith

theorem splitCube (m z a : ℝ) :
    m*z^3=m*a^3+(m*z)*(z-a)*z+(m*a)*(z-a)*(z+a) := by ring

theorem mixedFourth (m z : ℝ) :
    (m+z)^4=m^4+4*m^3*z+6*m^2*z^2+4*m*z^3+z^4 := by ring

theorem lowFourth (l t : ℝ) :
    (l+t)^4=296808632440+6*314704*t^2+4*8241600*t+t^4+
      ((l^4-296808632440)+4*(l^3-8241600)*t+6*(l^2-314704)*t^2+4*l*t^3) := by
  ring

theorem lowSecond (l t : ℝ) :
    (l+t)^2=314704+t^2+((l^2-314704)+2*l*t) := by ring

theorem shiftedCenter (u t raw h : ℝ) (hu : u ≤ 25*14336+28*6000+t)
    (ht : 0 ≤ t) (hh : 126976*h ≤ 3*(raw+62*u)+37531648) :
    h ≤ 1070+3*raw/126976+1465*t/1000000 := by linarith

theorem thirdFromFourth (p v a : ℝ) (ha : 0 ≤ a) (hp : p^2 ≤ v*a^2)
    (hv : v ≤ 16*a^4) : |p| ≤ 4*a^3 := by
  have hh : |p|^2 ≤ (4*a^3)^2 := by
    rw [sq_abs]
    nlinarith only [hp,mul_le_mul_of_nonneg_right hv (sq_nonneg a)]
  exact le_of_sq_le_sq hh (by positivity)

theorem normalized {x p y w a g d : ℝ} (hg : 0 < g) (hd : d < 1) (hx : 0 ≤ x)
    (hw : g*(1-d) ≤ w-a) (hp : (w-a)*x ≤ p*y) :
    x ≤ p*y/g*(1/(1-d)) := by
  rw [one_div, ← div_eq_mul_inv, div_div]
  exact (le_div_iff₀ (mul_pos hg (by linarith))).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hw hx,hp])

end AkitaShiftPrice
