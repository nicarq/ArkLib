import Rotation

open Finset

namespace AkitaPairEnergy

theorem crossTerm (x y : ℝ) : 2 * (x*y)^2 ≤ x^4+y^4 := by
  nlinarith only [sq_nonneg (x^2-y^2)]

theorem twoChannels (a b x y : ℝ) (h : x^2+y^2 ≤ a*b) :
    a^2+b^2+2*(x^2+y^2) ≤ (a+b)^2 := by linarith

theorem conjugatePower {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, (x i)^2 ≤ (∑ i ∈ s, x i)^2 := by
  calc
    _ ≤ ∑ i ∈ s, x i * ∑ j ∈ s, x j := by
      apply sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum hx hi) (hx i hi)
    _ = _ := by rw [← sum_mul, sq]

theorem traceScale (r t : ℝ) (ht : t ≤ 416*r^2) :
    9*t/(8*126976^2) ≤ (171*r/1000000)^2 := by
  linarith only [ht,sq_nonneg r]

theorem excessSplit (u v w a b c : ℝ) (hw : w ≤ c) :
    max 0 (u+v+w-(a+b+c)) ≤ max 0 (u-a)+max 0 (v-b) := by
  exact max_le (by positivity)
    (by linarith only [hw,le_max_right (0:ℝ) (u-a),le_max_right (0:ℝ) (v-b)])

theorem highProxy (h z u v d k : ℝ)
    (hh : 126976*h ≤ 3*(z+62*u)+37531648)
    (hk : 186*v+37531648 ≤ 126976*k)
    (hd : 1465/1000000*max 0 (u-v) ≤ d) :
    h ≤ k+3*z/126976+d := by
  linarith only [hh,hk,hd,le_max_left (0:ℝ) (u-v),le_max_right (0:ℝ) (u-v)]

theorem meanShift (l a z d : ℝ) (hl : l ≤ 1) (ha : a ≤ 0) (hz : z = 0) :
    l+a+z+d ≤ 1+d := by linarith

theorem shiftedOpening (e b n d : ℝ) (he : e ≤ 1+d) (hb : 0 ≤ b)
    (hn : b ≤ 2*n*397) (hd : 0 ≤ d) :
    4*e*b ≤ 8*n*397*(1+d) := by
  linarith only [mul_le_mul_of_nonneg_right he hb,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+d by positivity)]

theorem fixedSecond (x z l s : ℝ) (hl : 0 < l) (hs : 0 < s) :
    (x+z)^2 ≤ (1+s/l)*(x^2+l/s*z^2) := by
  have hl' := ne_of_gt hl
  have hs' := ne_of_gt hs
  field_simp
  nlinarith only [sq_nonneg (s*x-l*z)]

theorem fixedFourth (x z t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    (x+2*z)^4 ≤ (1+2*s/t)^3*(x^4+2*(t/s)^3*z^4) := by
  have a := pow_le_pow_left₀ (sq_nonneg (x+2*z)) (fixedSecond x (2*z) t (2*s) ht (by positivity)) 2
  have b := fixedSecond (x^2) (t/(2*s)*(2*z)^2) t (2*s) ht (by positivity)
  rw [mul_pow, ← pow_mul] at a
  apply a.trans
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg (1+2*s/t))
  convert c using 1
  field_simp

theorem periodicReadout (a b : ℤ) :
    a+8*b+8^2*a+8^3*b+8^4*a+8^5*b = 4161*(a+8*b) := by ring

theorem shortMinor (a b : ℤ) (ha : |a| ≤ 256) (hb : |b| ≤ 256)
    (h : 4294967197 ∣ a^2+b^2) : a=0 ∧ b=0 := by
  have a2 : a^2 ≤ 256^2 := by nlinarith [sq_abs a, abs_nonneg a]
  have b2 : b^2 ≤ 256^2 := by nlinarith [sq_abs b, abs_nonneg b]
  obtain ⟨k,hk⟩ := h
  have hk' : k=0 := by
    have : 0 ≤ a^2+b^2 := by positivity
    omega
  rw [hk'] at hk
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem geometricRatio {K : Type*} [Field K] (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*c=b^2) : c/b=b/a := by
  rw [div_eq_div_iff hb ha]
  linear_combination h

theorem oneSignString (a : ℤ) (ha : |a| ≤ 51*64) (hd : 4161 ∣ 2*a) : a=0 := by
  obtain ⟨k,hk⟩ := hd
  rw [abs_le] at ha
  omega

theorem digitSpread (a b c w : ℤ) (hw : 1 ≤ w) (ha : -w ≤ a) (hb : -w ≤ b)
    (hc : w = c) : 4031 ≤ a+64*b+4096*c := by omega

theorem separateMasks (a b : ℤ) (ha : |a| ≤ 2*64*14) (hb : |b| ≤ 2*64*14) :
    a-b < 4031 := by
  rw [abs_le] at ha hb
  omega

theorem determinantVanish (z : ℤ) (hz : |z| ≤ 3600^32)
    (h : (4294967197:ℤ)^12 ∣ z) : z=0 := by
  by_contra hn
  have hdiv : (4294967197:ℤ)^12 ∣ |z| := by
    rcases le_total 0 z with hz'|hz'
    · rwa [abs_of_nonneg hz']
    · rwa [abs_of_nonpos hz',dvd_neg]
  have hle := Int.le_of_dvd (abs_pos.mpr hn) hdiv
  exact (not_le_of_gt (show (3600:ℤ)^32 < 4294967197^12 by norm_num)) (hle.trans hz)

theorem powerMerge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a^(n+1)+b^(n+1) ≤ (a+b)^(n+1) := by
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (by linarith : a ≤ a+b) n) ha)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (by linarith : b ≤ a+b) n) hb)

theorem radiusTail (x t : ℝ) (ht : 0 < t) (hx : t < x) :
    1 ≤ x^8/t^8 := by
  rw [le_div_iff₀ (by positivity : 0<t^8),one_mul]
  exact pow_le_pow_left₀ ht.le hx.le _

end AkitaPairEnergy
