import Mathlib

open Finset

namespace AkitaPairMass

variable {I : Type*} [Fintype I]

theorem quadraticSum [DecidableEq I] (x : I → ℝ) (m : I → I → ℝ) (k b : ℝ)
    (h : ∀ i j, x i*x j*m i j ≤ k*(x i^2+x j^2)/2 + if i = j then b*x i^2 else 0) :
    ∑ i, ∑ j, x i*x j*m i j ≤ (k*(Fintype.card I:ℝ)+b)*∑ i, x i^2 := by
  refine le_trans (sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => h i j) ?_
  simp only [mul_add, add_div, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← mul_sum]
  exact le_of_eq (by ring)

theorem pairCost (x y a k : ℝ) (h : |a| ≤ k) :
    x*y*a ≤ k*(x^2+y^2)/2 := by
  have l := (abs_le.mp h).1
  have u := (abs_le.mp h).2
  have p : 0 ≤ k := le_trans (abs_nonneg a) h
  rcases le_total 0 (x*y) with hxy | hxy
  · nlinarith [mul_le_mul_of_nonneg_left u hxy, mul_nonneg p (sq_nonneg (x-y))]
  · nlinarith [mul_le_mul_of_nonpos_left l hxy, mul_nonneg p (sq_nonneg (x+y))]

theorem groupedRates :
    ((350000+285000+2*15*200 : ℝ)/16+2 ≤ 201^2) ∧
    ((32000+15*200 : ℝ)/16 ≤ 47^2) ∧
    ((201+47+40 : ℝ)^2 + 30*157665/512 + 1 ≤ 304^2) ∧
    ((304*98/10^6 : ℝ)^2 < 9/10000) := by norm_num

theorem gridRank : (2*64 : ℕ)^4 < 2^32-99 := by norm_num

theorem jointGrid (u v s t uv b a r d : ℝ)
    (ht : 0 ≤ t) (hd : 0 ≤ d)
    (h1 : s ≤ u+d) (h2 : t ≤ v+d) (hu : 0 ≤ u)
    (small : t+u ≤ 2) (comparison : uv ≤ s*t+b+a+r) :
    uv-u*v ≤ b+a+r+2*d := by
  have first := mul_le_mul_of_nonneg_right h1 ht
  have second := mul_le_mul_of_nonneg_left h2 hu
  nlinarith [mul_le_mul_of_nonneg_left small hd]

theorem duplicateGrid (a b s t u v p q : ℝ) :
    (a+2*b*u+p)*(s+2*t*v+q) =
      a*s+2*b*s*u+2*a*t*v+a*q+s*p+4*b*t*u*v+2*b*u*q+2*t*v*p+p*q := by ring

theorem priceCover (a b c d f h x y z l r u v w g : ℝ)
    (price : g ≤ r+l*(x+y+z)) (hx : (l-b)*x-d*x^2 ≤ u)
    (hy : l*y-c*y^2-f*y^4 ≤ v) (hz : l*z-h*z^4 ≤ w)
    (fee : r+u+v+w ≤ a) :
    g ≤ a+b*x+c*y^2+d*x^2+f*y^4+h*z^4 := by linarith

theorem vertex (x b d : ℝ) (hd : 0 < d) :
    b*x-d*x^2 ≤ b^2/(4*d) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*d)]
  nlinarith [sq_nonneg (b-2*d*x)]

theorem quarticTangent (x t c f : ℝ) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    (2*c*t+4*f*t^3)*(x-t) ≤ c*(x^2-t^2)+f*(x^4-t^4) := by
  have h := mul_nonneg (sq_nonneg (x-t))
    (add_nonneg hc (mul_nonneg hf (add_nonneg (sq_nonneg (x+t)) (show 0 ≤ 2*t^2 by positivity))))
  linarith

theorem quarticBracket (l x a b c f : ℝ) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hl : 0 ≤ l)
    (lo : 2*c*a+4*f*a^3 ≤ l) (hi : l ≤ 2*c*b+4*f*b^3) :
    l*x-c*x^2-f*x^4 ≤ l*b-c*a^2-f*a^4 := by
  have grow (t : ℝ) (h : a ≤ t) : c*a^2+f*a^4 ≤ c*t^2+f*t^4 :=
    add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h _) hc)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h _) hf)
  rcases le_total x a with low | low
  · linarith [quarticTangent x a c f hc hf,
      mul_le_mul_of_nonpos_right lo (sub_nonpos.mpr low), mul_le_mul_of_nonneg_left hab hl]
  rcases le_total x b with high | high
  · linarith [grow x low, mul_le_mul_of_nonneg_left high hl]
  · linarith [quarticTangent x b c f hc hf, grow b hab,
      mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr high)]

theorem zeroSignedCross (p : ℝ) :
    p*((8*(-1)+(-1)*8+7)/(9*8^2)) + p/8^2 = 0 := by ring

theorem priceObstruction :
    (4/1000 : ℝ) < 1/249 ∧
    (1083/10^6 : ℝ) < (63/100)^2/249-51/100000 := by norm_num

theorem payDeviation (q s a x : ℝ) (hq : 0 < q) (hs : 0 < s) (ha : a^2 = a) :
    a*x ≤ a*(s/(2*q))+q/(2*s)*x^2 := by
  field_simp
  nlinarith [sq_nonneg (s*a-q*x), congrArg (fun z => s^2*z) ha]

theorem eventSum (p a x : I → ℝ) (q s : ℝ) (hq : 0 < q) (hs : 0 < s)
    (pos : ∀ i, 0 ≤ p i) (bit : ∀ i, a i^2 = a i) :
    ∑ i, p i*(a i*x i) ≤ (∑ i, p i*a i)*(s/(2*q))+q/(2*s)*∑ i, p i*x i^2 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (payDeviation q s _ _ hq hs (bit i)) (pos i)).trans
    (le_of_eq (by ring))

theorem varianceFee (p q s u : ℝ) (hp : q^2 ≤ p) (hq : 0 < q)
    (hs : 0 < s) (hu : 0 ≤ u) :
    q/(2*s)*u ≤ p*(u/(2*s*q)) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp hu]

theorem prefixTail (p t r m x y z c u : ℝ)
    (hr : 0 < r)
    (price : p*r ≤ m+t*(x+y+z*c))
    (certified : m+t*(x+y+z*u) ≤ t*r) :
    p ≤ t+t*z*((c-u)/r) := by
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hr]
  linarith

theorem averagedTail (w p delta : I → ℝ) (t z : ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i ≤ 1)
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (pref : ∀ i, p i ≤ t+t*z*delta i) (cross : ∑ i, w i*delta i ≤ 0) :
    ∑ i, w i*p i ≤ t := by
  calc
    _ ≤ ∑ i, w i*(t+t*z*delta i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pref i) (hw i)
    _ = (∑ i, w i)*t + (t*z)*∑ i, w i*delta i := by
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ t := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht hz) cross]

theorem correlatedSquares (x y a b : ℝ) :
    (x+a)^2*(y+b)^2 =
      (x^2+2*x*a)*(y^2+2*y*b)+a^2*b^2+
      (x^2+2*x*a)*b^2+a^2*(y^2+2*y*b) := by ring

theorem mixedUpper (x y b k m : ℝ) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hy : k ≤ y) (hb : b ≤ x+1)
    (size : k ≤ 285000) (joint : m ≤ b*k+350000*100+1) :
    m-x*y ≤ 35285001 := by
  linarith [mul_le_mul_of_nonneg_left hy hx, mul_le_mul_of_nonneg_right hb hk]

theorem splitCovariance (w a : I → ℝ) (budget : ℝ) (p q r s : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, w i ≤ a i)
    (hh : ∀ i j, r i j + s i j ≤ 72/10^6)
    (cost : 72/10^6*(∑ i, a i)^2 ≤ budget) :
    ∑ i, ∑ j, w i*w j*(p i j+q i j+r i j+s i j) ≤
    (∑ i, ∑ j, w i*w j*(p i j+q i j)) + budget := by
  have bound (i j : I) :
      w i*w j*(p i j+q i j+r i j+s i j) ≤
      w i*w j*(p i j+q i j)+72/10^6*(a i*a j) := by
    have h := mul_le_mul (ha i) (ha j) (hw j) ((hw i).trans (ha i))
    linarith [mul_le_mul_of_nonneg_left (hh i j) (mul_nonneg (hw i) (hw j))]
  refine le_trans (sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bound i j) ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [sq] at cost
  exact add_le_add le_rfl cost

theorem openingAndMixed : (206/10^6 : ℝ)+4/10^6+10/10^6 = 22/100000 := by norm_num

theorem rateArithmetic :
    (598/10000 : ℝ)^2 ≤ 358/100000 ∧
    (210/10^6 : ℝ)+10/10^6 = 22/100000 ∧
    (4/10000 : ℝ)+200/199*(358/100000) < 4/1000 := by norm_num

end AkitaPairMass
