import Binary

open Finset

namespace AkitaSlices

theorem exchange (hit miss a b : ℝ) (hh : miss ≤ hit) (ha : b ≤ a) :
    hit*b+miss*a ≤ hit*a+miss*b := by
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ha)]

theorem moveMass (a b : ℕ) (h : a+1 < b) :
    (a+1)^2+(b-1)^2 < a^2+b^2 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
  rw [hj, Nat.add_sub_cancel_left]
  nlinarith

theorem hingeExpansion (f : ℕ → ℝ) (n : ℕ) :
    f n = f 0+(f 1-f 0)*n+
      ∑ k ∈ range n, (f (k+2)-2*f (k+1)+f k)*((n:ℝ)-(k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t := sum_range_sub (fun k => f (k+1)-f k) n
    have d : ∑ k ∈ range n, (f (k+2)-2*f (k+1)+f k) = (f (n+1)-f n)-(f 1-f 0) := by
      refine Eq.trans ?_ t
      apply sum_congr rfl
      intro i _
      ring
    rw [sum_range_succ, Nat.cast_succ]
    have h : ∑ k ∈ range n, (f (k+2)-2*f (k+1)+f k)*((n:ℝ)+1-(k+1)) =
        (∑ k ∈ range n, (f (k+2)-2*f (k+1)+f k)*((n:ℝ)-(k+1)))+
        ∑ k ∈ range n, (f (k+2)-2*f (k+1)+f k) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [h,d]
    linarith only [ih]

theorem hingeOrder {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w v x : ι → ℝ) (cost : ι → ℝ) (a b : ℝ) (d : κ → ℝ) (cut : κ → ℝ)
    (hd : ∀ k, 0 ≤ d k)
    (repr : ∀ i, cost i = a+b*x i+∑ k, d k*max (x i-cut k) 0)
    (mass : ∑ i, w i = ∑ i, v i)
    (mean : ∑ i, w i*x i = ∑ i, v i*x i)
    (test : ∀ k, ∑ i, w i*max (x i-cut k) 0 ≤ ∑ i, v i*max (x i-cut k) 0) :
    ∑ i, w i*cost i ≤ ∑ i, v i*cost i := by
  have expand (f : ι → ℝ) :
      ∑ i, f i*cost i = a*(∑ i, f i)+b*(∑ i, f i*x i)+
      ∑ k, d k*(∑ i, f i*max (x i-cut k) 0) := by
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun k i => d k*(f i*max (x i-cut k) 0))]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [repr, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by ring
  rw [expand,expand,mass,mean]
  exact add_le_add le_rfl (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (test k) (hd k))

theorem deletionChord (hi lo width expected saving : ℝ)
    (h : lo ≤ hi) (hw : 0 < width) (he : saving ≤ expected) :
    hi-expected*(hi-lo)/width ≤ hi-saving*(hi-lo)/width := by
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)) hw.le) _

theorem layerWeight (positions : ℝ) :
    positions+positions/2+3*positions/10 = 18*positions/10 := by ring

theorem badPlacement (high back : ℕ) (h : high ≤ 1) (b : back ≤ 3) :
    5*high+back ≤ 10 := by omega

theorem partialAverage {ι : Type*} [Fintype ι] (w loss c : ι → ℝ)
    (hi lo width : ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (bound : ∀ i, c i ≤ hi-loss i*(hi-lo)/width) :
    ∑ i, w i*c i ≤ hi-(∑ i, w i*loss i)*(hi-lo)/width := by
  calc
    _ ≤ ∑ i, w i*(hi-loss i*(hi-lo)/width) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i)
    _ = (∑ i, w i)*hi-(∑ i, w i*loss i)*(hi-lo)/width := by
      rw [sum_mul, sum_mul, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hm,one_mul]

theorem parityCenter (even odd energy : ℝ) (mass : even+odd=448) :
    energy-(22*even+21*odd)+(even-odd)/2+9632=energy := by linarith

theorem derivativeCount (weight changes : ℕ) (hw : changes ≤ 2*weight)
    (hc : changes ≤ 2*(128-weight)) :
    changes ≤ 2*min weight (128-weight) := by omega

theorem blockExponent (total changes kept : ℕ)
    (h : 500 ≤ changes) (d : changes ≤ 2*total) (cap : total ≤ kept+30*2) :
    190 ≤ kept := by omega

theorem fourth (x : ℝ) (h :
    16*x ≤ 3*832^2+448^4*(4/5:ℝ)^190) : x ≤ 129793 := by
  have r : (3*832^2+448^4*(4/5:ℝ)^190)/16 ≤ 129793 := by norm_num
  linarith only [h,r]

theorem takePositive (c : ℝ) : (max (c-24) 0)^2 ≤ c^4/96^2 := by
  have h : max (c-24) 0 ≤ c^2/96 := by
    apply max_le
    · linarith only [sq_nonneg (c-48)]
    · positivity
  calc
    _ ≤ (c^2/96)^2 := pow_le_pow_left₀ (le_max_right _ _) h 2
    _ = _ := by ring

theorem shifted (r c : ℝ) (hr : 0 ≤ r) (hc : c ≤ 224) (hb : r ≤ 7520) :
    r+c+9632 ≤ 9656+(r+max (c-24) 0) ∧
    0 ≤ r+max (c-24) 0 ∧ r+max (c-24) 0 ≤ 7720 := by
  have u : max (c-24) 0 ≤ 200 := max_le (by linarith) (by norm_num)
  exact ⟨by linarith only [le_max_left (c-24) (0:ℝ)],
    add_nonneg hr (le_max_right _ _),by linarith⟩

theorem adjustedVariance (r y z : ℝ)
    (hr' : r^2 ≤ 31617) (hy' : y^2 ≤ 129793/96^2) (hz : z ≤ (r+y)^2) :
    z ≤ 33000 := by
  have joint : r^2*y^2 ≤ 31617*(129793/96^2) :=
    mul_le_mul hr' hy' (sq_nonneg y) (by norm_num)
  have bound : (r*y)^2 ≤ 31617*(129793/96^2) := by simpa only [mul_pow] using joint
  have cross : r*y ≤ 675 := by nlinarith
  linarith

theorem weightedPrice (a b p d z w k : ℝ) (hd : 0 ≤ d)
    (hz : b ≤ z*(a*p+b)) (h : (k-a*w)*p ≤ b*(w+d)) :
    (k-a*(w+z*d))*p ≤ b*(w+z*d) := by
  linarith only [h,mul_le_mul_of_nonneg_right hz hd]

theorem floorDiscount (p : ℝ) (hp : 9/1000 ≤ p) :
    200/199*(7/2500) ≤ 7000/23119*(18/25*p+200/199*(7/2500)) := by
  linarith

theorem chargeCell (x upper rate : ℝ) (hx : 0 ≤ x) (hu : x ≤ upper) :
    x*rate ≤ x+upper*max (rate-1) 0 := by
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (rate-1) (0:ℝ)) hx,
    mul_le_mul_of_nonneg_right hu (le_max_right (rate-1) (0:ℝ))]

theorem clipped (x cap h share p : ℝ) (lower : ℝ → ℝ)
    (hp : p ≤ 1) (hf : 0 ≤ lower cap)
    (big : 1 ≤ share*(5/4)*(h*cap/share)^6)
    (hb : p ≤ share*(5/4)*(h*x/share)^6+lower x) :
    p ≤ share*(5/4)*(h*min x cap/share)^6+lower (min x cap) := by
  rcases le_total x cap with a|a
  · rwa [min_eq_left a]
  · rw [min_eq_right a]
    linarith only [hp,big,hf]

theorem noImages (d : ℕ) :
    502858443440+d ≤ 505000000000 ↔ d ≤ 2141556560 := by omega

theorem generalBudget (p y : ℝ) (h : p ≤ y+5112/10^6)
    (hbad : y ≤ 4888/10^6) : p ≤ 1/100 := by linarith

theorem orthogonalCollision {ι κ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq ν]
    (label : ι → ν) (sign : κ → ν → ℝ)
    (h : ∀ a b, ∑ x : κ, sign x a * sign x b =
        if a = b then (Fintype.card κ : ℝ) else 0) :
    ∑ x : κ, (∑ i : ι, sign x (label i))^2 =
      (Fintype.card κ : ℝ) *
        ∑ i : ι, ∑ j : ι, if label i = label j then (1:ℝ) else 0 := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h]
  split <;> simp

theorem flipCharacter {ι : Type*} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι)
    (flip : ∀ x, f (e x) = -f x) : ∑ x : ι, f x = 0 := by
  have same := Equiv.sum_comp e f
  simp_rw [flip, sum_neg_distrib] at same
  linarith

theorem chargePair (a b : ℝ) (a₀ : 0 ≤ a) (a₂ : a ≤ 2)
    (b₀ : 0 ≤ b) (b₂ : b ≤ 2) :
    (4*a^3*b+4*a*b^3+12*a*b*(832-a^2-b^2))/16 ≤ 2496 := by
  have ab : a*b ≤ 4 := by nlinarith
  have h : 0 ≤ a*b*(a^2+b^2) := by positivity
  linarith only [h,ab]

theorem parityReserve (x error : ℝ)
    (budget : x ≤ 3*832^2/16+64*24+error) (bad : 134000 < x) :
    2672^2 ≤ error^2 := by
  have upper : (2672:ℝ) ≤ error := by linarith
  exact pow_le_pow_left₀ (by norm_num) upper 2

theorem transferredVariance (r y z : ℝ)
    (hr : r^2 ≤ 31617) (hy : y^2 ≤ 134000/96^2) (hz : z ≤ (r+y)^2) :
    z ≤ 33000 := by
  have joint := mul_le_mul hr hy (sq_nonneg y) (by norm_num : (0:ℝ) ≤ 31617)
  have bound : (r*y)^2 ≤ 31617*(134000/96^2) := by simpa only [mul_pow] using joint
  have cross : r*y ≤ 680 := by nlinarith
  linarith

theorem recoverShort {R A : Type*} [Ring R] [AddCommGroup A] (f : R → A) (h : ∃ z, f z ≠ f 0)
    (add : ∀ a b, f (a-b) = f a - f b) {x y : R}
    (short : x ≠ y → IsUnit (x-y)) (obs : ∀ a, f (x*a) = f (y*a)) : x = y := by
  by_contra ne
  obtain ⟨z,hz⟩ := h
  obtain ⟨u,hu⟩ := short ne
  have ha : (x-y)*(↑u⁻¹*z) = z := by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have f₀ : f 0 = 0 := by simpa using add 0 0
  apply hz
  rw [← ha, sub_mul, add, obs, sub_self, f₀]

end AkitaSlices
