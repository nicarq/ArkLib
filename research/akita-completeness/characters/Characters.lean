import Mathlib

open Finset
open scoped ComplexConjugate

namespace AkitaCharacters

theorem translateSum {ι : Type*} [Fintype ι] (f : ι → ℂ) (e : Equiv.Perm ι)
    (z : ℂ) (hne : z ≠ 1) (h : ∀ i, f (e i) = z*f i) : ∑ i, f i = 0 := by
  have he := Equiv.sum_comp e f
  simp_rw [h, ← mul_sum] at he
  exact (mul_eq_zero.mp (show (z-1)*∑ i, f i = 0 by rw [sub_mul, he, one_mul, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

theorem weightedCollision {ι κ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq ν]
    (label : ι → ν) (χ : κ → ν → ℂ) (u : ι → ℂ)
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (hχ : ∀ a b, ∑ x : κ, χ x a * conj (χ x b) =
        if a = b then (Fintype.card κ : ℂ) else 0) :
    ∑ x : κ, ‖∑ i : ι, u i * χ x (label i)‖^2 ≤
      (Fintype.card κ : ℝ) * ∑ i : ι, ∑ j : ι, if label i = label j then (1:ℝ) else 0 := by
  have expand (x : κ) :
      ‖∑ i : ι, u i * χ x (label i)‖^2 =
        ∑ i : ι, ∑ j : ι,
          (u i * conj (u j) * (χ x (label i) * conj (χ x (label j)))).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (∑ i, u i * χ x (label i))),
      ← Complex.mul_conj,
      map_sum, sum_mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Complex.re_sum, ← mul_sum, hχ]
  split
  · have h : (u i * conj (u j)).re ≤ 1 := by
      apply le_trans (Complex.re_le_norm _)
      rw [norm_mul, Complex.norm_conj]
      simpa using mul_le_mul (hu i) (hu j) (norm_nonneg _) zero_le_one
    rw [Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, mul_one]
    simpa using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
  · simp

theorem packedTranspose (a b : ℤ) (plus : 4 ∣ a+b) (minus : 4 ∣ b-a) :
    2 ∣ a ∧ 2 ∣ b := by omega

theorem signedSupport (s t : ℤ) (x y : ℕ)
    (hs : s = (x:ℤ) ∨ s = -(x:ℤ)) (ht : t = (y:ℤ) ∨ t = -(y:ℤ)) :
    (s-t)%2 = ((x:ℤ)+y)%2 := by omega

theorem sharedPhase {ι : Type*} [Fintype ι] (z : ι → ℂ) (s : Finset ι)
    (hz : ∀ i, ‖z i‖ ≤ 1) : ‖∏ i, z i‖ ≤ ‖∏ i ∈ s, z i‖ := by
  classical
  rw [← prod_mul_prod_compl s, norm_mul]
  have h : ‖∏ i ∈ sᶜ, z i‖ ≤ 1 := by
    rw [norm_prod]
    suffices ∀ t : Finset ι, ∏ i ∈ t, ‖z i‖ ≤ 1 from this sᶜ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi]
      simpa using mul_le_mul (hz i) ih (by positivity) zero_le_one
  exact mul_le_of_le_one_right (norm_nonneg _) h

theorem secondNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ → ℝ) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, ∑ x, (f i x)^2 ≤ (b i)^2) :
    ∑ x, (∑ i, f i x)^2 ≤ (∑ i, b i)^2 := by
  have pair (i j : ι) : ∑ x, f i x * f j x ≤ b i*b j := by
    have q := (sum_mul_sq_le_sq_mul_sq univ (f i) (f j)).trans
      (mul_le_mul (h i) (h j) (by positivity) (sq_nonneg _))
    rw [← mul_pow] at q
    nlinarith [mul_nonneg (hb i) (hb j)]
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => pair i j

theorem threshold {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ i, if c < f i then c^2 else 0) ≤ ∑ i, (f i)^2 := by
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact pow_le_pow_left₀ hc hi.le _
  · exact sq_nonneg _

theorem secondMoment (v : ℝ) (h : v = 832*(1513/4)) : v = 314704 := by linarith

theorem thirdMoment (v : ℝ) (h : v = 1600*5151) : v = 8241600 := by linarith

theorem fourthMoment (v : ℝ)
    (h : v = 3*314704^2+3136*(5300209/16-3*(1513/4)^2)) :
    v = 296808632440 := by linarith

theorem covariance (l m t : ℝ)
    (hl : |l| ≤ 1/10^16) (hm : |m| ≤ 19040) (ht : 2*|t| ≤ 1/10^8) :
    |t-l*m| ≤ 5002/10^12 := by
  have h := mul_le_mul hl hm (abs_nonneg m) (by norm_num)
  rw [← abs_mul] at h
  linarith only [ht,h,abs_sub t (l*m)]

theorem jointSecond (low cross mid bound : ℝ)
    (h : |low-314704|+2*|cross| ≤ 1/10^8) (hm : mid ≤ bound) :
    low+2*cross+mid ≤ 314704+bound+1 := by
  linarith only [h,hm,le_abs_self (low-314704),le_abs_self cross]

theorem jointFourth (low cube square linear mid first second a b : ℝ)
    (h : |low-296808632440|+4*|cube-8241600*first|+
         6*|square-314704*second|+4*|linear| ≤ 10^9)
    (hm : mid ≤ b) (h1 : first ≤ 0) (h2 : second ≤ a) :
    low+4*cube+6*square+4*linear+mid ≤ 296808632440+6*314704*a+b+10^9 := by
  linarith only [h,hm,h1,h2,le_abs_self (low-296808632440),le_abs_self (cube-8241600*first),
    le_abs_self (square-314704*second),le_abs_self linear]

theorem middleSquare (l : ℝ) (h : l ≤ 2) : 683*(832/2+l) ≤ 285494 := by linarith

theorem middleFourth (l p : ℝ) (h : l ≤ 2) (hp : 0 ≤ p) (h8 : p ≤ 8) :
    683^2*(3*(832/2)^2+3*832*l+p^2) ≤ 244544729536 := by
  have : p^2 ≤ 64 := by nlinarith
  linarith

theorem charge (p q extra : ℝ) (hp : 0 ≤ p) (h : p ≤ extra) :
    p*q ≤ (47/50)*(p+extra*max (q/(47/50)-1) 0) := by
  have u := mul_le_mul_of_nonneg_left (le_max_left (q/(47/50)-1) 0) hp
  have v := mul_le_mul_of_nonneg_right h (le_max_right (q/(47/50)-1) 0)
  linarith

theorem finiteFourth {ι : Type*} [Fintype ι] (w l g : ι → ℝ)
    (first second a b : ℝ)
    (h : |(∑ i, w i*l i^4)-296808632440|+
        4*|(∑ i, w i*l i^3*g i)-8241600*first|+
        6*|(∑ i, w i*l i^2*g i^2)-314704*second|+
        4*|∑ i, w i*l i*g i^3| ≤ 10^9)
    (hm : ∑ i, w i*g i^4 ≤ b) (h1 : first ≤ 0) (h2 : second ≤ a) :
    ∑ i, w i*(l i+g i)^4 ≤ 296808632440+6*314704*a+b+10^9 := by
  refine le_trans ?_ (jointFourth _ _ _ _ _ _ _ _ _ h hm h1 h2)
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => le_of_eq (by ring)

theorem rowCriterion {K V X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (obs : V →ₗ[K] X) (target : V →ₗ[K] Y)
    (h : ∀ y : Y, ∃ u, obs u = 0 ∧ target u = y) (base : V) (y : Y) :
    ∃ z, obs z = obs base ∧ target z = y := by
  obtain ⟨u,hu,hy⟩ := h (y-target base)
  exact ⟨u+base, by rw [map_add,hu,zero_add], by rw [map_add,hy,sub_add_cancel]⟩

theorem adaptiveLoss {ι : Type*} [Fintype ι] (active : ι → Prop)
    [DecidablePred active] (old fresh loss : ι → ℝ)
    (ho : ∀ i, loss i ≤ old i) (hf : ∀ i, active i → loss i ≤ fresh i) :
    (∑ i, loss i) ≤ ∑ i, if active i then min (old i) (fresh i) else old i := by
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i ok
    exact le_min (ho i) (hf i ok)
  · exact ho i

theorem adaptiveCost {ι : Type*} [Fintype ι] (active : ι → Prop)
    [DecidablePred active] (old fresh : ι → ℝ) :
    (∑ i, if active i then min (old i) (fresh i) else old i) ≤ ∑ i, old i := by
  refine sum_le_sum fun i _ => ?_
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem allRoots (p err : ℝ) (h : p ≤ err+5111567076/10^12) :
    p ≤ err+5112/10^6 := by linarith

end AkitaCharacters
