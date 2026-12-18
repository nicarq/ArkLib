import Mathlib

open Finset

namespace AkitaFourRows

variable {I Ω : Type*}

theorem selectBlocks (s t u : Finset I) (f : I → ℝ) (hs : s ⊆ t) (ht : t ⊆ u)
    (ne : s.card ≠ 0) (pos : ∀ i, 0 ≤ f i) (bd : ∀ i, f i ≤ 1) (p : ℕ) :
    (∏ i ∈ u, f i)^p ≤ (∑ i ∈ t, f i ^ (p*s.card)) / (s.card : ℝ) := by
  have nz : (s.card : ℝ) ≠ 0 := by exact_mod_cast ne
  have weight : (∑ _i ∈ s, (s.card : ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ nz]
  have a := Real.geom_mean_le_arith_mean_weighted s
    (fun _ => (s.card : ℝ)⁻¹) (fun i => (f i^p)^s.card)
    (fun _ _ => by positivity) weight (fun i _ => pow_nonneg (pow_nonneg (pos i) _) _)
  simp only [fun i => Real.pow_rpow_inv_natCast (pow_nonneg (pos i) p) ne,
    ← mul_sum] at a
  simp only [← pow_mul] at a
  rw [div_eq_inv_mul, ← prod_pow]
  have drop := prod_le_prod_of_subset_of_le_one₀ (f := fun i => f i ^ p) (hs.trans ht)
    (fun i _ => pow_nonneg (pos i) p) (fun i _ _ => pow_le_one₀ (pos i) (bd i))
  exact drop.trans (a.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => pow_nonneg (pos i) _)) (by positivity)))

theorem projectedSum [Fintype Ω] (s : Finset I) (mass target : Ω → ℝ)
    (charge : Ω → I → ℝ) (d k : ℝ) (hm : ∀ w, 0 ≤ mass w)
    (point : ∀ w, d*target w ≤ ∑ i ∈ s, charge w i)
    (cost : ∀ i ∈ s, ∑ w, mass w * charge w i ≤ k) :
    d * ∑ w, mass w * target w ≤ s.card*k := by
  calc
    _ = ∑ w, mass w * (d*target w) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ w, mass w * ∑ i ∈ s, charge w i :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (point w) (hm w)
    _ ≤ s.card*k := by
      simp_rw [mul_sum]
      rw [sum_comm]
      simpa using sum_le_sum cost

theorem averageLayers (s : Finset I) (p z : I → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∑ i ∈ s, p i = 1) (hz : ∀ i ∈ s, 0 ≤ z i) (m : ℕ) :
    (∑ i ∈ s, p i * z i)^m ≤ ∑ i ∈ s, p i * z i^m :=
  Real.pow_arith_mean_le_arith_mean_pow s p z hp h hz m

theorem layerTangent (t a : ℝ) (ht : t < 1) (ha : a ≤ 1) (m : ℕ) :
    (1-a)^m ≤ (1-t)^m * Real.exp (m*((t-a)/(1-t))) := by
  have q := sub_pos.mpr ht
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t-a)/(1-t))) q.le
  have id : (1-t)*((t-a)/(1-t)+1) = 1-a := by field_simp; ring
  rw [id] at b
  rw [Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha) b m

theorem upperExp (x : ℝ) (h : x < 1) : Real.exp x ≤ (1-x)⁻¹ := by
  rw [le_inv_comm₀ (Real.exp_pos _) (sub_pos.mpr h), ← Real.exp_neg]
  linarith [Real.add_one_le_exp (-x)]

theorem centeredLow (p : ℕ) (h : p < 2) :
    (if p = 0 then (420 : ℝ) else 336) = 378 + 42*(-1)^p := by
  interval_cases p <;> norm_num

theorem centeredProduct (x y a b d : ℝ) :
    (x-d)*(y-d)-(a-d)*(b-d) + d*(x-a)+d*(y-b) = x*y-a*b := by ring

theorem signPacking (x y a b : ℤ) (h : (x+y-a-b)%16 = 0) (k : (y-x-b+a)%16 = 0) :
    (x-a)%8 = 0 ∧ (y-b)%8 = 0 := by omega

theorem leadingCannotCoverBoth (r s : ℕ) :
    (s+341)%512 ≠ r ∨ (r+341)%512 ≠ s := by omega

theorem distinctPositions (r s j : ℤ) (h : r < s) (h' : s < r+11)
    (x : (256*r+j-16768)%11 = 0) : (256*s+j-16768)%11 ≠ 0 := by omega

theorem pricedPair (a b r x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ 16040559/20000000) (h2 : b ≤ 16040559/20000000)
    (gap : 1100/11063 ≤ r) :
    a*b*x/r ≤ 13/2*|x| := by
  have law : a*b ≤ (16040559/20000000 : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul h1 h2 hb (by norm_num)
  rw [div_le_iff₀ (by linarith : 0 < r)]
  apply (mul_le_mul_of_nonneg_left (le_abs_self x) (mul_nonneg ha hb)).trans
  nlinarith [mul_le_mul_of_nonneg_right (show a*b ≤ 13/2*r by linarith) (abs_nonneg x)]

theorem arrowMinor {K : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (s : Finset Ω) (v : Ω → K) (inj : Set.InjOn v s)
    (bad : ∀ x ∈ s, (Matrix.scalar I (v x) - A).det = 0) :
    s.card ≤ Fintype.card I := by
  classical
  have sub : s.image v ⊆ A.charpoly.roots.toFinset := by
    intro y h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero,
      Polynomial.IsRoot, Matrix.eval_charpoly]
    exact bad x hx
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans A.charpoly_natDegree_eq_dim.le))

theorem covarianceCost (prod mean first second : ℝ) (h : |prod| ≤ mean) :
    |prod-first*second| ≤ mean+(first^2+second^2)/2 := by
  refine (abs_sub _ _).trans (add_le_add h ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (first-second), sq_nonneg (first+second)]

theorem integratedCost [Fintype Ω] (mass a b prod : Ω → ℝ) (hm : ∀ w, 0 ≤ mass w)
    (j m : ℝ) (joint : ∑ w, mass w * |prod w| ≤ j)
    (left : ∑ w, mass w * (a w)^2 ≤ m) (right : ∑ w, mass w * (b w)^2 ≤ m) :
    ∑ w, mass w * |prod w-a w*b w| ≤ j+m := by
  calc
    _ ≤ ∑ w, (mass w * |prod w|+(mass w * (a w)^2+mass w * (b w)^2)/2) := by
      apply sum_le_sum
      intro w _
      apply (mul_le_mul_of_nonneg_left (covarianceCost (prod w) _ (a w) (b w) le_rfl)
        (hm w)).trans
      exact le_of_eq (by ring)
    _ ≤ j+m := by
      rw [sum_add_distrib, ← sum_div, sum_add_distrib]
      linarith

theorem uncovered (q mixed cubic last h : ℝ) (a : 0 ≤ mixed) (b : 0 ≤ last) (c : 0 ≤ h)
    (hi : q+h+6*mixed+4*cubic+4*last ≤ 121/100) :
    q+4*cubic+4*mixed ≤ 121/100 := by linarith

theorem conditionedBudget (eligible exception middle missing : ℝ)
    (main : eligible ≤ 1/10^6) (bad : exception ≤ 18/10^8) (aux : middle ≤ 0)
    (outside : missing ≤ 4/10^4) :
    missing+200/199*(358/10^5+17900/11063*(eligible+121/100*exception+middle)) <
      4/1000 := by linarith

theorem coverageCount (m b : ℕ) (h : m ≤ 7) (c : b ≤ 65536) :
    1+m*(536870912+2097152)+b*257 ≤ 3789619201 := by omega

theorem slopeChange (a b : ℤ) (h : a^2+b^2 < 4294967197)
    (zero : (a^2+b^2)%4294967197 = 0) : a = 0 ∧ b = 0 := by
  have pos : 0 ≤ a^2+b^2 := by positivity
  rw [Int.emod_eq_of_lt pos h] at zero
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem absorbMiss (p : ℝ) (h : p ≤ 1/2^32) :
    13/2*p ≤ 18/10^8 := by linarith

theorem nominalWeight (x y : ℝ) (h : x ≤ 131458/10^12) (hd : y ≤ 13/2*x) :
    y ≤ 1/10^6 := by linarith

theorem phaseTest (loss cut : ℝ) (h : cut ≤ loss) :
    Real.exp (-loss) ≤ Real.exp (-cut) := by
  exact Real.exp_le_exp.mpr (by linarith)

theorem threeProducts (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*x*y*z ≤ x^3+y^3+z^3 := by
  have pos : 0 ≤ (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) := by positivity
  linarith

theorem oneEarly (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*x*y*z ≤ 16/9*x^3+3/4*(y^3+z^3) := by
  have h := threeProducts (4/3*x) y z (by positivity) hy hz
  linarith

theorem twoEarly (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3*x*y*z ≤ 2*(x^3+y^3)+1/4*z^3 := by
  have h := threeProducts (2*x) (2*y) z (by positivity) (by positivity) hz
  linarith

theorem mixtureFactors : (5:ℝ)/3 ≤ 199/108 ∧
    ((16:ℝ)/9+5*3/4)/3 = 199/108 ∧ ((4:ℝ)+5/4)/3 ≤ 199/108 ∧
    (1:ℝ) ≤ 199/108 := by norm_num

theorem residualSplit (cost limit : ℝ) : cost ≤ limit + max 0 (cost-limit) := by
  linarith [le_max_right (0 : ℝ) (cost-limit)]

theorem residualMeans (a b u v : ℝ) :
    |(a+u)*(b+v)| ≤ a^2+b^2+(u^2+v^2) := by
  have first := covarianceCost 0 0 (a+u) (b+v) (by simp)
  simp only [zero_sub, abs_neg, zero_add] at first
  exact first.trans (by nlinarith [sq_nonneg (a-u), sq_nonneg (b-v)])

theorem residualCap (cost main rest cap : ℝ) (h : cost ≤ main+rest)
    (bound : cost ≤ cap) (pos : 0 ≤ main) : cost ≤ main + min cap rest := by
  rcases le_total cap rest with le | le
  · rw [min_eq_left le]
    linarith
  · rw [min_eq_right le]
    exact h

theorem hybridWeight (x y : ℝ) (h : x ≤ 152207/10^12) (hd : y ≤ 13/2*x) :
    y ≤ 1/10^6 := by linarith

theorem hybridBudget (eligible residual middle missing : ℝ)
    (main : eligible ≤ 1/10^6) (bad : residual ≤ 2/10^7) (aux : middle ≤ 0)
    (outside : missing ≤ 4/10^4) :
    missing+200/199*(358/10^5+17900/11063*(eligible+residual+middle)) <
      4/1000 := by linarith

theorem pricedAverage [Fintype I] [DecidableEq I] (z : I → I → ℝ) (c : ℝ)
    (nonneg : 0 ≤ c) (cost : ∀ i j, i ≠ j → z i j ≤ c) :
    ∑ i, ∑ j, (if i = j then 0 else z i j) ≤ (Fintype.card I:ℝ)^2*c := by
  classical
  have h : ∀ i j, (if i = j then 0 else z i j) ≤ c := by
    intro i j
    split
    · exact nonneg
    · exact cost i j (by assumption)
  simpa [sq, mul_assoc] using sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => h i j

theorem parityCharge : ((2:ℝ)^48/2^98) = (1/2^25)^2 := by norm_num

end AkitaFourRows
