import Strips

noncomputable section

namespace PuncturedEnergy

open Finset Real

def series (n : ℕ) (x : ℝ) := ∑ i ∈ range (n+1), x^i / (i.factorial : ℝ)

def envelope (n : ℕ) (a x : ℝ) :=
  series (n+1) x + a * (x^(n+1) / ((n+1).factorial : ℝ))

theorem step (n : ℕ) (x : ℝ) :
    series (n+1) x = series n x + x^(n+1) / ((n+1).factorial : ℝ) := by
  simp only [series, sum_range_succ]

theorem termDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => t^(n+1) / ((n+1).factorial : ℝ)) (x^n / (n.factorial : ℝ)) x := by
  convert (hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  field_simp

theorem seriesDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (series (n+1)) (series n x) x := by
  induction n with
  | zero =>
    have one : series 0 = fun _ => (1 : ℝ) := by ext; simp [series]
    rw [show series (0+1) = _ from funext (step 0), one]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    exact (hasDerivAt_id' x).const_add 1
  | succ n ih =>
    rw [show series (n+1+1) = _ from funext (step (n+1)), step n x]
    exact ih.add (termDeriv (n+1) x)

def ratio (n : ℕ) (a x : ℝ) := envelope n a x * exp (-x)

def slope (n : ℕ) (a x : ℝ) :=
  x^n * (a * (n+1) - (a+1)*x) / ((n+1).factorial : ℝ) * exp (-x)

theorem ratioDeriv (n : ℕ) (a x : ℝ) :
    HasDerivAt (ratio n a) (slope n a x) x := by
  have h := ((seriesDeriv n x).add ((termDeriv n x).const_mul a)).mul
    ((hasDerivAt_id' x).neg.exp)
  change HasDerivAt (ratio n a) _ x at h
  convert h using 1
  simp only [slope, Pi.add_apply, Pi.neg_apply, step n x, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ]
  have fn : (n.factorial : ℝ) ≠ 0 := by positivity
  have np : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem ratioZero (n : ℕ) (a : ℝ) : ratio n a 0 = 1 := by
  have first : series (n+1) 0 = 1 := by
    unfold series
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j _ ne
      simp [zero_pow ne]
  simp [ratio,envelope,first]

theorem dominates (n : ℕ) (odd : Odd n) (a R x : ℝ) (ha : 0 ≤ a)
    (endpt : exp R ≤ envelope n a R) (hx : x ≤ R) :
    exp x ≤ envelope n a x := by
  have cont : Continuous (ratio n a) :=
    continuous_iff_continuousAt.mpr fun y => (ratioDeriv n a y).continuousAt
  have der {D : Set ℝ} (y : ℝ) (_ : y ∈ interior D) :
      HasDerivWithinAt (ratio n a) (slope n a y) (interior D) y :=
    (ratioDeriv n a y).hasDerivWithinAt
  have ratio_ge : 1 ≤ ratio n a x := by
    by_cases neg : x ≤ 0
    · have h : AntitoneOn (ratio n a) (Set.Iic 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) cont.continuousOn der ?_
        intro y hy
        have yy : y ≤ 0 := interior_subset hy
        have m := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+1 by linarith) yy
        have pos : 0 ≤ a * (n+1) - (a+1)*y :=
          sub_nonneg.mpr (m.trans (by positivity))
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (odd.pow_nonpos yy) pos) (by positivity)) (exp_pos _).le
      rw [← ratioZero n a]
      exact h (show x ∈ Set.Iic (0 : ℝ) from neg) Set.self_mem_Iic neg
    have pos : 0 ≤ x := le_of_not_ge neg
    by_cases before : (a+1)*x ≤ a * (n+1)
    · have h : MonotoneOn (ratio n a) (Set.Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn der ?_
        intro y hy
        obtain ⟨lo,hi⟩ := (show y ∈ Set.Icc 0 x from interior_subset hy)
        have yn : 0 ≤ y := lo
        have m := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hi
          (show 0 ≤ a+1 by linarith)).trans before)
        unfold slope
        positivity
      rw [← ratioZero n a]
      exact h ⟨le_rfl,pos⟩ ⟨pos,le_rfl⟩ pos
    have h : AntitoneOn (ratio n a) (Set.Icc x R) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont.continuousOn der ?_
      intro y hy
      have yy : x ≤ y := (show y ∈ Set.Icc x R from interior_subset hy).1
      have yn := pos.trans yy
      have m := sub_nonpos.mpr ((le_of_not_ge before).trans
        (mul_le_mul_of_nonneg_left yy (show 0 ≤ a+1 by linarith)))
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg yn n) m) (by positivity)) (exp_pos _).le
    apply le_trans _ (h ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx)
    rwa [ratio, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)]
  rwa [ratio, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)] at ratio_ge

theorem seriesNonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ series n x :=
  sum_nonneg fun _ _ => by positivity

theorem atRadius : exp 72 ≤ envelope 47 2048 72 := by
  have h : exp 72 ≤ (2.7183 : ℝ)^72 := by
    rw [← show (↑(72 : ℕ) : ℝ) * 1 = 72 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans (by norm_num)) _
  exact h.trans (le_add_of_nonneg_of_le (seriesNonneg _ _ (by norm_num))
    (by norm_num [Nat.factorial]))

theorem rowBound (x : ℝ) (hx : x ≤ 72) : exp x ≤ envelope 47 2048 x :=
  dominates 47 (by decide) 2048 72 x (by norm_num) atRadius hx

theorem rowNonneg (x : ℝ) : 0 ≤ envelope 47 2048 x := by
  by_cases h : x ≤ 72
  · exact (exp_pos x).le.trans (rowBound x h)
  have hx : 0 ≤ x := by linarith
  exact add_nonneg (seriesNonneg _ x hx) (by positivity)

def threshold : ℝ := 6 * 10^56

theorem scale : threshold ≤ (exp 1)^131 := by
  calc
    _ ≤ (22000:ℝ)^13 * 2.7 := by norm_num [threshold]
    _ ≤ (2.7182:ℝ)^131 := by
      rw [show 131 = 10*13+1 by decide, pow_succ (2.7182:ℝ) (10*13), pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num : (22000:ℝ) ≤ 2.7182^10) _)
        (by norm_num) (by norm_num) (by positivity)
    _ ≤ (exp 1)^131 := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) _

theorem productBound (x : Fin 10 → ℝ) (small : ∀ i, x i ≤ 72)
    (large : 131 ≤ ∑ i, x i) :
    threshold ≤ ∏ i, envelope 47 2048 (x i) := by
  calc
    _ ≤ (exp 1)^131 := scale
    _ = exp 131 := by rw [← exp_nat_mul]; norm_num
    _ ≤ exp (∑ i, x i) := exp_le_exp.mpr large
    _ = ∏ i, exp (x i) := exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => rowBound (x i) (small i))

theorem scalePos : 0 < threshold := by norm_num [threshold]

theorem escape (x : Fin 10 → ℝ) (high : 131 ≤ ∑ i, x i) :
    1 ≤ (∏ i, envelope 47 2048 (x i)) / threshold +
        ∑ i, x i ^ 48 / 72^48 := by
  have pos (i) : 0 ≤ x i ^ 48 / 72^48 :=
    div_nonneg (Even.pow_nonneg (by decide) _) (by norm_num)
  by_cases small : ∀ i, x i ≤ 72
  · exact le_add_of_le_of_nonneg ((one_le_div scalePos).mpr (productBound x small high))
      (sum_nonneg (fun i _ => pos i))
  push Not at small
  obtain ⟨i,hi⟩ := small
  have m : 1 ≤ x i ^ 48 / 72^48 :=
    (one_le_div (by norm_num)).mpr (pow_le_pow_left₀ (by norm_num) hi.le _)
  exact le_add_of_nonneg_of_le (div_nonneg (prod_nonneg fun _ _ => rowNonneg _) scalePos.le)
    (m.trans (single_le_sum (f := fun j => x j ^ 48 / 72^48)
      (fun j _ => pos j) (mem_univ i)))

theorem scaleThreshold (x : Fin 10 → ℝ) (high : 427000 < ∑ i, x i) :
    131 ≤ ∑ i, (207/65536) * (x i - 38528) := by
  rw [← mul_sum,sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

section Moments

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (X : I → J → Ω → ℝ) (D : (Ω → ℝ) →ₗ[ℝ] ℝ)

omit [Fintype I] [DecidableEq I] in
theorem rowExpansion (i : I) (x : Ω) (n : ℕ) :
    (∑ j, X i j x)^n = ∑ z : Fin n → J, ∏ k, X i (z k) x := by
  simpa using Fintype.prod_sum (κ := fun _ : Fin n => J) (fun _ j => X i j x)

theorem jointPower (n : I → ℕ)
    (agree : ∀ z : (i : I) → Fin (n i) → J,
      D (fun x => ∏ i, ∏ k, X i (z i k) x) = 0) :
    D (fun x => ∏ i, (∑ j, X i j x)^(n i)) = 0 := by
  have expand : (fun x => ∏ i, (∑ j, X i j x)^(n i)) =
      ∑ z : (i : I) → Fin (n i) → J, (fun x => ∏ i, ∏ k, X i (z i k) x) := by
    funext x
    rw [Finset.sum_apply]
    simp only [rowExpansion]
    exact Fintype.prod_sum (κ := fun i => Fin (n i) → J)
      (fun i z => ∏ k, X i (z k) x)
  rw [expand,map_sum]
  exact sum_eq_zero fun z _ => agree z

theorem polynomialTest (r : ℕ) (a : I → Fin (r+1) → ℝ)
    (agree : ∀ n : I → ℕ, (∀ i, n i ≤ r) → ∀ z : (i : I) → Fin (n i) → J,
      D (fun x => ∏ i, ∏ k, X i (z i k) x) = 0) :
    D (fun x => ∏ i, ∑ k : Fin (r+1), a i k * (∑ j, X i j x)^k.val) = 0 := by
  have expand : (fun x => ∏ i, ∑ k : Fin (r+1), a i k * (∑ j, X i j x)^k.val) =
      ∑ n : I → Fin (r+1), (∏ i, a i (n i)) •
        (fun x => ∏ i, (∑ j, X i j x)^(n i).val) := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Fintype.prod_sum, prod_mul_distrib]
  rw [expand,map_sum]
  refine sum_eq_zero fun n _ => ?_
  rw [map_smul, jointPower X D (fun i => (n i).val) (agree _ (fun i => Nat.le_of_lt_succ
    (n i).isLt)), smul_zero]

end Moments

def weights (k : Fin 49) : ℝ :=
  ((k.val.factorial : ℝ)⁻¹ + if k.val = 48 then 2048 / (Nat.factorial 48 : ℝ) else 0)

theorem envelopeExpansion (x : ℝ) :
    envelope 47 2048 x = ∑ k : Fin 49, weights k * x^k.val := by
  simp only [weights, add_mul, sum_add_distrib, ite_mul, zero_mul]
  have basic : series 48 x =
      ∑ k : Fin 49, (k.val.factorial : ℝ)⁻¹ * x^k.val := by
    unfold series
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun _ _ => by rw [div_eq_inv_mul]
  have extra : (∑ k : Fin 49, if k.val = 48 then 2048 / (Nat.factorial 48 : ℝ) * x^k.val
      else 0) = 2048 * (x^48 / (Nat.factorial 48 : ℝ)) := by
    rw [sum_eq_single_of_mem (⟨48,by decide⟩ : Fin 49) (mem_univ _)]
    · simp only [↓reduceIte]
      ring
    · intro k _ hk
      exact ite_eq_right fun eq => hk (Fin.ext eq)
  rw [extra,← basic]
  rfl

section Comparison

variable {J Ω : Type*} [Fintype J]
    (X : Fin 10 → J → Ω → ℝ) (A B : (Ω → ℝ) →ₗ[ℝ] ℝ)

def row (i : Fin 10) (x : Ω) := ∑ j, X i j x

def mainTest (x : Ω) := ∏ i, envelope 47 2048 (row X i x)

def tailTest (x : Ω) := ∑ i, row X i x ^ 48 / 72^48

def agreeOnProducts : Prop :=
  ∀ n : Fin 10 → ℕ, (∀ i, n i ≤ 48) → ∀ z : (i : Fin 10) → Fin (n i) → J,
      (A-B) (fun x => ∏ i, ∏ k, X i (z i k) x) = 0

theorem mainComparison (h : agreeOnProducts X A B) :
    A (mainTest X) = B (mainTest X) := by
  have test := polynomialTest X (A-B) 48 (fun _ => weights) h
  rw [← sub_eq_zero,← LinearMap.sub_apply]
  have eq : mainTest X = (fun x => ∏ i, ∑ k : Fin (48+1),
      weights k * (∑ j, X i j x)^k.val) := by
    funext x
    exact prod_congr rfl fun _ _ => envelopeExpansion _
  rw [eq]
  exact test

theorem tailComparison (h : agreeOnProducts X A B) :
    A (tailTest X) = B (tailTest X) := by
  have test (i : Fin 10) : (A-B) (fun x => row X i x ^ 48) = 0 := by
    let n (j : Fin 10) : ℕ := if j = i then 48 else 0
    have eq : (fun x => ∏ j, (∑ u, X j u x)^n j) = fun x => row X i x ^ 48 := by
      funext x
      rw [prod_eq_single_of_mem i (mem_univ i)]
      · simp [row,n]
      · intro j _ hji
        simp [n,hji]
    rw [← eq]
    exact jointPower X (A-B) n (h n (by intro j; unfold n; split <;> decide))
  have eq : tailTest X =
      (72^48 : ℝ)⁻¹ • ∑ i, (fun x => row X i x ^ 48) := by
    funext x
    rw [tailTest, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [div_eq_inv_mul]
  rw [← sub_eq_zero,← LinearMap.sub_apply,eq,map_smul,map_sum]
  simp only [test, sum_const_zero,smul_zero]

def productCap : ℝ := (1001/1000)*631^10

def escapeCap : ℝ := (1001/1000)/2^104

def riskCap : ℝ := 1/2^95

theorem capArithmetic : threshold⁻¹ * productCap + escapeCap < riskCap := by
  norm_num [productCap, escapeCap, riskCap, threshold]

set_option maxRecDepth 4096 in
theorem arithmetic (b t : ℝ) (hb : b ≤ productCap) (ht : t ≤ escapeCap) :
    threshold⁻¹ * b + t < riskCap := by
  have upper : threshold⁻¹ * b + t ≤ threshold⁻¹ * productCap + escapeCap :=
    add_le_add (mul_le_mul_of_nonneg_left hb (inv_pos.mpr scalePos).le) ht
  exact upper.trans_lt capArithmetic

set_option maxRecDepth 4096 in
theorem certificate (h : agreeOnProducts X A B) (mono : Monotone A)
    (product : B (mainTest X) ≤ productCap)
    (single : B (tailTest X) ≤ escapeCap)
    (event : Ω → Prop) [DecidablePred event]
    (high : ∀ x, event x → 131 ≤ ∑ i, row X i x) :
    A (fun x => if event x then 1 else 0) < riskCap := by
  have upper : (fun x => if event x then (1 : ℝ) else 0) ≤
      (threshold : ℝ)⁻¹ • mainTest X + tailTest X := by
    intro x
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    change (if event x then (1 : ℝ) else 0) ≤ _
    split
    · rename_i hx
      exact escape (fun i => row X i x) (high x hx)
    · exact add_nonneg
        (div_nonneg (prod_nonneg fun _ _ => rowNonneg _) scalePos.le)
        (sum_nonneg fun _ _ => div_nonneg (Even.pow_nonneg (by decide) _) (by norm_num))
  refine (mono upper).trans_lt ?_
  rw [map_add,map_smul,smul_eq_mul,mainComparison X A B h,tailComparison X A B h]
  exact arithmetic (B (mainTest X)) (B (tailTest X)) product single

end Comparison

section Products

open Polynomial Module AkitaStrips

variable {K : Type*} [Field K]

theorem growth (U : Submodule K K[X]) [Module.Finite K U] (m d : ℕ)
    (nz : U ≠ ⊥)
    (wide : ∀ p : K[X], p ≠ 0 →
      ¬ ∀ x ∈ U, ∃ y, x = p*y ∧ natDegree y < d) :
    min (finrank K U + 2*m) (m+d+1) ≤ finrank K (times U m) := by
  rcases iterated U nz m with inc | ⟨p,hp,n,le,eq⟩
  · exact (min_le_left _ _).trans inc
  by_cases bound : m+d ≤ n
  · exact (min_le_right _ _).trans (by omega)
  exfalso
  apply wide p hp
  intro x hx
  have first := included U m hx
  have last := shifted U m hx
  rw [eq] at first last
  obtain ⟨y,rfl,_⟩ := multiple _ _ _ first
  obtain ⟨z,hz,hd⟩ := multiple _ _ _ last
  rw [mul_assoc] at hz
  have h := mul_left_cancel₀ hp hz
  have low : m ≤ n := by
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    have f := included U m hv
    have l := shifted U m hv
    rw [eq] at f l
    obtain ⟨u,hu,_⟩ := multiple _ _ _ f
    obtain ⟨w,hw,hw'⟩ := multiple _ _ _ l
    have un : u ≠ 0 := fun e => hv0 (by rw [hu,e,mul_zero])
    rw [hu,mul_assoc] at hw
    rw [← mul_left_cancel₀ hp hw, natDegree_mul_X_pow _ un] at hw'
    omega
  refine ⟨y,rfl,?_⟩
  by_cases yz : y = 0
  · rw [yz,natDegree_zero]
    omega
  rw [← h, natDegree_mul_X_pow _ yz] at hd
  omega

theorem rankSplit {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U] [FiniteDimensional K V]
    (p : V →ₗ[K] W) (q : LinearMap.ker p →ₗ[K] U) :
    finrank K (LinearMap.range p) + finrank K (LinearMap.range q) ≤ finrank K V := by
  rw [← LinearMap.finrank_range_add_finrank_ker p]
  exact Nat.add_le_add_left (LinearMap.finrank_range_le q) _

end Products

theorem shiftBudget (blocked : ℕ) (dim : 10 * blocked ≤ 265) :
    54 ≤ 80-blocked ∧ 9+246 ≤ 255 ∧ 9+182+64 ≤ 255 := by omega

theorem compressedRank (r s : ℕ) (sign : 34 ≤ r) (double : 48 ≤ s) :
    1457 ≤ 506 + min (r+2*255) (255+224+1) + min (s+2*246) (246+224+1) ∧
    1263 ≤ 440 + min (r+2*191) (191+224+1) + min (s+2*182) (182+224+1) := by omega

theorem fourChoices (t : ℤ) :
    ((Icc (-4 : ℤ) 3).filter fun x => -4 ≤ 2*x+t ∧ 2*x+t ≤ 3).card ≤ 4 := by
  have sub : (Icc (-4 : ℤ) 3).filter (fun x => -4 ≤ 2*x+t ∧ 2*x+t ≤ 3) ⊆
      Icc ((-4-t+1)/2) ((3-t)/2) := by
    intro x hx
    rw [mem_filter,mem_Icc] at hx
    rw [mem_Icc]
    omega
  apply (card_le_card sub).trans
  rw [Int.card_Icc]
  omega

theorem adaptiveDigit (c t u : ℤ) (hc : c = 0 ∨ c = 1) :
    ((Icc (-4 : ℤ) 3).filter fun x =>
      -4 ≤ 2*x+(if x<c-3 then t else u) ∧ 2*x+(if x<c-3 then t else u) ≤ 3).card ≤ 6 := by
  let A := (Icc (-4 : ℤ) 3).filter fun x => x < c-3
  let B := (Icc (-4 : ℤ) 3).filter fun x => -4 ≤ 2*x+u ∧ 2*x+u ≤ 3
  refine le_trans (card_le_card (t := A ∪ B) ?_) ((card_union_le A B).trans ?_)
  · intro x hx
    obtain ⟨h,hx'⟩ := mem_filter.mp hx
    apply mem_union.mpr
    by_cases low : x < c-3
    · exact Or.inl (mem_filter.mpr ⟨h,low⟩)
    · rw [ite_eq_right low] at hx'
      exact Or.inr (mem_filter.mpr ⟨h,hx'⟩)
  · have h : A.card = (c+1).toNat := AkitaStrips.signCounts c hc
    have g : B.card ≤ 4 := fourChoices u
    omega

theorem fixedPivots {I : Type*} [Fintype I] [DecidableEq I] (signs : I → Bool → ℕ)
    (choices : (I → Bool) → ℕ) (six : ∀ i, ∑ s, signs i s ≤ 6)
    (force : ∀ pattern, choices pattern ≤ ∏ i, signs i (pattern i)) :
    ∑ pattern, choices pattern ≤ 6 ^ Fintype.card I := by
  apply (sum_le_sum (s := univ) (fun p _ => force p)).trans
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) signs]
  apply le_trans (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => six i))
  simp

theorem stopCost {Ω : Type*} [DecidableEq Ω] (hit : Finset Ω) (byDegree : Fin 10 → Finset Ω)
    (covered : ∀ x ∈ hit, ∃ i, x ∈ byDegree i)
    (n : ℕ) (count : ∀ i, (byDegree i).card ≤ n) :
    hit.card ≤ 10 * n := by
  have sub : hit ⊆ univ.biUnion byDegree := by
    intro x hx
    obtain ⟨i,he⟩ := covered x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) fun i _ => count i

theorem reducedPrice (x : ℝ) :
    max 0 (1+16*x) ≤ (8/5) * exp (10*x - 3/8) := by
  have e := add_one_le_exp (10*x-3/8)
  exact max_le (by positivity) (by linarith)

theorem blockPrice {ι : Type*} [Fintype ι] (bill a : ι → ℝ) (fee w : ℝ) (hw : 0 ≤ w)
    (above : ∀ i, exp (bill i / 200000000) ≤ a i) :
    min 1 (w * max 0 (1+16*((∑ i, bill i)-fee)/2000000000)) ≤
      w*(8/5)*exp (-(3/8+fee/200000000))*(∏ i, a i) := by
  apply (min_le_right _ _).trans
  rw [show 16*((∑ i, bill i)-fee)/2000000000 =
    16*(((∑ i, bill i)-fee)/2000000000) by ring]
  apply (mul_le_mul_of_nonneg_left (reducedPrice _) hw).trans
  have eq : 10*(((∑ i, bill i)-fee)/2000000000)-3/8 =
      -(3/8+fee/200000000) + ∑ i, bill i/200000000 := by
    rw [← sum_div]
    ring
  rw [eq,exp_add,exp_sum,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => above i)) (by positivity)

theorem cellEscape (d : ℝ) (cutoff : 2351 ≤ d) : 1 ≤ (d / 2351)^32 :=
  one_le_pow₀ ((one_le_div (by norm_num)).mpr cutoff)

theorem cellDegree (n : Fin 8 → ℕ) (h : ∀ i, n i ≤ 6) : ∑ i, n i ≤ 48 := by
  have b := sum_le_sum (s := univ) fun i _ => h i
  simpa using b

end PuncturedEnergy
