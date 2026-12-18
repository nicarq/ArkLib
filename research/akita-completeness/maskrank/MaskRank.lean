import Mathlib

open Finset

namespace AkitaMaskRank

section Sums

variable {G : Type*} [Fintype G] [AddCommGroup G]

def convolution (f g : G → ℝ) (z : G) : ℝ := ∑ x, f x * g (z - x)

def difference (f : G → ℝ) (z : G) : ℝ := ∑ x, f x * f (x - z)

theorem differenceZero (f : G → ℝ) : difference f 0 = ∑ x, f x ^ 2 := by
  simp [difference, sq]

theorem differenceTransport (f : G → ℝ) (e : G ≃+ G) :
    difference (fun x => f (e x)) = fun z => difference f (e z) := by
  funext z
  apply Fintype.sum_equiv e
  intro x
  simp [map_sub]

theorem convolutionPeak (f g : G → ℝ) (z : G) :
    2 * convolution f g z ≤ difference f 0 + difference g 0 := by
  have reindex : (∑ x, g (z-x)^2) = ∑ x, g x ^ 2 := by
    apply Fintype.sum_equiv (Equiv.subLeft z)
    intro x
    rfl
  rw [differenceZero, differenceZero, ← reindex, ← sum_add_distrib, convolution, mul_sum]
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - g (z-x))]

theorem differenceConvolution (f g : G → ℝ) :
    difference (convolution f g) = convolution (difference f) (difference g) := by
  funext z
  simp only [difference, convolution, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  have swap (x : G) : (∑ t, ∑ y, f y * g (t-y) * (f x * g (t-z-x))) =
      ∑ y, ∑ u, f y * g u * (f x * g (u+y-z-x)) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    apply Fintype.sum_equiv (Equiv.subRight y)
    intro t
    change _ = f y * g (t-y) * (f x * g (t-y+y-z-x))
    rw [sub_add_cancel]
  simp_rw [swap]
  rw [sum_comm]
  conv_lhs => enter [2, y]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  apply Fintype.sum_equiv (Equiv.subLeft y)
  intro x
  change _ = f y * f (y-(y-x)) * (g u * g (u-(z-(y-x))))
  rw [show y-(y-x) = x by abel, show u-(z-(y-x)) = u+y-z-x by abel]
  ring

inductive Mix (μ : G → ℝ) : ℕ → (G → ℝ) → Prop where
  | leaf (e : G ≃+ G) : Mix μ 0 (fun x => μ (e x))
  | node {n : ℕ} {f g : G → ℝ} (u : Mix μ n f) (v : Mix μ n g) :
      Mix μ (n+1) (convolution f g)

theorem differenceMix {μ f : G → ℝ} {n : ℕ} (h : Mix μ n f) :
    Mix (difference μ) n (difference f) := by
  induction h with
  | leaf e => rw [differenceTransport]; exact Mix.leaf e
  | node _ _ a b => rw [differenceConvolution]; exact Mix.node a b

def iterateDifference (f : G → ℝ) (n : ℕ) := (difference^[n]) f

theorem mixPeak {n : ℕ} {μ f : G → ℝ} (h : Mix μ n f) (z : G) (hz : n = 0 → z = 0) :
    f z ≤ iterateDifference μ n 0 := by
  induction n generalizing μ f z with
  | zero =>
    cases h with
    | leaf e => simp [hz rfl, iterateDifference]
  | succ n ih =>
    cases h with
    | @node _ f g u v =>
      have hf := ih (differenceMix u) 0 (fun _ => rfl)
      have hg := ih (differenceMix v) 0 (fun _ => rfl)
      have step : iterateDifference μ (n+1) = iterateDifference (difference μ) n :=
        Function.iterate_succ_apply difference n μ
      rw [step]
      linarith [convolutionPeak f g z]

theorem distributionSelf (f : G → ℝ) (z : G) :
    difference f (-z) = difference f z := by
  apply Fintype.sum_equiv (Equiv.addRight z)
  intro x
  simp [sub_neg_eq_add, mul_comm]

theorem distributionDouble (f : G → ℝ) (n : ℕ) :
    iterateDifference f (n+2) =
    convolution (iterateDifference f (n+1)) (iterateDifference f (n+1)) := by
  have step (j : ℕ) : iterateDifference f (j+1) = difference (iterateDifference f j) :=
    Function.iterate_succ_apply' difference j f
  rw [step (n+1),step n]
  funext z
  apply sum_congr rfl
  intro x _
  rw [← neg_sub z x, distributionSelf]

end Sums

theorem badFraction {W : Type*} [Fintype W] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (s : Finset W) (b : ℝ) (mem : ∀ w ∈ s, b ≤ p w) :
    (s.card : ℝ)*b ≤ ∑ w, p w := by
  calc
    _ = ∑ _w ∈ s, b := by simp
    _ ≤ ∑ w ∈ s, p w := sum_le_sum mem
    _ ≤ ∑ w, p w := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun w _ _ => hp w)

theorem lane (i j : ℕ) : ((i+32*j)%2048)%32 = i%32 := by omega

theorem previousRow (c x r j : ℕ) (lo : 256*r ≤ 30*(c/5)) (lt : x < r) (hj : j < 256) :
    (256*x+j)/30 < c/5 := by omega

theorem topDigit (x u y : ℤ) (lo : -2147483598 ≤ x) (hi : x ≤ 2147483598)
    (hl : -64*(1+128+128^2+128^3) ≤ u) (hh : u ≤ 63*(1+128+128^2+128^3))
    (h : x = u + 128^4*y) : -8 ≤ y ∧ y ≤ 8 := by
  norm_num at hl hh h
  omega

theorem tailPivots (n t : ℕ) (hn : n ≤ 920) (ht : n+t ≤ 1023) :
    128^n * (17:ℕ)^t ≤ 128^920 * 17^103 := by
  have a := Nat.pow_le_pow_left (show 17 ≤ 128 by decide) (920-n)
  calc
    _ ≤ 128^n * 17^(920-n+103) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 128^n * 17^(920-n) * 17^103 := by rw [pow_add, mul_assoc]
    _ ≤ 128^n * 128^(920-n) * 17^103 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]

set_option exponentiation.threshold 1024 in
theorem tailCost : 2^498 * 128^920 * 17^103 < (4294967197:ℕ)^230 := by norm_num

theorem fixedCost : (2:ℕ)^45 * 480 * 2 ≤ 2^(25*64-1500) := by norm_num

set_option exponentiation.threshold 131200 in
theorem simultaneousCost :
    (2:ℕ)^131072 * 480 * 2 < 2^(149*2048-174010) := by
  rw [mul_assoc]
  calc
    _ < 2^131072 * 2^10 := Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    _ = 2^(131072+10) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (n := 2) (by decide) (show 131072+10 ≤ 149*2048-174010 by decide)

section MaskMeasurements

variable {ι κ : Type*} (A : (ι → ℤ) →+ (κ → ℤ))

def detectsParity : Prop :=
  ∀ x, (∃ y, A x = (2 : ℤ) • y) → ∃ z, x = (2 : ℤ) • z

theorem liftParity (h : detectsParity A) (n : ℕ) (x : ι → ℤ) (y : κ → ℤ)
    (measured : A x = (2 : ℤ)^n • y) : ∃ z, x = (2 : ℤ)^n • z := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    rw [pow_succ', mul_smul] at measured
    obtain ⟨w, rfl⟩ := h x ⟨_, measured⟩
    rw [map_zsmul] at measured
    have smaller : A w = (2 : ℤ)^n • y := by
      funext i
      have hi := congrFun measured i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      omega
    obtain ⟨z, hz⟩ := ih w smaller
    exact ⟨z, by rw [hz, pow_succ', mul_smul]⟩

theorem masksDetermined (h : detectsParity A) (x z : ι → ℤ)
    (hx : ∀ i, -2 ≤ x i ∧ x i ≤ 2) (hz : ∀ i, -2 ≤ z i ∧ z i ≤ 2)
    (measured : ∃ y, A x - A z = (8 : ℤ) • y) : x = z := by
  obtain ⟨y,hxy⟩ := measured
  rw [← map_sub] at hxy
  obtain ⟨w, hw⟩ := liftParity A h 3 (x-z) y hxy
  funext i
  have hi := congrFun hw i
  norm_num [Pi.smul_apply] at hi
  have := hx i
  have := hz i
  omega

theorem countSummaries {M T : Type*} (bad : Finset M) (summaries : Finset T) (f : M → T)
    (covers : ∀ x ∈ bad, f x ∈ summaries) (unique : Set.InjOn f bad) :
    bad.card ≤ summaries.card :=
  Finset.card_le_card_of_injOn f covers unique

theorem affineCost : (2:ℕ)^53 * 240 * (21 * 25)^64 < (2^128)^5 := by norm_num

end MaskMeasurements

theorem summaryWidth (a b c d e : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) (hc : -2 ≤ c ∧ c ≤ 2)
    (hd : -2 ≤ d ∧ d ≤ 2) (he : -2 ≤ e ∧ e ≤ 2) :
    let x := a+b+c+d+e
    let y := -2*a-b+d+2*e
    |x| ≤ 10 ∧ |y| ≤ min 12 (min (14-|x|) (20-2*|x|)) := by
  dsimp only
  simp only [abs_le]
  rcases le_total 0 (a+b+c+d+e) with p | p
  · rw [abs_of_nonneg p]
    omega
  · rw [abs_of_nonpos p]
    omega

theorem summaryCount :
    ∑ x ∈ Icc (-10 : ℤ) 10, (2 * min 12 (min (14-|x|) (20-2*|x|)) + 1) = 341 := by
  decide +kernel

theorem summaryCost : (2:ℕ)^93 * 240 * 341^64 < (2^128)^5 := by norm_num

section Exceptions

variable {W M : Type*} [Fintype W] [Fintype M] [Nonempty M] [DecidableEq W]

theorem acrossMasks (bad : M → Finset W) (s : Finset W) (t B cost : ℕ)
    (perMask : ∀ m, (bad m).card * cost ≤ Fintype.card W * 960)
    (frequent : ∀ w ∈ s, Fintype.card M ≤ t * #{m | w ∈ bad m})
    (budget : t * 960 * B ≤ cost) (hc : 0 < cost) :
    s.card * B ≤ Fintype.card W := by
  have incidence : (∑ w, #{m | w ∈ bad m}) = ∑ m, (bad m).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  have trips : s.card * Fintype.card M ≤ t * ∑ m, (bad m).card := by
    rw [← incidence, mul_sum]
    calc
      _ = ∑ _w ∈ s, Fintype.card M := by simp
      _ ≤ _ := (sum_le_sum frequent).trans (sum_le_univ_sum_of_nonneg (by intros; omega))
  have mass : (∑ m, (bad m).card) * cost ≤ Fintype.card M * (Fintype.card W * 960) := by
    rw [sum_mul]
    simpa using sum_le_sum (s := univ) (fun i _ => perMask i)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Fintype.card_pos (α := M)) hc)
  calc
    _ = (s.card * Fintype.card M) * (B * cost) := by ring
    _ ≤ (t * ∑ m, (bad m).card) * (B * cost) := Nat.mul_le_mul_right _ trips
    _ = ((∑ m, (bad m).card) * cost) * (t * B) := by ring
    _ ≤ (Fintype.card M * (Fintype.card W * 960)) * (t * B) := Nat.mul_le_mul_right _ mass
    _ = Fintype.card W * (Fintype.card M * (t * 960 * B)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ budget)

theorem anyMask (bad : M → Finset W) (B cost : ℕ)
    (perMask : ∀ m, (bad m).card * cost ≤ Fintype.card W * 960)
    (budget : Fintype.card M * 960 * B ≤ cost) (hc : 0 < cost) :
    (univ.biUnion bad).card * B ≤ Fintype.card W := by
  refine acrossMasks bad _ _ _ _ perMask ?_ budget hc
  intro w hw
  obtain ⟨m,hm,h⟩ := mem_biUnion.mp hw
  have hit : 0 < #{i | w ∈ bad i} := card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,h⟩⟩
  exact Nat.le_mul_of_pos_right _ hit

end Exceptions

end AkitaMaskRank
