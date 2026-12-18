import Mathlib

open Finset

namespace AkitaHistoryMass

section Averaging

variable {I J : Type*} [Fintype I] [Fintype J]

theorem weightedSquare (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i)^2 ≤ (∑ i, w i) * ∑ i, w i * (x i)^2 := by
  let f (i : I) := Real.sqrt (w i)
  have sqw : ∀ i, f i ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have h := sum_mul_sq_le_sq_mul_sq univ f (fun i => f i * x i)
  simp_rw [← mul_assoc, ← sq, mul_pow, sqw] at h
  exact h

theorem collisionGap (p : J → ℝ) (u : ℝ) (hp : ∑ j, p j = 1)
    (hu : Fintype.card J * u = 1) :
    (∑ j, |p j - u|)^2 ≤ Fintype.card J * ((∑ j, (p j)^2) - u) := by
  have h := weightedSquare (fun _ : J => (1 : ℝ)) (fun j => |p j-u|) (by simp)
  simp only [one_mul, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have he : (∑ j, (p j-u)^2) = (∑ j, (p j)^2) - u := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hp,
      sum_const, card_univ, nsmul_eq_mul]
    nlinarith only [congrArg (fun z : ℝ => z*u) hu]
  rwa [he] at h

theorem affineCollision (c u b : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (h : c ≤ b + (1-b)*u) : c-u ≤ b := by nlinarith

theorem adaptiveSquare (w : I → ℝ) (v : I → J → ℝ) (d : I → ℝ) (b : J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (choice : ∀ i, d i = 0 ∨ ∃ j, |d i| ≤ |v i j|)
    (err : ∀ j, ∑ i, w i * (v i j)^2 ≤ b j) :
    (∑ i, w i * |d i|)^2 ≤ ∑ j, b j := by
  have h := weightedSquare w (fun i => |d i|) hw
  simp only [total, one_mul, sq_abs] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ i, w i * ∑ j, v i j ^ 2 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rcases choice i with he | ⟨j, hj⟩
      · rw [he, zero_pow (by decide : 2 ≠ 0)]
        exact sum_nonneg (fun k _ => sq_nonneg _)
      · have h₂ := pow_le_pow_left₀ (abs_nonneg _) hj 2
        simp only [sq_abs] at h₂
        exact h₂.trans (single_le_sum (f := fun k => (v i k)^2)
          (fun k _ => sq_nonneg _) (mem_univ j))
    _ ≤ _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_le_sum (fun j _ => err j)

theorem shiftedDistance (x : J → ℝ) (p : Equiv.Perm J) (u : ℝ) :
    (∑ j, |x (p j)-u|) = ∑ j, |x j-u| :=
  Equiv.sum_comp p (fun j => |x j-u|)

theorem boundedProjection (p f : J → ℝ) (u : ℝ)
    (h : ∀ j, |f j| ≤ 1) :
    |(∑ j, p j*f j) - ∑ j, u*f j| ≤ ∑ j, |p j-u| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h j)

theorem indexAverage (w : I → ℝ) (x y : I → ℝ) (e : ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (h : ∀ i, x i ≤ y i + e) :
    (∑ i, w i * x i) ≤ (∑ i, w i * y i) + e := by
  calc
    _ ≤ ∑ i, w i * (y i+e) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul]

theorem evenTail (w f : I → ℝ) (k : ℕ) (hk : Even k) (g : ℝ) (hg : 0 ≤ g)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, if g ≤ f i then w i else 0) * g^k ≤ ∑ i, w i * (f i)^k := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  split
  next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h k) (hw i)
  next => rw [zero_mul]; exact mul_nonneg (hw i) (hk.pow_nonneg _)

theorem linearBudget (c x : I → ℝ) (a b g : ℝ)
    (hc : ∀ i, g * c i ≤ x i + b) (hx : ∑ i, x i ≤ a) :
    g * ∑ i, c i ≤ a + Fintype.card I * b := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => hc i).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact add_le_add_left hx _

theorem adaptiveHash {L : Type*} [Fintype L]
    (w : I → ℝ) (d : I → ℝ) (p : I → J → L → ℝ) (b : J → ℝ) (u : ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (mass : ∀ i j, ∑ l, p i j l = 1) (uniform : Fintype.card L * u = 1)
    (choose : ∀ i, d i = 0 ∨ ∃ j, |d i| ≤ ∑ l, |p i j l - u|)
    (coll : ∀ j, (∑ i, w i * ∑ l, (p i j l)^2) ≤ u + b j) :
    (∑ i, w i * |d i|)^2 ≤ Fintype.card L * ∑ j, b j := by
  let v (i : I) (j : J) := ∑ l, |p i j l-u|
  rw [mul_sum]
  refine adaptiveSquare w v d _ hw total ?_ ?_
  · intro i
    rcases choose i with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, hj.trans (le_abs_self _)⟩
  · intro j
    calc
      _ ≤ ∑ i, w i * (Fintype.card L * ((∑ l, (p i j l)^2) - u)) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (collisionGap _ u (mass i j) uniform) (hw i)
      _ = Fintype.card L * ((∑ i, w i * ∑ l, (p i j l)^2) - u) := by
        simp_rw [mul_left_comm (w _) (Fintype.card L : ℝ), ← mul_sum]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [coll j]) (by positivity)

theorem squaredBias (w x : I → ℝ) (h : ∀ i, 0 ≤ w i) (b : ℝ)
    (total : ∑ i, w i = 1) (bound : ∀ i, (x i)^2 ≤ b) :
    (∑ i, w i * x i)^2 ≤ b := by
  have hh := weightedSquare w x h
  rw [total, one_mul] at hh
  apply hh.trans
  calc
    _ ≤ ∑ i, w i*b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (h i)
    _ = b := by rw [← sum_mul, total, one_mul]

theorem selectedIntegral (w q x : I → ℝ) (n : ℕ) (k : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (bound : ∀ i, (∑ j ∈ range n, q i^j) * x i ≤ k*x i) :
    ∑ i, w i * ((∑ j ∈ range n, q i^j) * x i) ≤ k*∑ i, w i*x i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (bound i) (hw i)

end Averaging

theorem pivotCost (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    17388 + 3594*(r+s) ≤ 32*64*(2*(r+s)+4*(max 1 (r-1)+max 1 (s-1))) := by omega

theorem centeredBound (t top z : ℝ) (join : t = z + 8*224*513 + top)
    (ht : top ≤ 8*224*4) : t ≤ 926464 + z := by linarith

theorem sixParts (e c r : ℝ) (m : ℕ) (s : ℝ) :
    ((6-m:ℝ)*r + 6*(e+m*c-r)) + (m*r + 6*(s-m*c)) = 6*(e+s) := by ring

theorem payAtOnce (p r charge : ℝ) (hp : 6*p ≤ r + charge)
    (hr : r ≤ 2064 * 807068878) (hc : charge ≤ 1344769835808) :
    p ≤ 501760000000 := by linarith

theorem passFloor (p : ℝ) (h : p*512000000000 ≤ 501760000000) :
    1/50 ≤ 1-p := by linarith

theorem trialCount (p : ℝ) (n : ℕ) :
    (∑ i ∈ range n, p^i)*(1-p) = 1-p^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

theorem selectedLoss (q x k : ℝ) (n : ℕ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hk : 0 ≤ k) (floor : 1 ≤ k*(1-q)) :
    (∑ i ∈ range n, q^i) * x ≤ k*x := by
  apply mul_le_mul_of_nonneg_right _ hx
  have h := mul_le_mul_of_nonneg_left floor (show 0 ≤ ∑ i ∈ range n, q^i by positivity)
  rw [← mul_assoc, mul_comm _ k, mul_assoc, trialCount] at h
  nlinarith [mul_nonneg hk (pow_nonneg hq n)]

theorem remainder (total image other : ℕ) (h : total = image + other)
    (hi : image ≤ 1030000) (bad : 25033103 < total) :
    24003103 < other := by omega

theorem sixPointJensen (f : ℝ → ℝ) (h : ConvexOn ℝ Set.univ f)
    (v : Fin 6 → ℝ) (z : ℝ) (centering : ∑ i, v i = 6*z) :
    6*f z ≤ ∑ i, f (v i) := by
  have hh := h.map_sum_le (t := univ) (w := fun _ : Fin 6 => (1:ℝ)/6) (p := v)
    (by intros; norm_num) (by norm_num) (by simp)
  simp only [smul_eq_mul, ← mul_sum, centering] at hh
  rw [show (1:ℝ)/6*(6*z) = z by ring] at hh
  linarith

theorem unionBudget :
    (1:ℝ)/2^91 + 1/2^48 + 1/2^42 + 1/2^45 + 1/2^49 + 1/2^40 + 1/2^33 +
      1/2^119 + 1/2^64 < 1/2^32 := by norm_num

theorem exteriorFloor (cost exterior hidden limit scale p : ℝ)
    (s : 0 < scale) (a : 6 * scale * cost ≤ exterior + hidden)
    (b : hidden ≤ limit) (c : exterior + limit ≤ 6 * scale * (1-p)) :
    p ≤ 1 - cost := by
  have h : 6 * scale * cost ≤ 6 * scale * (1-p) := by linarith
  have := le_of_mul_le_mul_left h (by positivity : 0 < 6 * scale)
  linarith

theorem tieredLoss {I : Type*} [Fintype I] (w q x k : I → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i) (hx : ∀ i, 0 ≤ x i)
    (hk : ∀ i, 0 ≤ k i) (floor : ∀ i, 1 ≤ k i * (1-q i)) :
    ∑ i, w i * ((∑ j ∈ range n, q i ^ j) * x i) ≤ ∑ i, w i * (k i * x i) := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (selectedLoss _ _ _ n (hq i) (hx i) (hk i) (floor i)) (hw i)

theorem overall (outside raw exceptional loss : ℝ)
    (a : outside ≤ 4/1000) (b : raw ≤ 1/10000)
    (c : exceptional ≤ 1/2^32)
    (charge : loss ≤ outside + exceptional + 50*raw + 646/1000000) :
    loss < 9647/1000000 := by linarith

end AkitaHistoryMass
