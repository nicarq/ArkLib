import Mathlib

open Finset

namespace AkitaLowRankCost

def distance (x : ℕ) : ℤ := ((↑((x+4)%8) : ℤ) - 4)^2

def coordinate (x i : ℕ) : ℤ :=
  (if x%8 = i then 1 else 0) - (if x%8 = i+4 then 1 else 0)

theorem contrast : ∀ x : Fin 8, 4*distance x + 2*distance (2*x.val) +
    4*distance (3*x.val) + distance (4*x.val) = 64*(1-coordinate x 0) := by decide

theorem residueProduct : ∀ x y : Fin 8,
    coordinate (x.val+8-y.val) 0 = ∑ i ∈ range 4, coordinate x i*coordinate y i := by
  decide

theorem pairProjection {I : Type*} [Fintype I] (a : I → ℝ) :
    ∑ i, ∑ j, a i*a j = (∑ i, a i)^2 := by
  simp only [← mul_sum, ← sum_mul, sq]

theorem projectionExcess (s x : ℝ) (h : x^2 ≤ s) :
    1-s ≤ 101/100+x/5 := by nlinarith [sq_nonneg (x+1/10)]

theorem averageDeletion {I : Type*} [Fintype I] (cost : I → ℝ)
    (value : ℝ) (h : ∀ i, value ≤ cost i) :
    (Fintype.card I:ℝ) * value ≤ ∑ i, cost i := by
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem necessaryActivity (m a : ℕ) (μ : Fin m → ℝ) (s : Fin m → ℝ)
    (more : m ≤ a) (gram : ∀ i, μ i^2 ≤ s i)
    (one : (900000000:ℝ) ≤ 256*30595*(64/11)*∑ i, (1-μ i))
    (two : (784000000:ℝ) ≤
      256*(245*(128^2/127)*(64/11)*(∑ i, (1-s i))-16*765*a)) : 19 ≤ m := by
  by_contra! small
  have line := sum_le_sum (s := univ) fun i _ => projectionExcess (s i) (μ i) (gram i)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sum_div] at line one two
  have h : (m:ℝ) ≤ 18 := by exact_mod_cast (show m ≤ 18 by omega)
  have g : (m:ℝ) ≤ a := by exact_mod_cast more
  linarith

theorem candidateExists (active : Finset (Fin 30)) (high : 19 ≤ active.card) :
    ∃ b ∈ active, 16 ≤ b.val ∧ b.val ≤ 28 ∧ b.val ≠ 23 := by
  let other := univ.filter fun b : Fin 30 => b.val < 16 ∨ b.val = 23 ∨ 28 < b.val
  have n : other.card = 18 := by decide
  by_contra! h
  have sub : active ⊆ other := by
    intro b hb
    simp only [other, mem_filter, mem_univ, true_and]
    have := h b hb
    omega
  have := card_le_card sub
  omega

theorem biasCoverage (x : ℕ) (first : x ≤ 2*(27+13+28*9))
    (second : 3062500 ≤ 245*16*x) : False := by omega

theorem packKernel (x y : ℤ) (a : (x+y)%16 = 0) (b : (x-y)%16 = 0) :
    x%8 = 0 ∧ y%8 = 0 := by omega

theorem packKernelEight (x y : ℤ) (a : (x+y)%8 = 0) (b : (x-y)%8 = 0) :
    x%4 = 0 ∧ y%4 = 0 := by omega

theorem packKernelFour (x y : ℤ) (a : (x+y)%4 = 0) (b : (x-y)%4 = 0) :
    x%2 = 0 ∧ y%2 = 0 := by omega

theorem singletonHalfTurn (x y : ℤ) (a : (x+y)%4 = 0) (b : (y-x)%4 = 0) :
    x%2 = 0 ∧ y%2 = 0 := by omega

theorem cycleSign (r : ZMod 4) (h : r.val%2 = 1) (n : ℕ) :
    r^(2*n) = 1 := by
  have e : ∀ a : ZMod 4, a.val%2 = 1 → a^2 = 1 := by decide
  rw [pow_mul, e r h, one_pow]

theorem cycleClosure (r : ZMod 4) (h : r.val%2 = 1) (n : ℕ) (x : ZMod 4)
    (step : r^(2*n)*x = -x) : x.val%2 = 0 := by
  rw [cycleSign r h n, one_mul] at step
  exact (show ∀ y : ZMod 4, y = -y → y.val%2 = 0 by decide) x step

theorem fixedWeight (a b c : ℕ) (left : a+b = 31) (right : a+c = 31) :
    b = c ∧ b+c=2*b := by omega

theorem supportMass (powers : ℕ) (h : powers ≤ 2^31) :
    2^98*powers^2*2^98 ≤ (2^129 : ℕ)^2 := by
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)))
    (by norm_num)

variable {I A B : Type*} [Fintype I] [Fintype A]

theorem missingDigits [Fintype B] (f : A → B → ℝ) (pos : ∀ i j, 0 ≤ f i j) (pick : A → B) :
    ∑ i, f i (pick i) ≤ ∑ i, ∑ j, f i j :=
  sum_le_sum fun i _ => single_le_sum (fun j _ => pos i j) (mem_univ _)

theorem sumProducts (x : I → ℂ) :
    (∑ i, x i) * star (∑ j, x j) = ∑ i, ∑ j, x i * star (x j) := by
  rw [star_sum, sum_mul]
  simp only [mul_sum]

theorem characterSum [DecidableEq B] (χ : B → A → ℂ) (p : I → B) (z : I → ℂ)
    (orth : ∀ b c, ∑ a, χ b a * star (χ c a) = if b = c then (Fintype.card A:ℂ) else 0) :
    (∑ a, (∑ i, z i * χ (p i) a) * star (∑ i, z i * χ (p i) a)) =
    ∑ i, ∑ j, if p i = p j then z i * star (z j) * (Fintype.card A:ℂ) else 0 := by
  simp_rw [sumProducts, star_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = z i * star (z j) * ∑ a, χ (p i) a * star (χ (p j) a) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [orth]; split <;> simp

theorem collisionBound [DecidableEq B] (χ : B → A → ℂ) (p : I → B) (z : I → ℂ)
    (orth : ∀ b c, ∑ a, χ b a * star (χ c a) = if b = c then (Fintype.card A:ℂ) else 0)
    (unit : ∀ i, ‖z i‖ = 1) :
    ‖∑ a, (∑ i, z i * χ (p i) a) * star (∑ i, z i * χ (p i) a)‖ ≤
    ∑ i, ∑ j, if p i = p j then (Fintype.card A:ℝ) else 0 := by
  rw [characterSum χ p z orth]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  split <;> simp [unit]

omit [Fintype I] in
theorem pickedBlock (s : Finset I) (p : I → ℝ) (i : I)
    (prod : ℝ) (active : i ∈ s) (dom : |prod| ≤ |p i|) :
    prod^2 ≤ ∑ j ∈ s, (p j)^2 := by
  apply le_trans _ (single_le_sum (fun j _ => sq_nonneg (p j)) active)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg prod) dom 2

theorem squaredFee (g u a : ℝ) (h : g^2 ≤ u) (ha : u ≤ a^2) (pos : 0 ≤ a) :
    |g| ≤ a := by nlinarith [sq_abs g, abs_nonneg g]

theorem meanPenalty (x y a d b e : ℝ)
    (left : |x| ≤ a+d) (right : |y| ≤ b+e) :
    |x*y| ≤ a^2+b^2+d^2+e^2 := by
  rw [abs_mul]
  have h := mul_le_mul left right (abs_nonneg _) ((abs_nonneg _).trans left)
  nlinarith [sq_nonneg (a+d-(b+e)), sq_nonneg (a-d), sq_nonneg (b-e)]

theorem residualCovariance (joint x y j a b d e r : ℝ)
    (pair : |joint| ≤ j+r) (left : |x| ≤ a+d) (right : |y| ≤ b+e) :
    |joint - x*y| ≤ j+a^2+b^2+(r+d^2+e^2) := by
  linarith [abs_sub joint (x*y), meanPenalty x y a d b e left right]

theorem orderedWeight (a b r : ℝ) (hb : 0 ≤ b)
    (ua : a ≤ 80202795/100000000) (ub : b ≤ 80202795/100000000)
    (hr : 1100/11063 ≤ r) : a*b/r ≤ 13/2 := by
  apply (div_le_iff₀ (by linarith : 0 < r)).2
  linarith [mul_le_mul ua ub hb (by norm_num : (0:ℝ) ≤ 80202795/100000000)]

theorem doubledBit (x y z : Bool) :
    (if x = z then 0 else 1 : ℕ) ≤
        (if x = y then 0 else 1) + (if y = z then 0 else 1) ∧
    (if x = z then 0 else 1 : ℕ) ≤
        (if x = y then 1 else 0) + (if y = z then 1 else 0) := by
  cases x <;> cases y <;> cases z <;> decide

theorem twiceRotation (k : Fin 128) (nz : k.val ≠ 0) (half : k.val ≠ 64) :
    2*k.val%128 ≠ 0 := by omega

theorem separation (x y : ℝ) (hx : x^2 ≤ 26*4096000) (hy : y^2 ≤ 26*4096000) :
    x+y < 28000 := by nlinarith [sq_nonneg (x-y)]

theorem sparseSlice :
    ((42*448:ℝ)^2/672 + 4*42*14) * 624 ≤ (42*448)^2 := by norm_num

theorem signRank (edges vertices components : ℕ)
    (used : 31 ≤ edges) (degree : 2*edges ≤ 4*vertices)
    (connected : 2*components ≤ vertices) : 8 ≤ vertices-components := by omega

theorem parityWithinCell (w : ℝ) (hw : w ≤ 2*1568+416^2/2^18) :
    4*42^2*w ≤ 354116385/16 := by linarith

theorem centerParity (mass loss s t : ℝ)
    (h : mass ≤ 34944) (l : 0 ≤ loss) (u : loss ≤ 100)
    (other : s ≤ 285001) (cross : t ≤ 285100) :
    2*(2*mass*loss+s+2*t) ≤ 15688002 := by
  linarith [mul_le_mul_of_nonneg_right h l]

theorem reservedCharge (p q : ℝ)
    (hp : p ≤ 354116385/16) (hq : q ≤ 15688002) :
    p+q+1+24724247+9165877 ≤ 71710402 := by linarith

theorem absorbSquared (a w c z : ℝ) (ha : 0 < a)
    (upper : z ≤ w*c) : z ≤ a*w^2 + c^2/(4*a) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*a)]
  nlinarith [sq_nonneg (2*a*w-c), mul_le_mul_of_nonneg_right upper ha.le]

theorem priceSum (m e : I → ℝ) (s : ℝ) (pos : ∀ i, 0 ≤ m i)
    (small : ∑ i, m i ≤ s) :
    (∑ i, m i*e i)^2 ≤ s*∑ i, m i*(e i)^2 := by
  let x : I → ℝ := fun i => Real.sqrt (m i)
  have h : ∀ i, x i ^ 2 = m i := fun i => Real.sq_sqrt (pos i)
  have v := sum_mul_sq_le_sq_mul_sq univ x (fun i => x i*e i)
  simp_rw [← mul_assoc, ← sq, mul_pow, h] at v
  exact v.trans (mul_le_mul_of_nonneg_right small
    (sum_nonneg fun i _ => mul_nonneg (pos i) (sq_nonneg (e i))))

theorem finalBudget (outside f residual middle : ℝ)
    (missing : outside ≤ 4/10000) (projected : f ≤ 65818/10^12)
    (remaining : residual ≤ 116/10^8) (leading : middle ≤ 0) :
    outside + 200/199*(358/10^5 + 17900/11063*(f+residual+middle)) < 4/1000 := by
  linarith

end AkitaLowRankCost
