import Repeated

open Finset AkitaRepeated

namespace AkitaReverse

variable {X U V T : Type*} [Fintype X] [Fintype U] [DecidableEq V] [Fintype T]

theorem tupleExpansion (k : ℕ) (f : X → ℂ) :
    (∑ x, f x)^k = ∑ xs : Fin k → X, ∏ i, f (xs i) := by
  simpa using Fintype.prod_sum (κ := fun _ : Fin k => X) (fun _ x => f x)

theorem evenMoment (k : ℕ) (read : (Fin k → X) → V) (z : X → U → ℂ)
    (unit : ∀ x u, ‖z x u‖ = 1)
    (cancel : ∀ xs ys, read xs ≠ read ys →
      ∑ u, (∏ i, z (xs i) u) * star (∏ i, z (ys i) u) = 0) :
    ∑ u, ‖∑ x, z x u‖ ^ (k*2) ≤ (Fintype.card U : ℝ) * pairs read := by
  have h := oneLabel read (fun xs u => ∏ i, z (xs i) u)
    (by intro xs u; simp [norm_prod, unit]) cancel
  simp_rw [pow_mul, ← norm_pow (∑ x, z x _) k, tupleExpansion k (fun x => z x _)]
  exact h

theorem adaptiveTail (k : ℕ) (read : T → (Fin k → X) → V)
    (z : T → X → U → ℂ) (cut budget : ℝ) (hc : 0 ≤ cut)
    (unit : ∀ t x u, ‖z t x u‖ = 1)
    (cancel : ∀ t xs ys, read t xs ≠ read t ys →
      ∑ u, (∏ i, z t (xs i) u) * star (∏ i, z t (ys i) u) = 0)
    (bound : ∀ t, pairs (read t) ≤ budget)
    (bad : Finset U) (hit : ∀ u ∈ bad, ∃ t, cut ≤ ‖∑ x, z t x u‖) :
    bad.card * cut^(k*2) ≤ (Fintype.card T : ℝ) * (Fintype.card U * budget) := by
  calc
    _ = ∑ _ ∈ bad, cut^(k*2) := by simp
    _ ≤ ∑ u ∈ bad, ∑ t, ‖∑ x, z t x u‖^(k*2) := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨t, ht⟩ := hit u hu
      exact (pow_le_pow_left₀ hc ht _).trans
        (single_le_sum (f := fun i => ‖∑ x, z i x u‖^(k*2))
          (fun _ _ => by positivity) (mem_univ t))
    _ ≤ ∑ u, ∑ t, ‖∑ x, z t x u‖^(k*2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => by positivity
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans (sum_le_sum fun t _ =>
        (evenMoment k (read t) (z t) (unit t) (cancel t)).trans
          (mul_le_mul_of_nonneg_left (bound t) (by positivity)))
      simp

theorem homogeneousBudget (t d h : ℕ) (size : t ≤ 18) (pos : 1 ≤ d)
    (two : 2*h ≤ t) (floorRank : t ≤ 2*d) (loss : t ≤ d+2) :
    6*h*((if t = 2*d then 2 else 9)+t-2*h) + 24 ≤ 48*d := by
  have hmax : h ≤ 9 := by omega
  split <;> interval_cases h <;> omega

theorem affineBudget (x y d : ℕ) (xmax : x ≤ 9) (ymax : y ≤ 9)
    (large : 16 ≤ x+y) (loss : x+y ≤ d+2) :
    32*((9-x)*(x+1)+(9-y)*(y+1)) + 96 ≤ 48*d := by
  have xmin : 7 ≤ x := by omega
  have ymin : 7 ≤ y := by omega
  interval_cases x <;> interval_cases y <;> omega

theorem sumEmbedding (e : X → U) (he : Function.Injective e)
    (f : U → ℝ) (hf : ∀ u, 0 ≤ f u) :
    ∑ x, f (e x) ≤ ∑ u, f u := by
  classical
  rw [← sum_image he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hf u

theorem gridPairs (n : ℕ) (read : X → V) (f : U → ℕ)
    (e : X → Fin n → U) (he : Function.Injective e)
    (recover : ∀ x y, read x = read y → ∀ i, f (e x i) = f (e y i)) :
    pairs read ≤ (pairs f)^n := by
  let g (a b : U) : ℝ := if f a = f b then 1 else 0
  let p (a b : Fin n → U) := ∏ i, g (a i) (b i)
  have hp (a b) : 0 ≤ p a b := by
    apply prod_nonneg
    intro i _
    unfold g
    split <;> norm_num
  have row (a : Fin n → U) : ∑ b, p a b = ∏ i, ∑ v, g (a i) v :=
    (Fintype.prod_sum (κ := fun _ : Fin n => U) (fun i v => g (a i) v)).symm
  calc
    _ ≤ ∑ x, ∑ y, p (e x) (e y) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      split
      · rename_i h
        simp [p, g, recover x y h]
      · exact hp _ _
    _ ≤ ∑ x, ∑ b, p (e x) b :=
      sum_le_sum fun x _ => sumEmbedding e he (p (e x)) (hp _)
    _ ≤ ∑ a, ∑ b, p a b :=
      sumEmbedding e he (fun a => ∑ b, p a b) fun _ => sum_nonneg fun _ _ => hp _ _
    _ = _ := by
      simp_rw [row]
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => U) (fun _ u => ∑ v, g u v)]
      simp [pairs, g]

omit [Fintype U] in
theorem gridEmbedding {W : Type*} {k n : ℕ} (digits : W → Fin n → U)
    (hd : Function.Injective digits) :
    Function.Injective (fun xs : Fin k → W => fun i j => digits (xs j) i) := by
  intro xs ys he
  funext j
  apply hd
  funext i
  exact congrFun (congrFun he i) j

theorem liftedTail {k n : ℕ} {W : Type*} [Fintype W]
    (digits : X → Fin n → W) (hd : Function.Injective digits)
    (f : (Fin k → W) → ℕ) (read : T → (Fin k → X) → V)
    (z : T → X → U → ℂ) (cut : ℝ) (hc : 0 ≤ cut)
    (unit : ∀ t x u, ‖z t x u‖ = 1)
    (cancel : ∀ t xs ys, read t xs ≠ read t ys →
      ∑ u, (∏ i, z t (xs i) u) * star (∏ i, z t (ys i) u) = 0)
    (recover : ∀ t xs ys, read t xs = read t ys →
      ∀ i, f (fun j => digits (xs j) i) = f (fun j => digits (ys j) i))
    (bad : Finset U) (hit : ∀ u ∈ bad, ∃ t, cut ≤ ‖∑ x, z t x u‖) :
    bad.card * cut^(k*2) ≤ (Fintype.card T : ℝ) * (Fintype.card U * (pairs f)^n) :=
  adaptiveTail k read z cut _ hc unit cancel (fun t =>
    gridPairs n (read t) f _ (gridEmbedding digits hd) (recover t)) bad hit

theorem freeLowBudget (w t d : ℕ) (support : w ≤ t) (rank : t ≤ 2*d)
    (positive : 0 < d) : w < 8*d := by omega

def chart (x u : ℕ) := (7-(x-u))*(x-u+1)+(2-u)*(x+1)

theorem oneChart (x u : ℕ) (size : 6 ≤ x) (top : x ≤ 9)
    (ends : u ≤ 2) (middle : x ≤ 7+u) :
    chart x u ≤ 7*(9-x)+2 ∧
    (1 ≤ u → x ≤ 7 → chart x u ≤ 7*(9-x)+1) ∧
    (2 ≤ u → chart x u ≤ 7*(9-x)) := by
  unfold chart
  interval_cases x <;> interval_cases u <;> omega

theorem fifteen (x y u v d : ℕ) (xmax : x ≤ 9) (ymax : y ≤ 9)
    (large : 15 ≤ x+y) (uend : u ≤ 2) (vend : v ≤ 2)
    (xi : x ≤ 7+u) (yi : y ≤ 7+v) (dx : x+y ≤ d+u) (dy : x+y ≤ d+v) :
    32*(chart x u + chart y v) + 72 ≤ 60*d := by
  have ha := oneChart x u (by omega) xmax uend xi
  have hb := oneChart y v (by omega) ymax vend yi
  omega

theorem oneFactor (n : ℕ) (small : n ≤ 1) : 32*n + 16 ≤ 48 := by omega

theorem splitOff {B : Type*} [Fintype B] (z : B → ℂ) (w : X → ℂ)
    (hw : ∀ x, ‖w x‖ = 1) (cut : ℝ) (bound : ‖∑ b, z b‖ ≤ cut) :
    ‖∑ x, ∑ b, w x * z b‖ ≤ Fintype.card X * cut := by
  apply le_trans (norm_sum_le _ _)
  simp_rw [← mul_sum, norm_mul, hw, one_mul]
  simpa using mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (Fintype.card X))

theorem zeroRankCount (r a missing pivots : ℕ) (small : 2*a ≤ r)
    (boundary : missing ≤ 17) (allRows : pivots ≤ 9*a)
    (possible : 16*r ≤ 3*(pivots+missing)+1) :
    r ≤ 20 ∧ a ≤ 10 := by omega

theorem boundaryCount (r missing pivots : ℕ) (layout : pivots+missing ≤ 78)
    (possible : 16*r ≤ 3*(pivots+missing)+1) :
    r < 16 := by omega

theorem zeroRankList (r a w p : ℕ) (small : 2*a ≤ r) (supported : w ≤ r)
    (few : r < 16) (active : 1 ≤ p)
    (sparse : p < 2 → 16*r ≤ 3*(4*a+17)+1) : w < 8*p := by omega

theorem highCannotFreeze (r a w t d : ℕ)
    (positive : 1 ≤ d) (ends : t ≤ 2*d)
    (charged : 8*d ≤ w) (space : 2*a + w ≤ r+t)
    (possible : 16*r ≤ 3*(9*a+17)+1) : False := by omega

theorem fullCannotFreeze (r a n d t : ℕ) (live : 1 ≤ n) (size : n ≤ 9)
    (slice : n ≤ d) (ends : 2*n ≤ d+2) (whole : t ≤ 2*n)
    (charged : 8*d ≤ r+t) (space : 2*a ≤ r+t)
    (possible : 16*r + (if n = 9 then 36 else 0) ≤ 3*(n*a+17)+1) :
    False := by
  interval_cases n <;> simp at possible <;> omega

end AkitaReverse
