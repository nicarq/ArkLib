import Mathlib

open Finset Module

namespace ImageFrequency

theorem packedPair {F : Type*} [Field F] (i a b x y : F) (hi : i^2 = -1) :
    (a+b+i*(y-x)) + i*(x+y+i*(b-a)) = 2*(a+i*y) := by
  linear_combination (b-a)*hi

theorem separate {F : Type*} [Field F] [NeZero (2 : F)] (i : F)
    (hi : i^2 = -1) (x : ℕ → F) (period : ∀ j, x (j+32) = -x j)
    (pairs : ∀ j, x (2*j+1) = i*x (2*j))
    (cross : ∀ j, x (2*j+2) = i*x (2*j+1)) (j : ℕ) :
    x j = 0 := by
  have step (k : ℕ) : x (k+1) = i*x k := by
    by_cases h : k%2 = 0
    · simpa only [show 2*(k/2) = k by omega] using pairs (k/2)
    · simpa only [show 2*(k/2)+1 = k by omega, show 2*(k/2)+2 = k+1 by omega]
        using cross (k/2)
  have iter (k : ℕ) : x (j+k) = i^k*x j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, step, ih, pow_succ]
      ring
  have hi32 : i^32 = 1 := by rw [show 32 = 2*16 by decide, pow_mul, hi]; norm_num
  have h := iter 32
  rw [period, hi32, one_mul] at h
  exact (mul_eq_zero.mp (show 2*x j = 0 by linear_combination -h)).resolve_left two_ne_zero

theorem halfDimension {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W U : Submodule F V) (s : V ≃ₗ[F] V)
    (base : U ≤ W) (move : U.map s.toLinearMap ≤ W)
    (apart : U ⊓ U.map s.toLinearMap = ⊥) :
    2 * finrank F U ≤ finrank F W := by
  have h := U.finrank_sup_add_finrank_inf_eq (U.map s.toLinearMap)
  rw [apart, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective s.toLinearMap s.injective U).finrank_eq] at h
  have g := Submodule.finrank_mono (sup_le base move)
  omega

theorem slicedRank (d f g u v : ℕ)
    (left : f+g+u ≤ d) (right : f+g+v ≤ d)
    (ends : u ≤ 2 ∧ v ≤ 2) :
    f+u ≤ d ∧ g+v ≤ d ∧ f+g+u+v ≤ d+2 ∧
    (f+g+u+v)+(f+g) ≤ 2*d := by omega

theorem addRanks (r n d x y a b : ℕ)
    (left : 16*r ≤ 64+3*(249*x+(n-x)*(a+x)))
    (right : 16*r ≤ 64+3*(249*y+(n-y)*(b+y)))
    (bounds : x ≤ d ∧ y ≤ d) :
    32*r ≤ 128+3*(249*(x+y)+(n-(x+y-d))*(a+b+(x+y))) := by
  have h1 := Nat.mul_le_mul_right (a+x) (show n-x ≤ n-(x+y-d) by omega)
  have h2 := Nat.mul_le_mul_right (b+y) (show n-y ≤ n-(x+y-d) by omega)
  rw [show a+b+(x+y) = (a+x)+(b+y) by omega, Nat.mul_add (n-(x+y-d))]
  omega

theorem threeRows (r c n p t d : ℕ)
    (classes : (n = 2 ∧ p = 0) ∨ (n = 4 ∧ p = 1) ∨ (n = 9 ∧ p = 2))
    (rangeT : d ≤ t ∧ t ≤ d+2 ∧ t ≤ 2*d)
    (entropy : 32*r ≤ 128+3*(249*t+(n-(t-d))*(c+t))) :
    r+t < 8*(8*max 1 d-1) ∨ r-c < 4*(8*max (max 1 d) (t-d+p)-1) := by
  have h : t-d = 0 ∨ t-d = 1 ∨ t-d = 2 := by omega
  rcases classes with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases h with h|h|h <;> rw [h] at entropy <;> norm_num at entropy <;> omega

theorem selectThree (k cost m kept : ℕ) (mPos : 3 ≤ m)
    (price : k * (m-kept) ≤ cost) (budget : cost < (m-2)*k) :
    3 ≤ kept := by
  by_contra! h
  have bad := Nat.mul_le_mul_left k (show m-2 ≤ m-kept by omega)
  rw [Nat.mul_comm (m-2)] at budget
  omega

theorem recoverExtra {A : Type*} (z : Finset A) (w : A → ℝ) (E : A → Prop)
    [DecidablePred E] (m : A → ℝ) (cost C : ℝ) (hc : 0 ≤ cost)
    (hw : ∀ i ∈ z, 0 ≤ w i)
    (each : ∀ i ∈ z, m i ≤ if E i then cost else 0)
    (cap : ∑ i ∈ z.filter E, w i ≤ C) :
    ∑ i ∈ z, w i * m i ≤ C * cost := by
  calc
    _ ≤ ∑ i ∈ z, w i * (if E i then cost else 0) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (each i hi) (hw i hi)
    _ = (∑ i ∈ z.filter E, w i) * cost := by
      rw [sum_mul, sum_filter]
      simp only [mul_ite, mul_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right cap hc

theorem tiltCover {A : Type*} (s : Finset A) (E : A → ℕ) (x : ℝ) (hx : 1 ≤ x)
    (n : ℕ) : ((s.filter fun a => n ≤ E a).card : ℝ) * x^n ≤ ∑ a ∈ s, x^(E a) := by
  calc
    _ = ∑ _a ∈ s.filter (fun a => n ≤ E a), x^n := by simp
    _ ≤ ∑ a ∈ s.filter (fun a => n ≤ E a), x^(E a) :=
      sum_le_sum fun a ha => pow_le_pow_right₀ hx (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => by
      exact pow_nonneg (by linarith) _

theorem energy (E : Fin 15 → ℕ)
    (each : ∀ i, E i ≤ if i.val < 9 then 445000 else 149000) :
    ∑ i, E i ≤ 4899000 := by
  apply (sum_le_sum (s := univ) fun i _ => each i).trans
  decide

end ImageFrequency
