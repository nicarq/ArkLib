import Mathlib

open Finset Module

namespace ResponseLaw

theorem commonFactor {ι A B : Type*} (s : Finset ι) (a : ι → A) (b : ι → B)
    (pair : ∀ i ∈ s, ∀ j ∈ s, a i = a j ∨ b i = b j) :
    (∀ i ∈ s, ∀ j ∈ s, a i = a j) ∨ (∀ i ∈ s, ∀ j ∈ s, b i = b j) := by
  by_cases h : ∀ i ∈ s, ∀ j ∈ s, a i = a j
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hi,j,hj,hij⟩ := h
  have h' := (pair i hi j hj).resolve_left hij
  have fixed (k) (hk : k ∈ s) : b k = b j := by
    rcases pair k hk j hj with r|r
    · exact ((pair k hk i hi).resolve_left fun z => hij (z.symm.trans r)).trans h'
    · exact r
  exact Or.inr fun k hk l hl => (fixed k hk).trans (fixed l hl).symm

theorem remain (m k d u : ℕ) (hk : k ≤ m) (cost : (d/k+1)*(m-u) ≤ d)
    (hp : 0 < k) : m-k+1 ≤ u := by
  by_contra! h
  have v := Nat.mul_le_mul_left (d/k+1) (show k ≤ m-u by omega)
  have w := Nat.mod_add_div d k
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (d/k) k] at v
  have := Nat.mod_lt d hp
  omega

section Prime

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι] {π : R}

theorem rowTest (hp : Prime π) (r : ℕ) (w x y : R)
    (primitive : ¬π ∣ w) (hit : π^r ∣ w*x-w*y) : π^r ∣ x-y := by
  rw [← mul_sub] at hit
  exact hp.pow_dvd_of_dvd_mul_left r primitive hit

theorem isolateColumn (hp : Prime π) (r : ℕ) (A : Matrix ι ι R)
    (x w : ι → R) (j : ι) (t : R)
    (hx : ¬π ∣ x j)
    (eq : ∀ i, π^r ∣ ∑ k, A i k * x k)
    (isolate : ∀ k, ∑ i, w i * A i k = if k = j then t else 0)
    : π^r ∣ t := by
  have h : π^r ∣ ∑ i, w i * ∑ k, A i k * x k :=
    dvd_sum fun i _ => dvd_mul_of_dvd_right (eq i) _
  simp_rw [mul_sum, ← mul_assoc] at h
  rw [sum_comm] at h
  simp_rw [← sum_mul, isolate, ite_mul, zero_mul] at h
  simp only [sum_ite_eq', mem_univ, ite_true] at h
  rw [mul_comm] at h
  exact hp.pow_dvd_of_dvd_mul_left _ hx h

theorem digitInjective (hp : Prime π) (r : ℕ) (A : Matrix ι ι R)
    (z : ι → R) (a : ℕ) (ha : a < 384) (j : ι) (hj : ¬π ∣ z j)
    (collision : ∀ i, π^(384+r) ∣ ∑ k, A i k * (π^a*z k))
    (isolate : ∃ w : ι → R, ∃ t : R, ¬π^r ∣ t ∧
      ∀ k, ∑ i, w i*A i k = if k = j then t else 0)
    : False := by
  obtain ⟨w,t,ht,hm⟩ := isolate
  apply ht
  apply isolateColumn hp r A z w j t hj _ hm
  intro i
  have h := (pow_dvd_pow π (show a+r ≤ 384+r by omega)).trans (collision i)
  have hsum : ∑ k, A i k * (π^a*z k) = π^a * ∑ k, A i k * z k := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [hsum, pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h

theorem testCollision (hp : Prime π) (r : ℕ) (A : Matrix ι ι R)
    (z : ι → R) (a : ℕ) (ha : a < 384) (j : ι) (hj : ¬π ∣ z j)
    (collision : ∀ i, π^(384+r) ∣ ∑ k, A i k * (π^a*z k))
    (w : ι → R) (t : R)
    (isolate : ∀ k, ∑ i, w i*A i k = if k = j then t else 0)
    (i : ι) (hi : ¬π ∣ w i) (v : ι → R)
    (vanish : ∀ l, l ≠ i → ∑ k, A l k * v k = 0) :
    π^r ∣ ∑ k, A i k * v k := by
  have ht : π^r ∣ t := by
    by_contra hn
    exact digitInjective hp r A z a ha j hj collision ⟨w,t,hn,isolate⟩
  apply isolateColumn hp r A.transpose w v i _ hi
  · intro k
    simp only [Matrix.transpose_apply]
    simp_rw [mul_comm (A _ k), isolate]
    split
    · exact ht
    · exact dvd_zero _
  · intro l
    simp only [Matrix.transpose_apply]
    simp_rw [mul_comm (v _)]
    split
    · rename_i h
      rw [h]
    · exact vanish _ (by assumption)

end Prime

theorem repeatedMass {ι : Type*} (s : Finset ι) (w p good : ι → ℝ)
    (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hg : ∀ i ∈ s, 0 ≤ good i)
    (each : ∀ i ∈ s, p i^(m+1) ≤ good i + a * p i^m)
    (cap : ∑ i ∈ s, w i * good i ≤ b^(m+1)) :
    ∑ i ∈ s, w i * p i ≤ a+b := by
  let z (i : ι) := max (p i-a) 0
  have hz (i : ι) (_ : i ∈ s) : 0 ≤ z i := le_max_right _ _
  have sub (i : ι) (hi : i ∈ s) : z i^(m+1) ≤ good i := by
    by_cases h : p i ≤ a
    · simpa [z, max_eq_right (sub_nonpos.mpr h)] using hg i hi
    · have h₁ : 0 ≤ p i-a := by linarith
      have hc := each i hi
      rw [pow_succ] at hc
      have ht := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h₁ (show p i-a ≤ p i by linarith) m) h₁
      rw [show z i = p i-a from max_eq_left h₁, pow_succ]
      nlinarith
  have mean := Real.pow_arith_mean_le_arith_mean_pow s w z hw hw' hz (m+1)
  have hz0 := sum_nonneg (s := s) fun i hi => mul_nonneg (hw i hi) (hz i hi)
  have bound : ∑ i ∈ s, w i*z i ≤ b := by
    apply (pow_le_pow_iff_left₀ hz0 hb (Nat.succ_ne_zero m)).mp
    exact mean.trans ((sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (sub i hi) (hw i hi)).trans cap)
  calc
    _ ≤ ∑ i ∈ s, w i * (a+z i) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (by dsimp [z]; have := le_max_left (p i-a) (0:ℝ); linarith)
        (hw i hi)
    _ ≤ _ := by rw [show (∑ i ∈ s, w i * (a+z i)) = a + ∑ i ∈ s, w i*z i by
                  simp_rw [mul_add, sum_add_distrib, ← sum_mul, hw', one_mul]]
                exact add_le_add_right bound _

end ResponseLaw
