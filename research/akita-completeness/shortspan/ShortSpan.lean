import Mathlib

open Finset

namespace AkitaShortSpan

theorem fiberCount {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [DecidableEq H] (m : G →+ H) (s : Finset G) (t : H) :
    (s.filter (fun x => m x = t)).card ≤ (univ.filter (fun x => m x = 0)).card := by
  by_cases h : (s.filter (fun x => m x = t)).Nonempty
  · obtain ⟨a,ha⟩ := h
    apply card_le_card_of_injOn (fun x => x-a)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp hx).2,
        (mem_filter.mp ha).2,sub_self]⟩
    · intro x _ y _ he
      exact sub_left_inj.mp he
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem countOverTapes {T G : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    (s : T → Finset G) :
    ∑ t, (s t).card = ∑ g, (univ.filter (fun t => g ∈ s t)).card := by
  have h (t : T) : (s t).card = ∑ g, if g ∈ s t then 1 else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  simp

theorem stride (d v : ℕ) (hv : v ≤ 7) :
    d/8 ≤ (d-v+7)/8 := by omega

theorem sparseMinor {z : ℤ} (hz : z ≠ 0) (h : |z| ≤ 24*32^4) :
    ¬ (4294967197:ℤ) ∣ z := by
  intro hd
  have ha : (4294967197:ℤ) ∣ |z| := by
    rcases le_total 0 z with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]
  have hu := Int.le_of_dvd (abs_pos.mpr hz) ha
  omega

theorem packedColumns (x y a b : ℚ)
    (h : a*(x+y)+b*(y-x) = 0) :
    (a-b)*x+(a+b)*y = 0 := by linarith

theorem fourthHolder {ι : Type*} (s : Finset ι) (a b c d : ι → ℝ) :
    (∑ i ∈ s, (a i*b i)*(c i*d i))^4 ≤
    ((∑ i ∈ s, a i^4)*(∑ i ∈ s, b i^4))*((∑ i ∈ s, c i^4)*(∑ i ∈ s, d i^4)) := by
  have pair (x y : ι → ℝ) :
      (∑ i ∈ s, (x i*y i)^2)^2 ≤ (∑ i ∈ s, x i^4)*(∑ i ∈ s, y i^4) := by
    convert sum_mul_sq_le_sq_mul_sq s (fun i => x i^2) (fun i => y i^2) using 1
    · congr 1
      apply sum_congr rfl
      intros
      ring
    · congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => a i*b i) (fun i => c i*d i)
  have ht := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul,mul_pow] at ht
  exact ht.trans (mul_le_mul (pair a b) (pair c d) (sq_nonneg _) (by positivity))

theorem weightedFourth {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i*z i)^4 ≤ ∑ i ∈ s, w i*z i^4 := by
  let m := ∑ i ∈ s, w i*z i
  have bound (i : ι) : w i*(4*m^3*z i-3*m^4) ≤ w i*z i^4 := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith only [mul_nonneg (sq_nonneg (z i-m))
      (show 0 ≤ (z i+m)^2+2*m^2 by positivity)]
  have h := sum_le_sum (s:=s) fun i _ => bound i
  simp_rw [mul_sub, mul_left_comm (w _) (4*m^3) (z _)] at h
  rw [sum_sub_distrib,← mul_sum,← sum_mul,hs] at h
  change 4*m^3*m-1*(3*m^4) ≤ _ at h
  change m^4 ≤ _
  linarith only [h]

theorem signedLoss (x y c p a z : ℝ) (hx : c ≤ x) (hy : c ≤ y)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hz : a*(p*x+(1-p)*y) ≤ z) : a*c ≤ z := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) hz
  linarith only [mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp')]

theorem traceEnergy (u v t : ℝ) (h : 416*(u^2+v^2) ≤ t) :
    208*(u+v)^2 ≤ t := by linarith only [h,sq_nonneg (u-v)]

theorem highCenter (u t m : ℕ) (h : 208*u^2 ≤ t) (ht : t ≤ 58701704127368)
    (hm : m ≤ 62*u) : 3*m+37531648 ≤ 1074*126976 := by
  have hu : u < 531244 := by
    by_contra! he
    have hq := Nat.pow_le_pow_left he 2
    omega
  omega

theorem highVariance (t : ℕ) (ht : t ≤ 58701704127368) :
    9*((t+7)/8) ≤ 64^2*126976^2 := by omega

theorem highFourth (v q : ℝ) (hv : 0 ≤ v) (ht : v ≤ 64^2)
    (h : q ≤ 16*v^2) : q ≤ 128^4 := by
  linarith only [h,pow_le_pow_left₀ hv ht 2]

theorem firstSecond (x : ℝ) (hx : x ≤ 64) :
    683*(832/2+x) ≤ 327840 := by linarith

theorem firstFourth (x y : ℝ) (hx : x ≤ 64) (hy : 0 ≤ y) (hy' : y ≤ 64) :
    683^2*(3*(832/2)^2+3*832*x+y^2) ≤ 318615718912 := by
  linarith only [hx,pow_le_pow_left₀ hy hy' 2]

theorem markov {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h : ∑ i, (f i)^4 ≤ (Fintype.card ι : ℝ)*8^4) :
    512*(((univ.filter fun i => 1400 < f i).card : ℝ))*10^6 ≤ (Fintype.card ι : ℝ) := by
  let s := univ.filter fun i => 1400 < f i
  have he : (s.card : ℝ)*1400^4 ≤ ∑ i, (f i)^4 := by
    calc
      _ = ∑ _i ∈ s, (1400:ℝ)^4 := by simp
      _ ≤ ∑ i ∈ s, (f i)^4 := sum_le_sum fun i hi =>
        pow_le_pow_left₀ (by norm_num) (mem_filter.mp hi).2.le 4
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)
  change 512*(s.card : ℝ)*10^6 ≤ _
  linarith only [he,h,Nat.cast_nonneg (α:=ℝ) s.card]

end AkitaShortSpan
