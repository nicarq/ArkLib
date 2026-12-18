import RowSpace
import Response

open Module Finset

namespace Ordinary

section Dual

variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K V]

omit [FiniteDimensional K U] in
theorem dualCost (f : V →ₗ[K] W) (c : U →ₗ[K] V) :
    finrank K (LinearMap.range (f.comp c)) +
    finrank K (LinearMap.range f.dualMap ⊓ LinearMap.ker c.dualMap :
      Submodule K (Dual K V)) = finrank K (LinearMap.range f) := by
  have h := Retained.projectRank (LinearMap.range f.dualMap) c.dualMap
  rw [← LinearMap.range_comp, LinearMap.dualMap_comp_dualMap,
      LinearMap.finrank_range_dualMap_eq_finrank_range,
      LinearMap.finrank_range_dualMap_eq_finrank_range] at h
  exact h

theorem pairedCost (f : V →ₗ[K] W) (l r : U →ₗ[K] V) (σ : K)
    (split : ∀ x, ∃ a b, l a + r b = x)
    (shift : ∀ x, f (l x) = 0 → f (r x) = 0)
    (apart : ∀ x, f (r x) = σ • f (l x) → f (l x) = 0) :
    2 * finrank K (LinearMap.range f.dualMap ⊓ LinearMap.ker (r - σ • l).dualMap :
        Submodule K (Dual K V)) ≤ finrank K (LinearMap.range f) := by
  have cover : LinearMap.range f ≤
      LinearMap.range (f.comp l) ⊔ LinearMap.range (f.comp r) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,b,rfl⟩ := split x
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  have lr : LinearMap.ker (f.comp l) ≤ LinearMap.ker (f.comp r) :=
    fun x hx => shift x hx
  have cl : LinearMap.ker (f.comp (r - σ • l)) ≤ LinearMap.ker (f.comp l) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, map_sub, map_smul, sub_eq_zero] at hx
    exact apart x hx
  have h₁ := Submodule.finrank_mono cover
  have h₂ := (LinearMap.range (f.comp l)).finrank_sup_add_finrank_inf_eq
    (LinearMap.range (f.comp r))
  have h₃ := Submodule.finrank_mono lr
  have h₄ := Submodule.finrank_mono cl
  have h₅ := (f.comp l).finrank_range_add_finrank_ker
  have h₆ := (f.comp r).finrank_range_add_finrank_ker
  have h₇ := (f.comp (r - σ • l)).finrank_range_add_finrank_ker
  have h₈ := dualCost f (r - σ • l)
  omega

end Dual

open Polynomial in
theorem ordinaryShift {K I : Type*} [Field K] (σ : K) (p : I → K[X])
    (h : ∀ i, X^64 * p i = C σ * p i) : p = 0 := by
  have nz : (X : K[X])^64 - C σ ≠ 0 := by
    intro bad
    have hc := congrArg (fun v : K[X] => v.coeff 64) (sub_eq_zero.mp bad)
    simp [coeff_X_pow] at hc
  funext i
  exact (mul_eq_zero.mp (show (X^64-C σ)*p i = 0 by
    rw [sub_mul, h, sub_self])).resolve_left nz

theorem repair {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (m : V →ₗ[K] W) (v w : V) (h : m v = m w) :
    v-w ∈ LinearMap.ker m := by
  rw [LinearMap.mem_ker,map_sub,h,sub_self]

theorem cancelPower {R : Type*} [CommRing R] [IsDomain R] {π : R} (hp : Prime π)
    (r : ℕ) (x : R) (hx : ¬π^r ∣ x) (n : ℕ) (y : R)
    (h : π^(n+r) ∣ x*y) : π^n ∣ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add] at h
    have hy := (prime_pow_succ_dvd_mul hp h).resolve_left (fun h₁ =>
      hx (dvd_trans (pow_dvd_pow π (by omega : r ≤ n+r+1)) h₁))
    obtain ⟨z, rfl⟩ := hy
    rw [pow_succ', mul_left_comm x] at h
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih z ((mul_dvd_mul_iff_left hp.ne_zero).mp h))

theorem twoMasks {R : Type*} [CommRing R] [IsDomain R] {π : R} (hp : Prime π)
    (r : ℕ) (a b x y u v : R) (apart : ¬π^r ∣ a-b)
    (left : π^(384+r) ∣ (a*x+u)-(a*y+v)) (right : π^(384+r) ∣ (b*x+u)-(b*y+v)) :
    π^384 ∣ x-y := by
  have h : π^(384+r) ∣ (a-b)*(x-y) := by
    rw [show (a-b)*(x-y) = ((a*x+u)-(a*y+v))-((b*x+u)-(b*y+v)) by ring]
    exact dvd_sub left right
  exact cancelPower hp r (a-b) apart 384 (x-y) h

section Product

variable {K U V W I : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K U] [FiniteDimensional K V]

open Polynomial in
theorem productHalf (f : V →ₗ[K] W) (l r : U →ₗ[K] V) (σ : K)
    (split : ∀ x, ∃ a b, l a + r b = x)
    (embed : W →ₗ[K] (I → K[X])) (inj : Function.Injective embed)
    (shift : ∀ x i, embed (f (r x)) i = X^64 * embed (f (l x)) i) :
    2 * finrank K (LinearMap.range f.dualMap ⊓ LinearMap.ker (r - σ • l).dualMap :
        Submodule K (Dual K V)) ≤ finrank K (LinearMap.range f) := by
  apply pairedCost f l r σ split
  · intro x h
    apply inj
    ext i : 1
    rw [shift,h,map_zero]
    simp
  · intro x h
    apply inj
    rw [map_zero]
    apply ordinaryShift σ
    intro i
    rw [← shift,h,map_smul,Pi.smul_apply,Polynomial.smul_eq_C_mul]

end Product

theorem twoDraws {ι : Type*} (s : Finset ι) (w p good : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    (hg : ∀ i ∈ s, 0 ≤ good i)
    (hit : ∀ i ∈ s, p i^2 ≤ good i + (1/2^129) * p i)
    (bound : ∑ i ∈ s, w i * good i ≤ 1/2^260) :
    ∑ i ∈ s, w i * p i ≤ 1/2^129 + 1/2^130 := by
  apply ResponseLaw.repeatedMass s w p good 1 _ _ (by positivity) (by positivity) hw total hg
  · simpa using hit
  · have eq : ((1:ℝ)/2^130)^(1+1) = 1/2^260 := by
      rw [div_pow, one_pow, ← pow_mul]
    rw [eq]
    exact bound

theorem digitsCount (h : ℕ) (low : 8 ≤ h) (high : h ≤ 11) :
    2 * 22493 + 768*(88-8*h) + 260 < 65535 := by omega

theorem twoPlanes (b j : ℕ) (low : 64*b + 32 ≤ 3*j) (hi : 3*j+1 < 64*(b+1)) :
    3*j/64 = b ∧ (3*j+1)/64 = b ∧ 32 ≤ 3*j%64 ∧ 32 ≤ (3*j+1)%64 := by
  have a : 3*j/64 = b := by omega
  have c : (3*j+1)/64 = b := by omega
  refine ⟨a,c,?_⟩
  rw [Nat.mod_eq_sub_mul_div,Nat.mod_eq_sub_mul_div,a,c]
  omega

theorem outputPositions (k : ℕ) (hk : k < 12) :
    (29*1024 + 16*k - 15808)/128 = if k < 4 then 108 else 109 := by
  split <;> omega

theorem compressionPositions (k j : ℕ) (hk : 108 ≤ k) (hu : k < 110) (hj : j < 8) :
    208 ≤ 8*(k-82)+j ∧ 8*(k-82)+j < 224 := by omega

theorem responseSum {ι : Type*} [Fintype ι] (cost fixed y low image : ι → ℝ) (fee : ℝ)
    (h : ∀ j, cost j ≤ fixed j + 152*(y j)^2 + low j + image j)
    (hc : ∑ j, fixed j ≤ 172644886112) (hy : ∑ j, (y j)^2 ≤ 961000000)
    (hl : ∑ j, low j ≤ 42000000000) (hi : ∑ j, image j ≤ fee) :
    ∑ j, cost j ≤ 360716886112 + fee := by
  have w := sum_le_sum (s := univ) fun j _ => h j
  simp only [sum_add_distrib, ← mul_sum] at w
  linarith only [hc,hy,hl,hi,w]

theorem attempts (p : ℝ) (hp : 0 ≤ p) (cap : p ≤ 509551133967/512000000000) :
    p^4096 ≤ 4/10^9 := by
  have h : (509551133967/512000000000 : ℝ)^64 ≤ 738/1000 := by norm_num
  have small : (738/1000 : ℝ)^64 ≤ 4/10^9 := by norm_num
  rw [show 4096 = 64*64 by rfl, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ hp cap 64).trans h) 64).trans small

theorem twoScores {ι : Type*} [Fintype ι] (mass p charge first second : ι → ℝ)
    (good : ι → Prop) [DecidablePred good]
    (nonneg : ∀ i, 0 ≤ mass i) (total : ∑ i, mass i ≤ 1)
    (prob : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hc : ∀ i, 0 ≤ charge i)
    (baseline : ∀ i, charge i < 1 → first i ≤ 500000000 → p i ≤ 509551133967/512000000000)
    (bonus : ∀ i, charge i < 1 → good i → second i ≤ 500000000 → p i ≤ 509551133967/512000000000) :
    ∑ i, mass i * p i^4096 ≤
      (∑ i, if 500000000 < first i ∧ (¬good i ∨ 500000000 < second i) then mass i else 0)
      + ∑ i, mass i * charge i + 4/10^9 := by
  have per (i : ι) : mass i * p i^4096 ≤
      (if 500000000 < first i ∧ (¬good i ∨ 500000000 < second i) then mass i else 0)
      + mass i * charge i + mass i * (4/10^9) := by
    have hm := nonneg i
    have hpay := mul_nonneg hm (hc i)
    have small := pow_le_one₀ (prob i).1 (prob i).2 (n := 4096)
    have one := mul_le_mul_of_nonneg_left small hm
    split
    · linarith
    · next high =>
      by_cases bill : 1 ≤ charge i
      · have paid := mul_le_mul_of_nonneg_left bill hm
        linarith
      have cap : p i ≤ 509551133967/512000000000 := by
        by_cases score : first i ≤ 500000000
        · exact baseline i (lt_of_not_ge bill) score
        have alt := not_or.mp (fun h => high ⟨lt_of_not_ge score,h⟩)
        exact bonus i (lt_of_not_ge bill) (not_not.mp alt.1) (le_of_not_gt alt.2)
      linarith [mul_le_mul_of_nonneg_left (attempts _ (prob i).1 cap) hm]
  have summed := sum_le_sum (s := univ) fun i _ => per i
  simp only [sum_add_distrib, ← sum_mul] at summed
  exact summed.trans (add_le_add le_rfl (by linarith))

end Ordinary
