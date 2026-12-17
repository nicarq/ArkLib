import Mathlib

open Module Finset

namespace AkitaAligned

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem align (k d : ℕ) (hk : k < 42) (hd : d < 6) :
    (6*(k+128)+d)/256 = 3 ∧ (6*(k+128)+d)%256 = 6*k+d := by omega

theorem residualDim (n r : ℕ) (hn : 75 ≤ n) (hr : r ≤ 32) :
    10 ≤ 42-r ∧ 42-r < n-2*r := by omega

theorem pureVector {d : ℕ} (A B : V →ₗ[K] (Fin d → K))
    (sep : ∀ x, A x = 0 → B x = 0 → x = 0) (big : d < finrank K V) :
    ∃ x i, B x = 0 ∧ A x i ≠ 0 := by
  by_contra! h
  have inj : Function.Injective B := by
    intro x y eq
    have zero : B (x-y) = 0 := by rw [map_sub, eq, sub_self]
    exact sub_eq_zero.mp (sep _ (funext fun i => h _ i zero) zero)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simp only [finrank_pi, Fintype.card_fin] at le
  exact (not_lt_of_ge le) big

theorem existsMinor {d : ℕ} (A B : V →ₗ[K] (Fin d → K))
    (sep : ∀ x, A x = 0 → B x = 0 → x = 0) (hd : 2 ≤ d) (big : d < finrank K V) :
    ∃ x i j, A x i * B x j - A x j * B x i ≠ 0 := by
  obtain ⟨p,i,hp,hi⟩ := pureVector A B sep big
  obtain ⟨q,j,hq,hj⟩ := pureVector B A (fun x b a => sep x a b) big
  by_contra! h
  let L : V →ₗ[K] K × K := ((LinearMap.proj j).comp A).prod ((LinearMap.proj i).comp B)
  have trivial : ∀ x, L x = 0 → x = 0 := by
    intro x hx
    have u : A x j = 0 := congrArg Prod.fst hx
    have v : B x i = 0 := congrArg Prod.snd hx
    apply sep
    · funext k
      have t := h (x+q) k j
      simp only [map_add, Pi.add_apply, hq, Pi.zero_apply] at t
      change A x k = 0
      apply (mul_eq_zero.mp (show A x k * B q j = 0 from ?_)).resolve_right hj
      linear_combination t - h x k j + B q k * u
    · funext k
      have t := h (x+p) i k
      simp only [map_add, Pi.add_apply, hp, Pi.zero_apply] at t
      change B x k = 0
      apply (mul_eq_zero.mp (show A p i * B x k = 0 from ?_)).resolve_left hi
      linear_combination t - h x i k + A p k * v
  have inj : Function.Injective L := by
    intro x y eq
    apply sub_eq_zero.mp
    exact trivial _ (by rw [map_sub, eq, sub_self])
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod, finrank_self] at le
  omega

open MvPolynomial
open scoped NNRat

noncomputable def linearForm {n : ℕ} (v : Fin n → K) : MvPolynomial (Fin n) K :=
  ∑ i, C (v i) * X i

theorem degreeLinear {n : ℕ} (v : Fin n → K) : (linearForm v).totalDegree ≤ 1 := by
  unfold linearForm
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

theorem evalLinear {n : ℕ} (u v : Fin n → K) :
    eval u (linearForm v) = ∑ i, v i * u i := by
  simp [linearForm]

theorem maskMinor [DecidableEq K] {n : ℕ} (a b c d : Fin n → K) (S : Finset K)
    (w : Fin n → K)
    (nz : (∑ i, a i*w i)*(∑ i, d i*w i) - (∑ i, b i*w i)*(∑ i, c i*w i) ≠ 0) :
    (#{x ∈ Fintype.piFinset fun _ : Fin n => S |
        (∑ i, a i*x i)*(∑ i, d i*x i) - (∑ i, b i*x i)*(∑ i, c i*x i) = 0} : ℚ≥0) /
        (#S ^ n : ℚ≥0) ≤ 2 / (#S : ℚ≥0) := by
  let P := linearForm a*linearForm d - linearForm b*linearForm c
  have h : P ≠ 0 := by
    intro e
    have h0 := congrArg (eval w) e
    exact nz (by simpa only [P, map_mul, map_sub, evalLinear, map_zero] using h0)
  have degree : P.totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add (degreeLinear a) (degreeLinear d)))
      ((totalDegree_mul _ _).trans (Nat.add_le_add (degreeLinear b) (degreeLinear c))))
  have bound := schwartz_zippel_totalDegree h S
  simp only [P, map_mul, map_sub, evalLinear] at bound
  refine bound.trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast degree) (by positivity)

end AkitaAligned
