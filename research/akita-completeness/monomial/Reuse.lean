import Mathlib

open scoped BigOperators
open Finset

namespace AkitaReuse

variable {I A : Type*} [Fintype I] [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem root_cs (f g : A → ℝ) :
    (𝔼 a, f a * g a) ≤ Real.sqrt (𝔼 a, f a ^ 2) * Real.sqrt (𝔼 a, g a ^ 2) := by
  have h := expect_mul_sq_le_sq_mul_sq univ f g
  have hn : 0 ≤ 𝔼 a, f a ^ 2 := expect_nonneg (fun _ _ => sq_nonneg _)
  rw [← Real.sqrt_mul hn]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

theorem two_factors (f : I → A → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (a b : I) (hab : a ≠ b)
    (fixed : ∀ i, i ≠ a → i ≠ b → ∀ x y, f i x = f i y) :
    (𝔼 x, ∏ i, f i x) ≤ ∏ i, Real.sqrt (𝔼 x, f i x ^ 2) := by
  classical
  let s := (univ.erase a).erase b
  obtain ⟨y⟩ := ‹Nonempty A›
  have rest (i : I) (hi : i ∈ s) := fixed i
    (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  have split (g : I → ℝ) : ∏ i, g i = g a * g b * ∏ i ∈ s, g i := by
    have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
    rw [mul_assoc, show g b * ∏ i ∈ s, g i = ∏ i ∈ univ.erase a, g i from
      mul_prod_erase _ g hb, mul_prod_erase _ g (mem_univ _)]
  have const (x : A) : ∏ i, f i x = f a x * f b x * ∏ i ∈ s, f i y := by
    rw [split (fun i => f i x)]
    exact congrArg _ (prod_congr rfl fun i hi => rest i hi x y)
  have roots : ∏ i ∈ s, Real.sqrt (𝔼 x, f i x ^ 2) = ∏ i ∈ s, f i y := by
    refine prod_congr rfl fun i hi => ?_
    simp only [fun x => rest i hi x y, Fintype.expect_const, Real.sqrt_sq (hf i y)]
  simp only [const, ← expect_mul]
  rw [split (fun i => Real.sqrt (𝔼 x, f i x ^ 2)), roots]
  exact mul_le_mul_of_nonneg_right (root_cs _ _) (prod_nonneg fun _ _ => hf _ _)

omit [Nonempty A] in
theorem head_average {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    (𝔼 x, f x) = 𝔼 t : Fin n → A, 𝔼 a : A, f (Fin.cons a t) := by
  rw [expect_comm, ← expect_product']
  exact Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm _ _
    (fun x => by simp)

def UsesTwice {n : ℕ} (f : I → (Fin n → A) → ℝ) : Prop :=
  ∀ j, ∃ a b, a ≠ b ∧ ∀ i, i ≠ a → i ≠ b → ∀ x y,
    (∀ k, k ≠ j → x k = y k) → f i x = f i y

theorem read_two {n : ℕ} (f : I → (Fin n → A) → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (uses : UsesTwice f) :
    (𝔼 x, ∏ i, f i x) ≤ ∏ i, Real.sqrt (𝔼 x, f i x ^ 2) := by
  induction n with
  | zero =>
    let x : Fin 0 → A := Fin.elim0
    have eq (i : I) (y : Fin 0 → A) : f i y = f i x := congrArg (f i) (Subsingleton.elim _ _)
    simp only [eq, Fintype.expect_const, Real.sqrt_sq (hf _ x), le_refl]
  | succ n ih =>
    let g (i : I) (t : Fin n → A) := Real.sqrt (𝔼 z : A, f i (Fin.cons z t) ^ 2)
    have gs (i : I) (t : Fin n → A) :
        g i t ^ 2 = 𝔼 z : A, f i (Fin.cons z t) ^ 2 :=
      Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
    have gu : UsesTwice g := by
      intro j
      obtain ⟨a,b,hab,h⟩ := uses j.succ
      refine ⟨a,b,hab,?_⟩
      intro i ha hb x y hxy
      unfold g
      apply congrArg Real.sqrt
      apply expect_congr rfl
      intro z _
      apply congrArg (fun w : ℝ => w^2)
      apply h i ha hb
      intro k hk
      cases k using Fin.cases with
      | zero => simp
      | succ k => simpa using hxy k (by simpa using hk)
    calc
      _ = 𝔼 t : Fin n → A, 𝔼 z : A, ∏ i, f i (Fin.cons z t) :=
        head_average (n := n) (A := A) (fun x => ∏ i, f i x)
      _ ≤ 𝔼 t, ∏ i, g i t := by
        apply expect_le_expect
        intro t _
        obtain ⟨a,b,hab,h⟩ := uses 0
        refine two_factors (fun i z => f i (Fin.cons z t)) (fun i _ => hf i _)
          a b hab ?_
        intro i ha hb u v
        apply h i ha hb
        intro k hk
        cases k using Fin.cases with
        | zero => exact False.elim (hk rfl)
        | succ k => simp
      _ ≤ ∏ i, Real.sqrt (𝔼 t, g i t ^ 2) := ih g (fun _ _ => Real.sqrt_nonneg _) gu
      _ = _ := by
        apply prod_congr rfl
        intro i _
        simp only [gs]
        exact congrArg Real.sqrt (head_average (n := n) (A := A) (fun x => f i x ^ 2)).symm

end AkitaReuse
