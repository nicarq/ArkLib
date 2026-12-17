import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

open Finset

namespace AkitaOpenings

section Endpoint

variable {K : Type*} [Field K] [Fintype K]

theorem affineCancellation (χ : K → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (nontrivial : ∃ t, χ t ≠ 1) (a b : K) (ha : a ≠ 0) :
    ∑ x, χ (a*x+b) = 0 := by
  obtain ⟨t, ht⟩ := nontrivial
  have h : (∑ x, χ (a*x+b)) * χ t = ∑ x, χ (a*x+b) := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (t/a)) _ _ fun x => ?_
    change χ (a*x+b) * χ t = χ (a*(x+t/a)+b)
    rw [← hχ, mul_add, mul_div_cancel₀ t ha]
    congr 1
    ring
  exact (mul_eq_zero.mp (show (∑ x, χ (a*x+b)) * (χ t - 1) = 0 by
    rw [mul_sub, mul_one, h, sub_self])).resolve_right (sub_ne_zero.mpr ht)

theorem biasFromSlopes {ι : Type*} [Fintype ι] [DecidableEq K]
    (χ : K → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (nontrivial : ∃ t, χ t ≠ 1) (unit : ∀ t, ‖χ t‖ = 1) (a b : ι → K) :
    ‖∑ i, ∑ x, χ (a i*x+b i)‖ ≤
      ((univ.filter fun i => a i = 0).card : ℝ) * Fintype.card K := by
  have h : (∑ i, ∑ x, χ (a i*x+b i)) =
      ∑ i ∈ univ.filter (fun i => a i = 0), ∑ x, χ (a i*x+b i) := by
    symm
    exact sum_subset (filter_subset _ _) fun i hi hni =>
      affineCancellation χ hχ nontrivial _ _ (fun he => hni (mem_filter.mpr ⟨hi, he⟩))
  rw [h]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (sum_le_sum fun i _ => norm_sum_le _ _) ?_
  simp [unit]

theorem fieldFunctional {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (τ f : Module.Dual F L) (ht : ∃ y, τ y ≠ 0) :
    ∃ a : L, ∀ x : L, f x = τ (a * x) := by
  let T : L →ₗ[F] Module.Dual F L :=
    (LinearMap.llcomp F L L F τ).comp (LinearMap.mul F L)
  have applyT (a x : L) : T a x = τ (a*x) := by
    simp only [T, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mul_apply']
  have hinj : Function.Injective T := by
    intro a b h
    by_contra hne
    obtain ⟨y, hy⟩ := ht
    let x := y / (a-b)
    have hz : τ (a*x) = τ (b*x) := by rw [← applyT, ← applyT, h]
    have eq : (a-b)*x = y := mul_div_cancel₀ y (sub_ne_zero.mpr hne)
    apply hy
    rw [← eq, sub_mul, map_sub, hz, sub_self]
  have hsur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) (by simp)).mp hinj
  obtain ⟨a, ha⟩ := hsur f
  exact ⟨a, fun x => by rw [← ha, applyT]⟩

theorem slopeCount [DecidableEq K] (p : MvPolynomial (Fin 9) K)
    (hp : p ≠ 0) (hd : p.totalDegree ≤ 9) :
    (univ.filter fun x : Fin 9 → K => MvPolynomial.eval x p = 0).card * Fintype.card K ≤
      9 * (Fintype.card K)^9 := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset K)
  rw [card_univ, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have he : Fintype.piFinset (fun _ : Fin 9 => (univ : Finset K)) = univ := by
    ext f
    simp
  rw [he] at h
  refine le_trans ?_ (Nat.mul_le_mul_right ((Fintype.card K)^9) hd)
  exact_mod_cast h

theorem endpointBias [DecidableEq K] (χ : K → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (nontrivial : ∃ t, χ t ≠ 1) (unit : ∀ t, ‖χ t‖ = 1)
    (p : MvPolynomial (Fin 9) K) (hp : p ≠ 0) (hd : p.totalDegree ≤ 9)
    (b : (Fin 9 → K) → K) :
    ‖∑ i : Fin 9 → K, ∑ x, χ (MvPolynomial.eval i p*x+b i)‖ ≤
      9 * (Fintype.card K : ℝ)^9 := by
  refine (biasFromSlopes χ hχ nontrivial unit (fun i => MvPolynomial.eval i p) b).trans ?_
  exact_mod_cast slopeCount p hp hd

end Endpoint

theorem activeEdge {F K ι : Type*} [Mul K] [DecidableEq ι]
    (vertex : Finset ι → K) (test : K → F) (direction : K)
    (s : Finset ι) (gap : test (vertex s * direction) ≠ test (vertex ∅ * direction)) :
    ∃ i t, i ∉ t ∧ vertex (insert i t) ≠ vertex t := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (gap rfl)
  | @insert i t hi ih =>
    by_cases h : vertex (insert i t) = vertex t
    · rw [h] at gap
      exact ih gap
    · exact ⟨i,t,hi,h⟩

theorem fixedCoordinate {F K V ι : Type*} [Field F] [Field K] [AddCommGroup V]
    [Module K V] [Module F V] [Fintype ι]
    (s : ι → V) (base : V) (w : ι → K) (f : V →ₗ[F] F)
    (fixed : ∀ i (a : K), f (a • (s i - base)) = 0) (total : ∑ i, w i = 1) :
    f (∑ i, w i • s i) = f base := by
  have h : ∀ i, f (w i • s i) = f (w i • base) := by
    intro i
    simpa only [smul_sub, map_sub, sub_eq_zero] using fixed i (w i)
  rw [map_sum, sum_congr rfl (fun i _ => h i), ← map_sum, ← Finset.sum_smul, total, one_smul]

theorem sixJensen {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (s : ℝ)
    (hs : s ≤ ∑ i, w i * x i) :
    (max 0 s)^6 ≤ ∑ i, w i * (x i)^6 := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (show Even 6 by decide)).map_sum_le
    (p := x) (fun i _ => hw i) total (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rcases le_total 0 s with h0 | h0
  · rw [max_eq_right h0]
    exact le_trans (pow_le_pow_left₀ h0 hs _) h
  · rw [max_eq_left h0, zero_pow (by decide : 6 ≠ 0)]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (Even.pow_nonneg (by decide) _)

theorem fillMissing {α ι : Type*} [Fintype α] [Fintype ι]
    (w : α → ℝ) (x : α → ι → ℝ) (d : ι → ℝ) (t : ℝ)
    (hw : ∀ a, 0 ≤ w a) (total : ∑ a, w a = 1)
    (center : ∀ i, ∑ a, w a * x a i = d i) :
    (max 0 ((∑ i, (d i)^2) - t))^6 ≤ ∑ a, w a * ((∑ i, (x a i)^2) - t)^6 := by
  apply sixJensen w (fun a => (∑ i, (x a i)^2) - t) hw total
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset α))]
  apply sub_le_sub_right
  apply sum_le_sum
  intro i _
  have h := (Even.convexOn_pow (𝕜 := ℝ) (show Even 2 by decide)).map_sum_le
    (p := fun a => x a i) (fun a _ => hw a) total (fun a _ => Set.mem_univ _)
  simpa only [smul_eq_mul, center] using h

theorem excessCell (actual proxy d baseline : ℝ) (cost : actual ≤ proxy + d) :
    (max 0 (actual - baseline))^2 ≤ (5/2 : ℝ) * (max 0 (proxy - baseline))^2 +
      (5/3 : ℝ) * d^2 := by
  let p := max 0 (proxy - baseline)
  have h : max 0 (actual - baseline) ≤ p + |d| := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
    · have h₁ : proxy - baseline ≤ p := le_max_right _ _
      linarith [le_abs_self d]
  refine le_trans (pow_le_pow_left₀ (le_max_left _ _) h 2) ?_
  change (p + |d|)^2 ≤ (5/2 : ℝ)*p^2 + (5/3 : ℝ)*d^2
  nlinarith [sq_nonneg (3*p-2*|d|), sq_abs d]

theorem excessSum {ι : Type*} [Fintype ι] (a p d b : ι → ℝ)
    (cost : ∀ i, a i ≤ p i + d i)
    (proxy : ∑ i, (max 0 (p i - b i))^2 ≤ 14000^2)
    (noise : ∑ i, (d i)^2 ≤ 21000^2) :
    ∑ i, (max 0 (a i - b i))^2 ≤ 35000^2 := by
  refine le_trans (sum_le_sum fun i _ => excessCell _ _ _ (b i) (cost i)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith

theorem splitExcess {ι : Type*} [Fintype ι] (a p d b : ι → ℝ)
    (outside : ℝ) (cost : ∀ i, a i ≤ p i + d i)
    (proxy : 5 * (∑ i, (max 0 (p i - b i))^2) + 2*outside ≤ 980000000)
    (noise : ∑ i, (d i)^2 ≤ 21000^2) :
    (∑ i, (max 0 (a i - b i))^2) + outside ≤ 35000^2 := by
  have h := sum_le_sum (s := univ) fun i _ => excessCell _ _ _ (b i) (cost i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith

theorem scalarRange (actual proxy baseline d outside : ℝ)
    (cost : actual ≤ proxy + d) (hd : d ≤ 9520)
    (bound : 5 * (max 0 (proxy - baseline))^2 + 2*outside ≤ 980000000)
    (pos : 0 ≤ outside) : actual - baseline ≤ 23520 := by
  have h : max 0 (proxy - baseline) ≤ 14000 := by
    nlinarith
  linarith [le_max_right 0 (proxy-baseline)]

theorem rowBudget (s : Fin 30 → ℝ) (hit : 21000^2 < ∑ i, s i) :
    (13100000 : ℝ)^6 ≤ ∑ i, (1/30 : ℝ) * (max 0 (s i - 1600000))^6 := by
  have upper : ∑ i, s i - 30 * 1600000 ≤ ∑ i, max 0 (s i - 1600000) := by
    have h := sum_le_sum (s := univ) fun i _ => le_max_right (0 : ℝ) (s i - 1600000)
    simpa only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using h
  have h := sixJensen (fun _ : Fin 30 => (1/30 : ℝ)) (fun i => max 0 (s i - 1600000))
    (fun _ => by norm_num) (by norm_num) 13100000 (by rw [← mul_sum]; linarith)
  rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 13100000)] at h
  exact h

theorem positivePair (x y t : ℝ) :
    234 * (max 0 (x+y))^2 ≤
      403 * (max 0 (x-t))^2 + 558 * (max 0 (y+t))^2 := by
  let a := max 0 (x-t)
  let b := max 0 (y+t)
  have h : max 0 (x+y) ≤ a+b := by
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    change x+y ≤ max 0 (x-t) + max 0 (y+t)
    linarith [le_max_right 0 (x-t), le_max_right 0 (y+t)]
  have hsq := pow_le_pow_left₀ (le_max_left 0 (x+y)) h 2
  change 234 * (max 0 (x+y))^2 ≤ 403*a^2 + 558*b^2
  nlinarith [sq_nonneg (13*a-18*b)]

theorem separateBudgets {ι : Type*} [Fintype ι] (w x y t : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (images : ∑ i, w i * (max 0 (x i - t i))^2 ≤ 18000^2)
    (responses : ∑ i, w i * (max 0 (y i + t i))^2 ≤ 13000^2) :
    ∑ i, w i * (max 0 (x i + y i))^2 ≤ 961000000 := by
  have point (i : ι) : 234 * (w i * (max 0 (x i + y i))^2) ≤
      403 * (w i * (max 0 (x i - t i))^2) + 558 * (w i * (max 0 (y i + t i))^2) := by
    have h := mul_le_mul_of_nonneg_left (positivePair (x i) (y i) (t i)) (hw i)
    linarith
  have h := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  linarith

end AkitaOpenings
