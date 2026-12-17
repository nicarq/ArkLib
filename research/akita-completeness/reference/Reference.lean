import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

open Finset
namespace AkitaReference

theorem pairEnergy (x y : ℤ) :
    (x+y)^2 + (y-x)^2 = 2*(x^2+y^2) := by ring

theorem bitEnergy (x y : ℤ) (hx : x = 0 ∨ x = -1) (hy : y = 0 ∨ y = -1) :
    (x+y)^2 + (y-x)^2 ≤ 4 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

theorem sameBand (u d : ℕ) (hd : d < 8) :
    (3312 + 8*u + d) % 512 / 16 = (207 + u/2) % 32 := by omega

theorem distinctOutputs (u v : ℕ) (hu : u < 300) (hv : v < 300)
    (h : (207 + u/2) % 32 = (207 + v/2) % 32) (ha : u%10 = v%10) :
    u = v := by
  have hp : u%2 = v%2 := by omega
  have hmod : u%64 = v%64 := by omega
  omega

variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem sumBound (k : ℕ) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (price : I → Ω → ℝ) (cap : I → ℝ)
    (hn : ∀ i ω, 0 ≤ price i ω) (hp : ∀ i, 0 < cap i)
    (ht : 0 < ∑ i, cap i)
    (hb : ∀ i, ∑ ω, μ ω * price i ω ^ k ≤ cap i ^ k) :
    ∑ ω, μ ω * (∑ i, price i ω)^k ≤ (∑ i, cap i)^k := by
  let t := ∑ i, cap i
  have ht' : 0 < t := ht
  let w (i : I) := cap i / t
  have hw (i : I) : 0 ≤ w i := div_nonneg (hp i).le ht'.le
  have total : ∑ i, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self ht'.ne'
  have point (ω : Ω) :
      ((∑ i, price i ω)/t)^k ≤ ∑ i, w i * (price i ω / cap i)^k := by
    have h := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := univ)
      (p := fun i => price i ω / cap i) (fun i _ => hw i) total
      (fun i _ => div_nonneg (hn i ω) (hp i).le)
    simp only [smul_eq_mul] at h
    convert h using 2
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold w
    have ne := (hp i).ne'
    field_simp
  have normalized (i : I) : ∑ ω, μ ω * (price i ω / cap i)^k ≤ 1 := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← sum_div, div_le_one (pow_pos (hp i) _)]
    exact hb i
  have combined : ∑ ω, μ ω * ((∑ i, price i ω)/t)^k ≤ 1 := by
    calc
      _ ≤ ∑ ω, μ ω * ∑ i, w i * (price i ω / cap i)^k :=
        sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (point ω) (hμ ω))
      _ = ∑ i, w i * ∑ ω, μ ω * (price i ω / cap i)^k := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
        ring
      _ ≤ ∑ i, w i := sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (normalized i)
      _ = 1 := total
  simp_rw [div_pow, ← mul_div_assoc] at combined
  rw [← sum_div, div_le_one (pow_pos ht' _)] at combined
  exact combined

theorem reachedRetries (k n : ℕ) (hkn : k ≤ n) (μ q b : Ω → ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hq : ∀ ω, 0 ≤ q ω ∧ q ω ≤ 1)
    (hb : ∀ ω, q ω ≤ b ω) :
    ∑ ω, μ ω * q ω ^ n ≤ ∑ ω, μ ω * b ω ^ k := by
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
  exact (pow_le_pow_of_le_one (hq ω).1 (hq ω).2 hkn).trans
    (pow_le_pow_left₀ (hq ω).1 (hb ω) k)

end AkitaReference
