import RootTable
import StockSampler
import ExactShell

open Finset AkitaFilter

namespace AkitaOriginal.Stock
attribute [local irreducible] AkitaFilter.shell

private def extend (c : Fin 128 → ℤ) : Vector :=
  fun j => if h : j < 128 then c ⟨j, h⟩ else 0

def rounded (c : Fin 128 → ℤ) : Prop :=
  ∀ k ∈ range 64,
    ((projection (extend c) k false).natAbs + 31) ^ 2 +
    ((projection (extend c) k true).natAbs + 31) ^ 2 ≤ (13 * 2 ^ 48 : ℕ) ^ 2

instance (c : Fin 128 → ℤ) : Decidable (rounded c) := by unfold rounded; infer_instance

theorem rounded_congr {c : Fin 128 → ℤ} {v : Vector} (h : ∀ i : Fin 128, v i.val = c i) :
    rounded c ↔ ∀ k ∈ range 64,
      ((projection v k false).natAbs + 31) ^ 2 +
      ((projection v k true).natAbs + 31) ^ 2 ≤ (13 * 2 ^ 48 : ℕ) ^ 2 := by
  have he (k b) : projection (extend c) k b = projection v k b := by
    unfold projection
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hjv : v j = c ⟨j, hj'⟩ := h ⟨j, hj'⟩
    simp only [extend, hj', ↓reduceDIte, hjv]
  unfold rounded
  simp_rw [he]

private noncomputable def phase (n : ℕ) : ℝ := Real.pi * n / 128

private theorem phase_mod (n : ℕ) :
    phase n = phase (n % 256) + (n / 256 : ℕ) * (2 * Real.pi) := by
  have h : ((n % 256 : ℕ) : ℝ) + 256 * ((n / 256 : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n 256
  unfold phase
  rw [← h]
  ring

private theorem imaginary_index (n : ℕ) :
    Real.cos (phase ((320 - n % 256) % 256)) = Real.sin (phase n) := by
  have h : phase (320 - n % 256) = Real.pi / 2 - phase (n % 256) + 2 * Real.pi := by
    unfold phase
    rw [Nat.cast_sub (by omega : n % 256 ≤ 320)]
    push_cast
    ring
  rw [← Real.cos_add_nat_mul_two_pi _ ((320 - n % 256) / 256), ← phase_mod, h,
    Real.cos_add_two_pi, Real.cos_pi_div_two_sub, phase_mod n, Real.sin_add_nat_mul_two_pi]

private theorem odd_power (k j : ℕ) :
    oddRoot 128 k ^ j = Complex.exp ((phase ((2 * k + 1) * j) : ℂ) * Complex.I) := by
  rw [oddRoot, ← Complex.exp_nat_mul]
  congr 1
  unfold phase
  push_cast
  ring

private def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

private def table (n : ℕ) (b : Bool) : ℤ :=
  (cosTable[if b then (320 - n % 256) % 256 else n % 256]?).getD 0

private theorem table_error (k j : ℕ) (b : Bool) :
    |(table ((2 * k + 1) * j) b : ℝ) - 2 ^ 48 * part b (oddRoot 128 k ^ j)| ≤ 1 := by
  rw [odd_power]
  generalize (2 * k + 1) * j = n
  cases b
  · change |(((cosTable[n % 256]?).getD 0 : ℤ) : ℝ) -
      2 ^ 48 * (Complex.exp ((phase n : ℂ) * Complex.I)).re| ≤ 1
    rw [Complex.exp_ofReal_mul_I_re, phase_mod, Real.cos_add_nat_mul_two_pi]
    exact cosTable_error ⟨n % 256, by omega⟩
  · change |(((cosTable[(320 - n % 256) % 256]?).getD 0 : ℤ) : ℝ) -
      2 ^ 48 * (Complex.exp ((phase n : ℂ) * Complex.I)).im| ≤ 1
    rw [Complex.exp_ofReal_mul_I_im, ← imaginary_index]
    exact cosTable_error ⟨_, Nat.mod_lt _ (by decide)⟩

private theorem part_eval (c : Fin 128 → ℤ) (k : ℕ) (b : Bool) :
    part b (eval c (oddRoot 128 k)) =
      ∑ j : Fin 128, (c j : ℝ) * part b (oddRoot 128 k ^ j.val) := by
  cases b <;> simp [part, eval, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]

private theorem projection_sum (c : Fin 128 → ℤ) (k : ℕ) (b : Bool) :
    (projection (extend c) k b : ℝ) =
      ∑ j : Fin 128, (c j : ℝ) * (table ((2 * k + 1) * j.val) b : ℝ) := by
  unfold projection
  rw [← Fin.sum_univ_eq_sum_range, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [extend, i.isLt, ↓reduceDIte, Fin.eta, Int.cast_mul, table]

private theorem projection_error {c : Fin 128 → ℤ} (hc : IsShell 31 c) (k : ℕ) (b : Bool) :
    |(projection (extend c) k b : ℝ) - 2 ^ 48 * part b (eval c (oddRoot 128 k))| ≤ 31 := by
  rw [projection_sum, part_eval, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs : (∑ i, |(c i : ℝ)|) = 31 := by
    have he : (∑ i, (c i : ℝ) ^ 2) = 31 := by exact_mod_cast hc.energy
    rw [← he]
    refine sum_congr rfl fun i _ => ?_
    rcases hc.1 i with h | h | h <;> norm_num [h]
  rw [← hs]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (2 ^ 48 : ℝ), ← mul_sub, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (table_error _ _ _)

private theorem natAbs_cast (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_abs]
  rw [← Int.cast_natCast, Int.natCast_natAbs]

private theorem padded (a : ℤ) (x : ℝ) (h : |(a : ℝ) - 2 ^ 48 * x| ≤ 31) :
    2 ^ 48 * |x| ≤ ((a.natAbs + 31 : ℕ) : ℝ) ∧
    ((a.natAbs + 31 : ℕ) : ℝ) ≤ 2 ^ 48 * |x| + 62 := by
  rw [Nat.cast_add, natAbs_cast, Nat.cast_ofNat]
  have he : |(2 : ℝ) ^ 48 * x| = 2 ^ 48 * |x| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
  have hu := (abs_abs_sub_abs_le_abs_sub (a : ℝ) (2 ^ 48 * x)).trans h
  rw [he, abs_le] at hu
  constructor <;> linarith

private theorem box_bounds (z : ℂ) (a b : ℤ)
    (ha : |(a : ℝ) - 2 ^ 48 * z.re| ≤ 31) (hb : |(b : ℝ) - 2 ^ 48 * z.im| ≤ 31) :
    let E := (((a.natAbs + 31) ^ 2 + (b.natAbs + 31) ^ 2 : ℕ) : ℝ)
    (2 ^ 48 * ‖z‖) ^ 2 ≤ E ∧ E ≤ (2 ^ 48 * ‖z‖ + 124) ^ 2 := by
  have hp := padded _ _ ha
  have hq := padded _ _ hb
  have he : (2 ^ 48 * |z.re|) ^ 2 + (2 ^ 48 * |z.im|) ^ 2 = (2 ^ 48 * ‖z‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  dsimp only
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  constructor
  · rw [← he]
    exact add_le_add (pow_le_pow_left₀ (by positivity) hp.1 2)
      (pow_le_pow_left₀ (by positivity) hq.1 2)
  · refine (add_le_add (pow_le_pow_left₀ (by positivity) hp.2 2)
      (pow_le_pow_left₀ (by positivity) hq.2 2)).trans ?_
    linarith only [he, Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]

private theorem rounded_of_inner (z : ℂ) (a b : ℤ)
    (ha : |(a : ℝ) - 2 ^ 48 * z.re| ≤ 31) (hb : |(b : ℝ) - 2 ^ 48 * z.im| ≤ 31)
    (hz : ‖z‖ < innerRadius) :
    (a.natAbs + 31) ^ 2 + (b.natAbs + 31) ^ 2 ≤ (13 * 2 ^ 48 : ℕ) ^ 2 := by
  have h : 2 ^ 48 * ‖z‖ + 124 ≤ 13 * 2 ^ 48 := by unfold innerRadius at hz; linarith
  have hu := (box_bounds z a b ha hb).2.trans (pow_le_pow_left₀ (by positivity) h 2)
  exact_mod_cast hu

private theorem outer_of_rounded (z : ℂ) (a b : ℤ)
    (ha : |(a : ℝ) - 2 ^ 48 * z.re| ≤ 31) (hb : |(b : ℝ) - 2 ^ 48 * z.im| ≤ 31)
    (hr : (a.natAbs + 31) ^ 2 + (b.natAbs + 31) ^ 2 ≤ (13 * 2 ^ 48 : ℕ) ^ 2) :
    ‖z‖ ≤ 13 := by
  have hu : (2 ^ 48 * ‖z‖) ^ 2 ≤ (13 * 2 ^ 48 : ℝ) ^ 2 :=
    (box_bounds z a b ha hb).1.trans (by exact_mod_cast hr)
  have h := le_of_sq_le_sq hu (by positivity)
  linarith

private theorem mirror (k : ℕ) (hk : k < 128) :
    oddRoot 128 (127 - k) = (starRingEnd ℂ) (oddRoot 128 k) := by
  unfold oddRoot
  rw [← Complex.exp_conj]
  conv_rhs => rw [← Complex.exp_periodic _]
  congr 1
  rw [Nat.cast_sub (by omega : k ≤ 127)]
  simp only [map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, map_ofNat]
  push_cast
  ring

theorem inner_rounded {c : Fin 128 → ℤ} (hc : c ∈ innerSet 128) : rounded c := by
  rw [innerSet, AkitaFilter.inner, mem_level] at hc
  intro k _
  exact rounded_of_inner _ _ _ (projection_error hc.1 k false) (projection_error hc.1 k true)
    (hc.2 _ (oddRoot_pow k))

theorem rounded_outer {c : Fin 128 → ℤ} (hc : c ∈ shell 128 31) (hr : rounded c) :
    c ∈ outerSet 128 := by
  have hs := mem_shell.mp hc
  have h (k : ℕ) (hk : k < 64) : ‖eval c (oddRoot 128 k)‖ ≤ 13 :=
    outer_of_rounded _ _ _ (projection_error hs k false) (projection_error hs k true)
      (hr k (mem_range.mpr hk))
  rw [outerSet, outer, mem_level, spectral_iff]
  refine ⟨hs, fun i => ?_⟩
  by_cases hi : i.val < 64
  · exact h _ hi
  · have hm := h (127 - i.val) (by omega)
    rw [mirror i.val i.isLt, eval_conj, Complex.norm_conj] at hm
    exact hm

private theorem filter_sandwich {d : ℕ} [NeZero d] (p : (Fin d → ℤ) → Prop) [DecidablePred p]
    (h₁ : ∀ {c}, c ∈ innerSet d → p c)
    (h₂ : ∀ {c}, c ∈ shell d 31 → p c → c ∈ outerSet d) :
    Sandwich ((shell d 31).filter p) where
  inner_subset := by
    intro c hc
    refine mem_filter.mpr ⟨?_, h₁ hc⟩
    rw [innerSet, AkitaFilter.inner, mem_level] at hc
    exact mem_shell.mpr hc.1
  subset_outer := fun _ hc => h₂ (mem_filter.mp hc).1 (mem_filter.mp hc).2

theorem rounded_sandwich : Sandwich ((shell 128 31).filter rounded) :=
  filter_sandwich rounded inner_rounded rounded_outer

end AkitaOriginal.Stock
