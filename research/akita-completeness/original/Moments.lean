import First
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

noncomputable section

namespace AkitaOriginal.Stock

variable {Ω ι : Type} [Fintype Ω]

private theorem mean_sum (s : Finset ι) (f : ι → Ω → ℝ) :
    mean (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean (f i) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

def partialSum (X : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : ℝ := ∑ i ∈ s, X i ω

def moment (Y : Ω → ℝ) (k : ℕ) := mean (fun ω => Y ω ^ k)

/-- It suffices to factor a single power against the power of the sum of any other terms. -/
def Splits (X : ι → Ω → ℝ) (k : ℕ) : Prop :=
  ∀ i (s : Finset ι), i ∉ s → ∀ u v : ℕ, u + v ≤ k →
    mean (fun ω => X i ω ^ u * partialSum X s ω ^ v) =
      moment (X i) u * moment (partialSum X s) v

private theorem moment_expand (X : ι → Ω → ℝ) (s : Finset ι) (i : ι) (hi : i ∈ s)
    (m k : ℕ) (hm : m + 1 ≤ k) (hc : ∀ j, mean (X j) = 0) (hs : Splits X k) :
    mean (fun ω => X i ω * partialSum X s ω ^ m) =
      ∑ j ∈ range m, (m.choose (j + 1) : ℝ) * (moment (X i) (j + 2) *
        moment (partialSum X (s.erase i)) (m - (j + 1))) := by
  let Y := partialSum X (s.erase i)
  have h : (fun ω => X i ω * partialSum X s ω ^ m) = fun ω =>
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (X i ω ^ (j + 1) * Y ω ^ (m - j)) := by
    funext ω
    have he : partialSum X s ω = X i ω + Y ω :=
      (Finset.add_sum_erase s (fun b => X b ω) hi).symm
    rw [he, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [h, mean_sum (range (m + 1)) (fun j ω =>
    (m.choose j : ℝ) * (X i ω ^ (j + 1) * Y ω ^ (m - j)))]
  have hfac (j : ℕ) (hj : j ∈ range (m + 1)) :
      mean (fun ω => (m.choose j : ℝ) * (X i ω ^ (j + 1) * Y ω ^ (m - j))) =
      (m.choose j : ℝ) * (moment (X i) (j + 1) * moment Y (m - j)) := by
    rw [mean_scale]
    have := Finset.mem_range.mp hj
    exact congrArg ((m.choose j : ℝ) * ·)
      (hs i _ (Finset.notMem_erase i s) _ _ (by omega))
  rw [Finset.sum_congr rfl hfac, Finset.sum_range_succ']
  have h1 : moment (X i) 1 = 0 := by simpa [moment] using hc i
  simp only [Nat.zero_add, h1, zero_mul, mul_zero, add_zero]
  rfl

private theorem moment_at (X : Ω → ℝ) (B : ℝ) (hb : ∀ ω, |X ω| ≤ B) (n : ℕ) :
    |moment X (n + 2)| ≤ moment X 2 * B ^ n := by
  unfold moment mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card Ω : ℝ)⁻¹),
    abs_pow, pow_add, sq_abs]
  rw [mul_comm (|X i| ^ n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb i) n)
    (by positivity)

def stepMoment (U : ℕ → ℝ) (B : ℝ) (m : ℕ) :=
  ∑ j ∈ range m, (m.choose (j + 1) : ℝ) * (B ^ j * U (m - (j + 1)))

theorem moment_bound [Nonempty Ω] (X : ι → Ω → ℝ) {k : ℕ} {B V : ℝ} (U : ℕ → ℝ)
    (hc : ∀ i, mean (X i) = 0) (hs : Splits X k)
    (hb : ∀ i ω, |X i ω| ≤ B) (hb₀ : 0 ≤ B)
    (hv : ∀ s, ∑ i ∈ s, moment (X i) 2 ≤ V)
    (hu : ∀ n, 0 ≤ U n) (hu₀ : 1 ≤ U 0)
    (step : ∀ m, m + 1 ≤ k → V * stepMoment U B m ≤ U (m + 1))
    (s : Finset ι) (n : ℕ) (hn : n ≤ k) :
    |moment (partialSum X s) n| ≤ U n := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => simpa [moment, mean_const] using hu₀
    | succ m =>
      have expansion : moment (partialSum X s) (m + 1) =
          ∑ i ∈ s, mean (fun ω => X i ω * partialSum X s ω ^ m) := by
        rw [← mean_sum s (fun i ω => X i ω * partialSum X s ω ^ m)]
        simp only [moment, pow_succ', ← Finset.sum_mul, partialSum]
      rw [expansion]
      have hstep : 0 ≤ stepMoment U B m :=
        Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg hb₀ _) (hu _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        (le_trans ?_ ((mul_le_mul_of_nonneg_right (hv s) hstep).trans (step m hn)))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [moment_expand X s i hi m k hn hc hs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [stepMoment, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m.choose (j + 1) : ℝ))]
      have ht := ih (m - (j + 1)) (by omega) (s.erase i) (by omega)
      have hp := mul_le_mul (moment_at (X i) B (hb i) j) ht
        (abs_nonneg _) (le_trans (abs_nonneg _) (moment_at (X i) B (hb i) j))
      apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (m.choose (j + 1) : ℝ))).trans
      exact le_of_eq (by ring)

theorem even_tail (Y : Ω → ℝ) {n : ℕ} (he : Even n) {t : ℝ} (ht : 0 < t) {u : ℝ}
    (hu : |moment Y n| ≤ u) :
    mean (fun ω => if t ≤ Y ω then 1 else 0) ≤ u / t ^ n := by
  apply (le_div_iff₀ (pow_pos ht n)).mpr
  rw [mul_comm, ← mean_scale]
  refine le_trans ?_ ((le_abs_self _).trans hu)
  unfold moment
  apply mean_mono
  intro ω
  split
  · rw [mul_one]
    exact pow_le_pow_left₀ ht.le (by assumption) _
  · rw [mul_zero]
    exact he.pow_nonneg _

end AkitaOriginal.Stock
