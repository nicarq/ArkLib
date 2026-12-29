import PoolMean

open Finset EarlyRows
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

theorem rectangular_sum (a b : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (a * b), f i = ∑ i : Fin a, ∑ j : Fin b, f (i.val * b + j.val) := by
  have h (c : ℕ) :
      ∑ i ∈ range (c * b), f i = ∑ i ∈ range c, ∑ j ∈ range b, f (i * b + j) := by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  rw [h, sum_range]
  exact sum_congr rfl fun _ _ => sum_range _

def sourceCell (x : Vector) (cols : ℕ) (r p : ℕ) (j : Fin 128) : ℤ :=
  x (r * (cols * 128) + (p * 128 + j.val))

def twistCell (x : Vector) (cols r p : ℕ) (k j : Fin 128) : ℝ :=
  (tw (sourceCell x cols r p) k j : ℝ)

theorem response_grid {s : Level} (hd : s.degree = 128) (hc : s.carrier = 128)
    (x : Vector) (ρ : Fin s.blocks → ↥core) (p : Fin s.columns) (k : Fin 128) :
    (response s x (asMask (tupleRows ρ)) (p.val * 128 + k.val) : ℝ) =
    ∑ r : Fin s.blocks, rowDot (twistCell x s.columns r.val p.val k) (ρ r) := by
  have hk := k.isLt
  have hdiv : (p.val * 128 + k.val) / 128 = p.val := by omega
  have hmod : (p.val * 128 + k.val) % 128 = k.val := by omega
  unfold response
  simp only [hd, hdiv, hmod, sum_range, Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [product_eq _ _ k, negMul_eq, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc' : (fun j : Fin 128 => segment (block s x r.val) (p.val * 128) j.val) =
      sourceCell x s.columns r.val p.val := by
    funext j
    simp only [sourceCell,block,segment,hd,Nat.mul_assoc]
  rw [hc']
  simp [twistCell, expanded, hd, hc, asMask, tupleRows, r.isLt, i.isLt, Nat.mod_one, mul_comm]

theorem response_second {s : Level} (hd : s.degree = 128) (hc : s.carrier = 128)
    (x : Vector) (p : Fin s.columns) (k : Fin 128) :
    mean (fun ρ : Fin s.blocks → ↥core =>
      (response s x (asMask (tupleRows ρ)) (p.val * 128 + k.val) : ℝ) ^ 2) =
    ∑ r : Fin s.blocks, 31 / 128 * ∑ j, (sourceCell x s.columns r.val p.val j : ℝ) ^ 2 := by
  simp only [response_grid hd hc]
  rw [mean_independent_sq (fun r : Fin s.blocks => rowDot (twistCell x s.columns r.val p.val k))
    (fun _ => rowDot_mean _)]
  refine sum_congr rfl fun r _ => ?_
  rw [rowDot_second]
  exact congrArg ((31 / 128 : ℝ) * ·)
    (sum_tw _ k (fun z => (z : ℝ) ^ 2) (by intro z; simp))

theorem source_grid (s : Level) (x : Vector) :
    (energy (s.blocks * s.columns * 128) x : ℝ) =
      ∑ r : Fin s.blocks, ∑ p : Fin s.columns, ∑ j : Fin 128,
        (sourceCell x s.columns r.val p.val j : ℝ) ^ 2 := by
  unfold energy
  simp only [Int.cast_sum, Int.cast_pow, Nat.mul_assoc]
  rw [rectangular_sum]
  refine sum_congr rfl fun r _ => ?_
  simpa only [sum_range, sourceCell] using
    rectangular_sum s.columns 128 (fun j => (x (r.val * (s.columns * 128) + j) : ℝ) ^ 2)

theorem response_energy {s : Level} (hd : s.degree = 128) (hc : s.carrier = 128)
    (x : Vector) :
    mean (fun ρ : Fin s.blocks → ↥core =>
      (energy (s.columns * 128) (response s x (asMask (tupleRows ρ))) : ℝ)) =
      31 * (energy (s.blocks * s.columns * 128) x : ℝ) := by
  rw [source_grid]
  simp only [energy, Int.cast_sum,Int.cast_pow, rectangular_sum s.columns 128]
  rw [mean_sum_finite (fun p : Fin s.columns => fun ρ : Fin s.blocks → ↥core =>
    ∑ k : Fin 128, (response s x (asMask (tupleRows ρ)) (p.val * 128 + k.val) : ℝ) ^ 2)]
  rw [sum_comm (s := (univ : Finset (Fin s.blocks))), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mean_sum_finite (fun k : Fin 128 => fun ρ : Fin s.blocks → ↥core =>
      (response s x (asMask (tupleRows ρ)) (p.val * 128 + k.val) : ℝ) ^ 2)]
  simp only [response_second hd hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  push_cast
  ring

theorem centered_mean (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6) (x : Vector) :
    mean (fun ρ : InnerTrials h => centered h x (innerMask h ρ)) = 0 := by
  have hd : (level h).degree = 128 := by rcases hh with rfl | rfl | rfl <;> rfl
  have hc : (level h).carrier = 128 := by rcases hh with rfl | rfl | rfl <;> rfl
  unfold centered innerMask size sourceNorm
  rw [mean_sub, mean_const, response_energy hd hc, sub_self]

end AkitaOriginal.Stock
