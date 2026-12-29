import PoolPrices

open Finset
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock

private theorem decompose_zero (b n w : ℕ) (hb : 2 ≤ b) :
    decompose b n w 0 = 0 := by
  have h : (0:ℤ) ≤ ((b / 2 : ℕ) : ℤ) - 1 := by omega
  have hh : ((b / 2 : ℕ) : ℤ) < b := by omega
  have hc : (0:ℤ) ≤ ((b / 2 : ℕ) : ℤ) := by omega
  have hz : representative b n 0 = 0 := by
    have hs : (0:ℤ) ≤ ∑ j ∈ range n, ((b / 2 : ℕ) - 1 : ℤ) * (b : ℤ) ^ j :=
      sum_nonneg fun _ _ => mul_nonneg h (by positivity)
    unfold representative field
    rw [Int.zero_emod, ite_eq_left (le_min (by positivity) hs)]
  have hi (j : ℕ) : ((fun z : ℤ => (z + ((b / 2 : ℕ) : ℤ)) / (b : ℤ))^[j]) 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, zero_add, Int.ediv_eq_zero_of_lt hc hh]
  funext i
  simp only [decompose, Pi.zero_apply, hz, digit, hi, zero_add, Int.emod_eq_of_lt hc hh, sub_self]

private theorem segment_zero (i : ℕ) : segment 0 i = 0 := rfl
private theorem formal_zero (d : ℕ) (x : Vector) : formal d x 0 = 0 := by
  funext i; simp [formal]
private theorem reduced_zero (d : ℕ) : reduced d 0 = 0 := by
  funext i; simp [reduced]
private theorem product_zero (u : Tape) (d c r : ℕ) : productRows u d c r 0 = 0 := by
  funext i; simp [productRows, segment_zero, formal_zero]
private theorem block_zero (s : Level) (b : ℕ) : block s 0 b = 0 := rfl
private theorem response_zero (s : Level) (m : Mask) : response s 0 m = 0 := by
  funext i; simp [response, block_zero, segment_zero, formal_zero, reduced_zero]
private theorem early_zero (s : Level) (p : Point) : openingEarly s p 0 = 0 := by
  funext i; simp [openingEarly,block_zero]
private theorem trace_zero (s : Level) (p : Point) : openingTrace s p 0 = 0 := by
  funext i; simp [openingTrace,block_zero,segment_zero,formal_zero,reduced_zero]
private theorem image_zero (u : Tape) (s : Level) : images u s 0 = 0 := by
  funext i; simp [images, matrix, block_zero, product_zero, reduced_zero]
private theorem cat_zero (n : ℕ) (l : Pieces) : concat l = 0 → concat ((n,0)::l) = 0 := by
  intro h; funext i; simp [concat,h]
private theorem bits_zero (n : ℕ) : negBits n 0 = 0 := by
  funext i; simp [negBits,field]
private theorem pack_zero : pack 0 = 0 := by
  funext i; simp [pack]
private theorem outer_zero (u : Tape) (s : Level) : outerProduct u s 0 = 0 := by
  funext i
  simp only [outerProduct, segment_zero, cat_zero _ [] (by rfl), product_zero]
  rfl

private theorem consistency_zero (s : Level) (m : Mask) : consistency s 0 m = 0 := by
  funext i; simp [consistency, segment_zero, formal_zero]
private theorem a_zero (u : Tape) (s : Level) (m : Mask) : aQuotient u s 0 0 m = 0 := by
  funext i; simp [aQuotient, segment_zero, formal_zero, product_zero]

private theorem upper_zero (d : ℕ) : upper d 0 = 0 := rfl
private theorem outputs_zero (d : ℕ) : outputs d 0 = 0 := by
  funext i; simp only [outputs,Pi.zero_apply,reduced_zero]

theorem next_zero (u : Tape) (s : Level) (p : Point) (m : Mask) (hb : 2 ≤ s.radix) :
    next u s p 0 m = 0 := by
  have hz (d : ℕ) := decompose_zero s.radix s.planes d hb
  have hz' := decompose_zero s.radix s.responsePlanes s.degree hb
  have hn : concat [] = 0 := rfl
  have hzfun : (fun _ : ℕ => (0 : Vector)) = 0 := rfl
  have ht : concat (foldParts u s p 0 m) = 0 := by
    simp only [foldParts, response_zero, image_zero, trace_zero, early_zero, ite_self, hz, hz',
      suffix, consistency_zero, a_zero, outer_zero, product_zero, compressed, compression,
      hzfun, upper_zero, outputs_zero, quotient, bits_zero, segment_zero, reduced_zero]
    split_ifs <;> simp only [List.cons_append, List.nil_append] <;> repeat' apply cat_zero
    all_goals exact hn
  simp [next, ht, pack_zero]

def zeroTable : Coefficients := fun _ => ⟨0, by decide⟩

theorem native_zero : native zeroTable = 0 := by
  have h : @words 1073741824 zeroTable = 0 := by
    funext i; simp [words,zeroTable]
  exact (congrArg (decompose 128 5 2048) h).trans (decompose_zero _ _ _ (by decide))

theorem reached_zero (r : Query) (ω : Coins) (n : ℕ) (x : Vector)
    (h : reached zeroTable r ω n = some x) : x = 0 := by
  induction n generalizing x with
  | zero => simpa [reached,native_zero,eq_comm] using h
  | succ n ih =>
    rw [reached] at h
    cases hw : reached zeroTable r ω n with
    | none => simp [hw] at h
    | some y =>
      have hy := ih y hw
      rw [hw,hy] at h
      simp only at h
      split at h
      · rename_i hn
        cases he : first 0 (ω.2.2 ⟨n,Nat.lt_succ_of_lt hn⟩) with
        | none => simp [he] at h
        | some m =>
          have hb : 2 ≤ (level n).radix := by
            unfold level
            split <;> decide
          simpa [he,next_zero _ _ _ _ hb,eq_comm] using h
      · contradiction

private theorem admits_zero (h : ℕ) : admits h 0 := by
  unfold admits
  split <;> simp [energy, inRange, riceBytes, zigzag, Finset.sum_const]

theorem zero_admission (h : ℕ) :
    admission h 0 = mean fun a : Attempt h => if masks a = none then 0 else 1 := by
  unfold admission
  congr 1
  funext a
  cases e : masks a <;> simp [trial, e, response_zero, admits_zero]

theorem zero_early (h : ℕ) (hh : h < 4) : admission h 0 = 1 := by
  rw [zero_admission]
  have eq : drawCount h = (level h).blocks := by
    unfold drawCount
    split <;> omega
  simp only [masks, ite_eq_left hh, List.length_map, List.length_ofFn, eq]
  simp [mean_const]

theorem zero_late (h : ℕ) (hh : h = 4 ∨ h = 5 ∨ h = 6) :
    1 - 1 / 2 ^ 79 ≤ admission h 0 := by
  rw [zero_admission]
  exact stock_pool_full h hh

theorem zero_score (r : Query) (h : Fin 7) (ω : Coins) :
    1 - 1 / 2 ^ 79 ≤ score zeroTable r h ω := by
  unfold score
  cases he : reached zeroTable r ω h.val with
  | none => norm_num
  | some x =>
    rw [reached_zero r ω h.val x he]
    change 1 - 1 / 2 ^ 79 ≤ admission h.val 0
    by_cases hearly : h.val < 4
    · rw [zero_early _ hearly]
      norm_num
    · exact zero_late _ (by omega)

theorem zero_exhaustion (r : Query) (h : Fin 7) :
    exhaustion zeroTable r h ≤ 1 / 2 ^ (79 * 4096) := by
  have hpow : (1 : ℝ) / 2 ^ (79 * 4096) = (1 / 2 ^ 79 : ℝ) ^ 4096 := by
    rw [div_pow, one_pow, pow_mul]
  rw [exhaustion, hpow,
      ← mean_const (α := Coins) ((1 / 2 ^ 79 : ℝ) ^ 4096)]
  refine mean_mono fun ω => pow_le_pow_left₀ (sub_nonneg.mpr (score_bounds zeroTable r h ω).2) ?_ _
  exact sub_le_comm.mp (zero_score r h ω)

end AkitaOriginal.Stock
