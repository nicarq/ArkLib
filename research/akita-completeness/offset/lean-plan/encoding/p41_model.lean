namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The shift is a signed permutation of the cell -/

def sig (k i : Fin 128) : Fin 128 := ⟨(k.val + 128 - i.val) % 128, Nat.mod_lt _ (by norm_num)⟩

def sg (k i : Fin 128) : ℤ := if i.val ≤ k.val then 1 else -1

theorem shiftT_eq (s : Fin 128 → ℤ) (i k : Fin 128) : shiftT s i k = sg k i * s (sig k i) := by
  have hi := i.isLt
  have hk := k.isLt
  unfold shiftT
  rw [Fintype.sum_eq_single (sig k i)]
  · have h1 : (i.val + (sig k i).val) % 128 = k.val := by
      show (i.val + (k.val + 128 - i.val) % 128) % 128 = k.val
      omega
    rw [itePos h1]
    unfold sg
    by_cases h : i.val ≤ k.val
    · have h2 : i.val + (sig k i).val < 128 := by
        show i.val + (k.val + 128 - i.val) % 128 < 128
        omega
      rw [itePos h2, itePos h, one_mul]
    · have h2 : ¬ i.val + (sig k i).val < 128 := by
        show ¬ i.val + (k.val + 128 - i.val) % 128 < 128
        omega
      rw [iteNeg h2, iteNeg h]
      ring
  · intro j hj
    refine iteNeg (fun h => hj (Fin.ext ?_)) _ _
    show j.val = (k.val + 128 - i.val) % 128
    have := j.isLt
    omega

theorem sig_invol (k : Fin 128) : Function.Involutive (sig k) := fun i =>
  Fin.ext (by
    show (k.val + 128 - (k.val + 128 - i.val) % 128) % 128 = i.val
    have := i.isLt
    have := k.isLt
    omega)

/-- The matrix of `l ↦ (i ↦ shiftT (pack l) i k)`. -/
def Ak (k i n : Fin 128) : ℤ := sg k i * pc n (sig k i)

theorem cell_eq (k : Fin 128) (l : Fin 128 → ℤ) (i : Fin 128) :
    shiftT (pack l) i k = ∑ n, Ak k i n * l n := by
  rw [shiftT_eq, pack_eq, mul_sum]
  exact sum_congr rfl fun n _ => by
    unfold Ak
    ring

theorem abs_cell (k : Fin 128) (l : Fin 128 → ℤ) (i : Fin 128) :
    |shiftT (pack l) i k| = |pack l (sig k i)| := by
  rw [shiftT_eq, abs_mul]
  unfold sg
  split_ifs <;> simp

theorem cell_sq_sum (k : Fin 128) (l : Fin 128 → ℤ) :
    ∑ i, shiftT (pack l) i k ^ 2 = ∑ p, pack l p ^ 2 := by
  have h : ∀ i, shiftT (pack l) i k ^ 2 = pack l (sig k i) ^ 2 := fun i => by
    rw [← sq_abs, abs_cell, sq_abs]
  simp only [h]
  exact Equiv.sum_comp (sig_invol k).toPerm fun p => pack l p ^ 2

/-- `orbit.md`, "First ceiling": seven cells with logical digits in `[−16, 16]`, shifted, are
dominated by the vertex. -/
theorem cells_dominated (k : Fin 128) (l : Fin 7 → Fin 128 → ℤ) (hl : ∀ r n, |l r n| ≤ 16) :
    Dominated fun r i => shiftT (pack (l r)) i k := by
  have e : (fun r i => shiftT (pack (l r)) i k) = fun r i => ∑ n, Ak k i n * l r n :=
    funext fun r => funext fun i => cell_eq k (l r) i
  rw [e]
  refine dominated_of_matrix (fun _ => Ak k) (fun l' hl' r => ?_) l hl
  obtain ⟨π, hπ⟩ := pack_vertex (l' r) (hl' r)
  refine ⟨(sig_invol k).toPerm.trans π, fun i => ?_⟩
  rw [← cell_eq, abs_cell, hπ]
  show 16 * uZ (π (sig k i)) = |16 * uZ (π (sig k i))|
  rw [abs_of_nonneg]
  unfold uZ
  positivity

/-! ## The digits of a legal `S_4` -/

theorem lowDigit32_abs (x : ℤ) : |lowDigit 32 x| ≤ 16 := by
  have h : lowDigit 32 x = (x + 16) % 32 - 16 := rfl
  rw [h, abs_le]
  constructor <;> omega

theorem half_32 : half 32 = 16 := rfl

theorem top32_bound {x B B' : ℤ} (h : -B ≤ x ∧ x ≤ B) (hB : B + 16 ≤ 32 * B') :
    -B' ≤ top 32 x ∧ top 32 x ≤ B' := by
  rw [top_eq (by norm_num), half_32]
  push_cast
  constructor <;> omega

theorem top6_abs {x : ℤ} (h : -4294967296 ≤ x ∧ x ≤ 4294967296) : |(top 32)^[6] x| ≤ 16 := by
  have h1 := top32_bound h (B' := 134217729) (by norm_num)
  have h2 := top32_bound h1 (B' := 4194305) (by norm_num)
  have h3 := top32_bound h2 (B' := 131073) (by norm_num)
  have h4 := top32_bound h3 (B' := 4097) (by norm_num)
  have h5 := top32_bound h4 (B' := 129) (by norm_num)
  have h6 := top32_bound h5 (B' := 5) (by norm_num)
  show |top 32 (top 32 (top 32 (top 32 (top 32 (top 32 x)))))| ≤ 16
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

theorem digit7_abs (v : Zq) (d : ℕ) : |digit 32 7 (fieldRep 32 7 v) d| ≤ 16 := by
  unfold digit
  split_ifs
  · exact lowDigit32_abs _
  · exact top6_abs (fieldRep_bound 32 7 v)

theorem abs_le_one_of_sq {x : ℤ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Rows 0 to 6 of a legal `S_4` (response digits, field digits, the first binary cells) have
logical digits in `[−16, 16]`. -/
theorem cells4_abs (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (hs : Legal4 s) (n : ℕ) (j : Fin 128) : |cells lay4 bl s n j| ≤ 16 := by
  by_cases h1 : n < 1024
  · obtain ⟨m, hm, e, he, rfl⟩ : ∃ m < 512, ∃ e < 2, n = m * 2 + e :=
      ⟨n / 2, by omega, n % 2, by omega, by omega⟩
    rw [show cells lay4 bl s (m * 2 + e) j = digit 32 2 (Wit.y s ⟨m, hm⟩ j) e from
      cells4_resp bl s ⟨m, hm⟩ e he j]
    interval_cases e
    · rw [show digit 32 2 (Wit.y s ⟨m, hm⟩ j) 0 = lowDigit 32 (Wit.y s ⟨m, hm⟩ j) by
        simp [digit]]
      exact lowDigit32_abs _
    · rw [show digit 32 2 (Wit.y s ⟨m, hm⟩ j) 1 = top 32 (Wit.y s ⟨m, hm⟩ j) by simp [digit],
        top_eq (by norm_num), half_32]
      have h := hs ⟨m, hm⟩ j
      push_cast
      rw [abs_le]
      constructor <;> omega
  · by_cases h2 : n < 1780
    · obtain ⟨f, hf, d, hd, rfl⟩ : ∃ f < 12 + 96, ∃ d < 7, n = 512 * 2 + (f * 7 + d) :=
        ⟨(n - 1024) / 7, by omega, (n - 1024) % 7, by omega, by omega⟩
      rw [show cells lay4 bl s (512 * 2 + (f * 7 + d)) j =
          digit 32 7 (fieldRep 32 7 (Wit.fld s ⟨f, hf⟩ j)) d from
        cells4_field bl s ⟨f, hf⟩ d hd j]
      exact digit7_abs _ _
    · have := abs_le_one_of_sq (cells4_bin_sq bl s n (by omega) j)
      linarith

/-! ## One attempt of L4 -/

/-- Row `r < 7` of position `c.1`, shifted for coordinate `c.2`. -/
def ycell (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (r : Fin 7) (i : Fin 128) : ℤ :=
  shiftT (pack (cells lay4 bl s (r.val * 256 + c.1.val))) i c.2

/-- The last row of position `c.1`, shifted for coordinate `c.2`. -/
def xcell (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (i : Fin 128) : ℤ :=
  shiftT (pack (cells lay4 bl s (7 * 256 + c.1.val))) i c.2

theorem z4_eq (bl : BinLay) (s : St 4) (m : Fin 8 → Fin 128 → ℤ) (p : Fin 256) (k : Fin 128) :
    z4 bl s m p k =
      Zrow (ycell bl s (p, k)) (xcell bl s (p, k)) (fun r => m r.castSucc, m (Fin.last 7)) := by
  unfold z4 foldZ Zrow ycell xcell
  rw [Fin.sum_univ_castSucc]
  simp only [negMul_eq, dot, Fin.val_castSucc, Fin.val_last]

theorem ycell_dominated (bl : BinLay) (s : St 4) (hs : Legal4 s) (c : Fin 256 × Fin 128) :
    Dominated (ycell bl s c) :=
  cells_dominated c.2 (fun r => cells lay4 bl s (r.val * 256 + c.1.val))
    fun _ n => cells4_abs bl s hs _ n

theorem ycell_abs (bl : BinLay) (s : St 4) (hs : Legal4 s) (c : Fin 256 × Fin 128) (r : Fin 7)
    (i : Fin 128) : |ycell bl s c r i| ≤ 32 := by
  unfold ycell
  rw [abs_cell]
  exact pack_abs_le (fun a => cells4_abs bl s hs _ a) _

theorem xcell_abs (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (i : Fin 128) :
    |xcell bl s c i| ≤ 2 := by
  unfold xcell
  rw [abs_cell]
  exact pack_abs_le
    (fun a => abs_le_one_of_sq (cells4_bin_sq bl s _ (by have := c.1.isLt; omega) a)) _

theorem xcell_sq (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) :
    ∑ i, xcell bl s c i ^ 2 ≤ 224 := by
  unfold xcell
  rw [cell_sq_sum, pack_sq_sum, ← wLog_sum]
  refine sum_le_sum fun a _ => ?_
  have h := cells4_bin_sq bl s (7 * 256 + c.1.val) (by have := c.1.isLt; omega) a
  have := mul_le_mul_of_nonneg_left h (wLog_nonneg a.val)
  linarith

theorem rows_energy (N : ℕ → ℤ) (hN : ∀ m, 0 ≤ N m) :
    ∑ p : Fin 256, ∑ r : Fin 7, N (r.val * 256 + p.val) ≤ ∑ m ∈ range 2048, N m :=
  calc ∑ p : Fin 256, ∑ r : Fin 7, N (r.val * 256 + p.val)
      = ∑ r : Fin 7, ∑ p : Fin 256, N (r.val * 256 + p.val) := sum_comm
    _ = ∑ r ∈ range 7, ∑ d ∈ range 256, N (r * 256 + d) := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑ p : Fin 256, N (r * 256 + p.val)) 7]
        exact sum_congr rfl fun r _ => Fin.sum_univ_eq_sum_range (fun d => N (r * 256 + d)) 256
    _ ≤ ∑ r ∈ range 8, ∑ d ∈ range 256, N (r * 256 + d) := by
        rw [sum_range_succ _ 7]
        exact le_add_of_nonneg_right (sum_nonneg fun d _ => hN _)
    _ = ∑ m ∈ range 2048, N m := (sum_range_mul' N 256 8).symm

/-- The seven-row energies of all coordinates add up to at most `128 E(S_4)`. -/
theorem ycell_energy (bl : BinLay) (s : St 4) :
    ∑ c, ∑ r, ∑ i, ((ycell bl s c r i : ℤ) : ℝ) ^ 2 ≤ 128 * E4 bl s := by
  have h1 : ∀ (c : Fin 256 × Fin 128) (r : Fin 7), ∑ i, ((ycell bl s c r i : ℤ) : ℝ) ^ 2 =
      ((∑ j, pack (cells lay4 bl s (r.val * 256 + c.1.val)) j ^ 2 : ℤ) : ℝ) := fun c r => by
    rw [← cell_sq_sum c.2]
    unfold ycell
    push_cast
    rfl
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  unfold E4 energy
  have h3 := (Int.cast_le (R := ℝ)).2 (rows_energy
    (fun m => ∑ j, pack (cells lay4 bl s m) j ^ 2) fun m => sum_nonneg fun j _ => sq_nonneg _)
  push_cast at h3 ⊢
  linarith

end C1

end AkitaOffset
