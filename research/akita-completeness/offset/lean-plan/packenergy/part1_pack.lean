namespace AkitaOffset

namespace C1

open OffsetDigit

/-! ### The packing matrix -/

/-- The packing coefficient of logical digit `a` in committed coordinate `p`: the matrix `P`. -/
def pc (a p : Fin 128) : ℤ := packCoef (a.val / 4) (a.val % 4) p.val

theorem pack_eq (l : Fin 128 → ℤ) (p : Fin 128) : pack l p = ∑ a : Fin 128, pc a p * l a := by
  unfold pack pc
  rw [← (finProdFinEquiv (m := 32) (n := 4)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  have ht := t.isLt
  have hj := j.isLt
  have h1 : (j.val + 4 * t.val) / 4 = t.val := by omega
  have h2 : (j.val + 4 * t.val) % 4 = j.val := by omega
  have h3 : (finProdFinEquiv (t, j) : Fin (32 * 4)) = (⟨4 * t.val + j.val, by omega⟩ : Fin 128) :=
    Fin.ext (by simp [finProdFinEquiv]; omega)
  rw [h3]
  simp only [h1, h2, show 4 * t.val + j.val = j.val + 4 * t.val by omega]

/-- The first committed coordinate that reads logical digit `a`. -/
def pos1 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + 16 * (a.val % 4) else a.val / 4 + 48 + 16 * (a.val % 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second committed coordinate that reads logical digit `a`; equal to the first when
`a % 4 = 0`. -/
def pos2 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + (128 - 16 * (a.val % 4)) % 128
      else a.val / 4 + 48 - 16 * (a.val % 4)) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_supp : ∀ a p : Fin 128, p = pos1 a ∨ p = pos2 a ∨ pc a p = 0 := by decide +kernel

theorem pc_gram_supp : ∀ a b : Fin 128,
    pc a (pos1 a) * pc b (pos1 a) + (if pos2 a = pos1 a then 0 else pc a (pos2 a) * pc b (pos2 a))
      = if a = b then wLog a.val else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)`: the columns of the packing matrix are orthogonal with squared norms
`wLog`. -/
theorem pc_gram (a b : Fin 128) :
    ∑ p : Fin 128, pc a p * pc b p = if a = b then wLog a.val else 0 := by
  rw [← pc_gram_supp a b]
  by_cases h : pos2 a = pos1 a
  · simp only [h, ↓reduceIte, add_zero]
    refine Fintype.sum_eq_single (pos1 a) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp
    · exact absurd (h1.trans h) hp
    · rw [h1, zero_mul]
  · simp only [h, ↓reduceIte]
    refine Fintype.sum_eq_add (pos1 a) (pos2 a) (Ne.symm h) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp.1
    · exact absurd h1 hp.2
    · rw [h1, zero_mul]

/-- The first logical digit that committed coordinate `p` reads. -/
def dig1 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val / 16 = 0 then 4 * (p.val % 16)
    else if p.val / 16 < 4 then 4 * (p.val % 16) + p.val / 16
    else if p.val / 16 = 4 then 64 + 4 * (p.val % 16)
    else 64 + 4 * (p.val % 16) + p.val / 16 - 4) % 128, Nat.mod_lt _ (by norm_num)⟩

/-- The second logical digit that committed coordinate `p` reads; equal to the first when
`p / 16` is 0 or 4. -/
def dig2 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val / 16 = 0 then 4 * (p.val % 16)
    else if p.val / 16 < 4 then 64 + 4 * (p.val % 16) + 4 - p.val / 16
    else if p.val / 16 = 4 then 64 + 4 * (p.val % 16)
    else 4 * (p.val % 16) + 8 - p.val / 16) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_supp_phys : ∀ p a : Fin 128, a = dig1 p ∨ a = dig2 p ∨ pc a p = 0 := by decide +kernel

theorem pc_gram_phys_supp : ∀ p p' : Fin 128,
    pc (dig1 p) p * pc (dig1 p) p'
        + (if dig2 p = dig1 p then 0 else pc (dig2 p) p * pc (dig2 p) p')
      = if p = p' then wPhys p.val else 0 := by
  decide +kernel

/-- `PPᵀ = diag(ω)`: the rows of the packing matrix are orthogonal with squared norms `wPhys`. -/
theorem pc_gram_phys (p p' : Fin 128) :
    ∑ a : Fin 128, pc a p * pc a p' = if p = p' then wPhys p.val else 0 := by
  rw [← pc_gram_phys_supp p p']
  by_cases h : dig2 p = dig1 p
  · simp only [h, ↓reduceIte, add_zero]
    refine Fintype.sum_eq_single (dig1 p) fun a ha => ?_
    rcases pc_supp_phys p a with h1 | h1 | h1
    · exact absurd h1 ha
    · exact absurd (h1.trans h) ha
    · rw [h1, zero_mul]
  · simp only [h, ↓reduceIte]
    refine Fintype.sum_eq_add (dig1 p) (dig2 p) (Ne.symm h) fun a ha => ?_
    rcases pc_supp_phys p a with h1 | h1 | h1
    · exact absurd h1 ha.1
    · exact absurd h1 ha.2
    · rw [h1, zero_mul]

/-- The energy of one cell in logical digits: `‖pack l‖² = Σ w_a l_a²`. -/
theorem pack_sq_sum (l : Fin 128 → ℤ) :
    ∑ p, pack l p ^ 2 = ∑ a : Fin 128, wLog a.val * l a ^ 2 := by
  simp only [pack_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ p, pc a p * l a * (pc b p * l b)
      = (if a = b then wLog a.val else 0) * (l a * l b) := by
    intro b
    rw [← pc_gram a b, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- The transposed statement: `‖Pᵀ z‖² = Σ ω_p z_p²` for every committed vector `z`. -/
theorem packT_sq_sum (z : Fin 128 → ℤ) :
    ∑ a : Fin 128, (∑ p : Fin 128, pc a p * z p) ^ 2 = ∑ p : Fin 128, wPhys p.val * z p ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ p', ∑ a, pc a p * z p * (pc a p' * z p')
      = (if p = p' then wPhys p.val else 0) * (z p * z p') := by
    intro p'
    rw [← pc_gram_phys p p', Finset.sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

theorem wLog_sum : ∑ a : Fin 128, wLog a.val = 224 := by decide +kernel

theorem wLog_sq_sum : ∑ a : Fin 128, wLog a.val ^ 2 = 416 := by decide +kernel

theorem wPhys_sum : ∑ p : Fin 128, wPhys p.val = 224 := by decide +kernel

theorem wPhys_sq_sum : ∑ p : Fin 128, wPhys p.val ^ 2 = 416 := by decide +kernel

theorem wLog_pos (j : ℕ) : 1 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem wLog_le (j : ℕ) : wLog j ≤ 2 := by
  unfold wLog
  split_ifs <;> norm_num

/-- The model's `energy` is the weighted sum of squared logical digits. -/
theorem energy_eq (n : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy n c = ((∑ m ∈ range n, ∑ a : Fin 128, wLog a.val * c m a ^ 2 : ℤ) : ℝ) := by
  unfold energy
  simp only [pack_sq_sum]

/-! ### `TopRows.pack128` is the model's `pack` -/

theorem ext_add (l m : Fin 128 → ℤ) (n : ℕ) :
    TopRows.ext (l + m) n = TopRows.ext l n + TopRows.ext m n := by
  unfold TopRows.ext
  split_ifs <;> simp

theorem ext_smul (c : ℤ) (l : Fin 128 → ℤ) (n : ℕ) :
    TopRows.ext (c • l) n = c * TopRows.ext l n := by
  unfold TopRows.ext
  split_ifs <;> simp

/-- `l ↦ packN (ext l) x` as a linear form. -/
def packNLin (x : ℕ) : (Fin 128 → ℤ) →ₗ[ℤ] ℤ where
  toFun l := TopRows.packN (TopRows.ext l) x
  map_add' l m := by
    unfold TopRows.packN
    simp only [ext_add]
    split_ifs <;> ring
  map_smul' c l := by
    unfold TopRows.packN
    simp only [ext_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

theorem packN_basis : ∀ a p : Fin 128,
    TopRows.packN (TopRows.ext fun j => if a = j then 1 else 0) p.val = pc a p := by
  decide +kernel

/-- `TopRows.pack128` packs with the model's `pack`. -/
theorem pack128_pack (l : Fin 128 → ℤ) (p : Fin 128) : TopRows.pack128.pack l p = pack l p := by
  have h := LinearMap.pi_apply_eq_sum_univ (packNLin p.val) l
  rw [pack_eq]
  refine Eq.trans h (sum_congr rfl fun a _ => ?_)
  rw [smul_eq_mul, mul_comm]
  exact congrArg (· * l a) (packN_basis a p)

/-- `TopRows.pack128` weighs logical digit `j` by the model's `wLog j`. -/
theorem pack128_w (j : Fin 128) : TopRows.pack128.w j = (wLog j.val : ℝ) := rfl

/-- The cell energy of `TopRows.Packing`, stated for the model's `pack` and `wLog`. -/
theorem pack_energy_real (l : Fin 128 → ℤ) :
    ∑ p, ((pack l p : ℤ) : ℝ) ^ 2 = ∑ j : Fin 128, (wLog j.val : ℝ) * (l j : ℝ) ^ 2 := by
  have h := pack_sq_sum l
  exact_mod_cast h

/-! ### The energy of a stage input by blocks -/

theorem sum_range_mul_add {M : Type*} [AddCommMonoid M] (F : ℕ → M) (a b : ℕ) :
    ∑ n ∈ range (a * b), F n = ∑ m ∈ range a, ∑ d ∈ range b, F (m * b + d) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

section Cells

variable {nR nF nB nBc : ℕ} (L : Lay) (bl : Fin nBc × Fin 128 → Fin nB × Fin 32)
  (S : Wit nR nF nB)

theorem block_lt {n d : ℕ} (m : Fin n) {i : ℕ} (hi : i < d) : m.val * d + i < n * d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt m.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem block_div {m d i : ℕ} (hi : i < d) : (m * d + i) / d = m := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi,
    Nat.zero_add]

theorem block_mod {m d i : ℕ} (hi : i < d) : (m * d + i) % d = i := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem cells_resp (m : Fin nR) {d : ℕ} (hd : d < L.dr) (j : Fin 128) :
    cells L bl S (m.val * L.dr + d) j = digit L.br L.dr (S.y m j) d := by
  have h := block_lt m hd
  simp only [cells, h, ↓reduceDIte, block_div hd, block_mod hd]

theorem cells_field (f : Fin nF) {i : ℕ} (hi : i < L.df) (j : Fin 128) :
    cells L bl S (nR * L.dr + (f.val * L.df + i)) j
      = digit L.bf L.df (fieldRep L.bf L.df (S.fld f j)) i := by
  have h0 : ¬ nR * L.dr + (f.val * L.df + i) < nR * L.dr := by omega
  have h1 : nR * L.dr + (f.val * L.df + i) - nR * L.dr = f.val * L.df + i := by omega
  have h2 := block_lt f hi
  simp only [cells, h0, h1, h2, ↓reduceDIte, block_div hi, block_mod hi]

theorem cells_bin (n : Fin nBc) (j : Fin 128) :
    cells L bl S (nR * L.dr + nF * L.df + n.val) j
      = digit 2 32 (fieldRep 2 32 (S.bin (bl (n, j)).1)) (bl (n, j)).2.val := by
  have h0 : ¬ nR * L.dr + nF * L.df + n.val < nR * L.dr := by omega
  have h1 : ¬ nR * L.dr + nF * L.df + n.val - nR * L.dr < nF * L.df := by omega
  have h2 : nR * L.dr + nF * L.df + n.val - nR * L.dr - nF * L.df = n.val := by omega
  simp only [cells, h0, h1, h2, Fin.is_lt, ↓reduceDIte]

theorem cells_zero (i : ℕ) (j : Fin 128) :
    cells L bl S (nR * L.dr + nF * L.df + nBc + i) j = 0 := by
  have h0 : ¬ nR * L.dr + nF * L.df + nBc + i < nR * L.dr := by omega
  have h1 : ¬ nR * L.dr + nF * L.df + nBc + i - nR * L.dr < nF * L.df := by omega
  have h2 : ¬ nR * L.dr + nF * L.df + nBc + i - nR * L.dr - nF * L.df < nBc := by omega
  simp only [cells, h0, h1, h2, ↓reduceDIte]

/-- The response part of the energy: both digits of every response coefficient, weighted. -/
def respZ (L : Lay) {nR : ℕ} (y : Fin nR → Fin 128 → ℤ) : ℤ :=
  ∑ m : Fin nR, ∑ j : Fin 128, wLog j.val * ∑ d ∈ range L.dr, digit L.br L.dr (y m j) d ^ 2

/-- The field part of the energy: all digits of every field coefficient, weighted. -/
def fieldZ (L : Lay) {nF : ℕ} (fld : Fin nF → Fin 128 → Zq) : ℤ :=
  ∑ f : Fin nF, ∑ j : Fin 128,
    wLog j.val * ∑ i ∈ range L.df, digit L.bf L.df (fieldRep L.bf L.df (fld f j)) i ^ 2

/-- The binary part of the energy. -/
def binZ {nB nBc : ℕ} (bl : Fin nBc × Fin 128 → Fin nB × Fin 32) (bin : Fin nB → Zq) : ℤ :=
  ∑ n : Fin nBc, ∑ j : Fin 128,
    wLog j.val * digit 2 32 (fieldRep 2 32 (bin (bl (n, j)).1)) (bl (n, j)).2.val ^ 2

theorem wsum_comm (δ : ℕ) (g : ℕ → Fin 128 → ℤ) :
    ∑ d ∈ range δ, ∑ j : Fin 128, wLog j.val * g d j ^ 2
      = ∑ j : Fin 128, wLog j.val * ∑ d ∈ range δ, g d j ^ 2 := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

/-- The energy of the first `N` cells of a stage input, when `N` covers the response, field and
binary cells: the weighted squared digits of the three blocks. -/
theorem energy_cells {N : ℕ} (hN : nR * L.dr + nF * L.df + nBc ≤ N) :
    energy N (cells L bl S) = ((respZ L S.y + fieldZ L S.fld + binZ bl S.bin : ℤ) : ℝ) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [energy_eq, sum_range_add, sum_range_add, sum_range_add, sum_range_mul_add,
    ← Fin.sum_univ_eq_sum_range
      (fun m => ∑ d ∈ range L.dr, ∑ a : Fin 128, wLog a.val * cells L bl S (m * L.dr + d) a ^ 2) nR,
    sum_range_mul_add,
    ← Fin.sum_univ_eq_sum_range
      (fun f => ∑ i ∈ range L.df,
        ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + (f * L.df + i)) a ^ 2) nF,
    ← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + nF * L.df + n) a ^ 2) nBc]
  have hr : ∀ m : Fin nR,
      ∑ d ∈ range L.dr, ∑ a : Fin 128, wLog a.val * cells L bl S (m.val * L.dr + d) a ^ 2
        = ∑ j : Fin 128, wLog j.val * ∑ d ∈ range L.dr, digit L.br L.dr (S.y m j) d ^ 2 := by
    intro m
    rw [← wsum_comm]
    exact sum_congr rfl fun d hd => sum_congr rfl fun j _ => by
      rw [cells_resp L bl S m (mem_range.1 hd)]
  have hf : ∀ f : Fin nF,
      ∑ i ∈ range L.df,
          ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + (f.val * L.df + i)) a ^ 2
        = ∑ j : Fin 128, wLog j.val *
            ∑ i ∈ range L.df, digit L.bf L.df (fieldRep L.bf L.df (S.fld f j)) i ^ 2 := by
    intro f
    rw [← wsum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by
      rw [cells_field L bl S f (mem_range.1 hi)]
  have hz : ∑ i ∈ range R,
      ∑ a : Fin 128, wLog a.val * cells L bl S (nR * L.dr + nF * L.df + nBc + i) a ^ 2 = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun a _ => by rw [cells_zero]; ring
  simp only [hr, hf, hz, cells_bin, add_zero]
  rfl

end Cells

/-! ### The field part in `FieldDigits.fE` units -/

/-- The weight of the field unit at coefficient `i.2` of field element `i.1`. -/
def cW {n : ℕ} (i : Fin n × Fin 128) : ℝ := (wLog i.2.val : ℝ)

/-- The field part of the energy is `Σ c_i · fE(v_i)` over the field coefficients, with
`c = cW`. -/
theorem fieldZ_eq (L : Lay) {nF : ℕ} (fld : Fin nF → Fin 128 → Zq) :
    (fieldZ L fld : ℝ) = ∑ i : Fin nF × Fin 128, cW i * FieldDigits.fE L.bf L.df (fld i.1 i.2) := by
  rw [Fintype.sum_prod_type]
  unfold fieldZ cW FieldDigits.fE
  push_cast
  rfl

theorem cW_sum (n : ℕ) : ∑ i : Fin n × Fin 128, cW i = n * 224 := by
  rw [Fintype.sum_prod_type]
  have h : ∑ j : Fin 128, cW ((0 : Fin 1), j) = 224 := by
    unfold cW
    exact_mod_cast wLog_sum
  unfold cW at h ⊢
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cW_sq_sum (n : ℕ) : ∑ i : Fin n × Fin 128, cW i ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  have h : ∑ j : Fin 128, cW ((0 : Fin 1), j) ^ 2 = 416 := by
    unfold cW
    exact_mod_cast wLog_sq_sum
  unfold cW at h ⊢
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cW_mem {n : ℕ} (i : Fin n × Fin 128) : 0 ≤ cW i ∧ cW i ≤ 2 := by
  unfold cW
  have h1 := wLog_pos i.2.val
  have h2 := wLog_le i.2.val
  constructor
  · exact_mod_cast (by omega : (0 : ℤ) ≤ wLog i.2.val)
  · exact_mod_cast h2

/-! ### `E4`, `E5`, `ET` -/

/-- `E(S_4)`: response digits of `y_3` (base 32, depth 2), the 108 × 128 field units
`c · fE 32 7`, and the binary cells. -/
theorem E4_eq (bl : BinLay) (s : St 4) :
    E4 bl s = (respZ lay4 s.y : ℝ)
      + ∑ i : Fin (12 + 96) × Fin 128, cW i * FieldDigits.fE 32 7 (s.fld i.1 i.2)
      + (binZ bl s.bin : ℝ) := by
  unfold E4
  rw [energy_cells lay4 bl s (by norm_num [lay4]), Int.cast_add, Int.cast_add, fieldZ_eq]
  rfl

/-- `E(S_5)`: response digits (base 64, depth 2) and the 64 × 128 field units `c · fE 64 6`. -/
theorem E5_eq (s : St 5) :
    E5 s = (respZ lay5 s.y : ℝ)
      + ∑ i : Fin (8 + 56) × Fin 128, cW i * FieldDigits.fE 64 6 (s.fld i.1 i.2) := by
  unfold E5
  rw [energy_cells lay5 noBin s (by norm_num [lay5]), Int.cast_add, Int.cast_add, fieldZ_eq]
  simp [binZ, lay5]

/-- `E(S_T)`: response digits (base 64, depth 2) and the 63 × 128 field units `c · fE 64 6`. -/
theorem ET_eq (s : St 6) :
    ET s = (respZ lay5 s.y : ℝ)
      + ∑ i : Fin (7 + 56) × Fin 128, cW i * FieldDigits.fE 64 6 (s.fld i.1 i.2) := by
  unfold ET
  rw [energy_cells lay5 noBin s (by norm_num [lay5]), Int.cast_add, Int.cast_add, fieldZ_eq]
  simp [binZ, lay5]

/-- `Σ c_j` and `Σ c_j²` over the field units of `S_4`, `S_5` and `S_T`. -/
theorem cW_sums_C1 :
    (∑ i : Fin (12 + 96) × Fin 128, cW i = 24192 ∧ ∑ i : Fin (12 + 96) × Fin 128, cW i ^ 2 = 44928) ∧
    (∑ i : Fin (8 + 56) × Fin 128, cW i = 14336 ∧ ∑ i : Fin (8 + 56) × Fin 128, cW i ^ 2 = 26624) ∧
    (∑ i : Fin (7 + 56) × Fin 128, cW i = 14112 ∧ ∑ i : Fin (7 + 56) × Fin 128, cW i ^ 2 = 26208) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (first | rw [cW_sum] | rw [cW_sq_sum]) <;> norm_num

end C1

end AkitaOffset
