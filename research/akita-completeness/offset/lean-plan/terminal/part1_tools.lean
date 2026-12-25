/-! ## Terminal rows: tools -/

namespace Chain

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- `E (X - c)² = Var X + (E X - c)²`. -/
theorem E_sq_sub (X : Ω → ℝ) (c : ℝ) :
    P.E (fun ω => (X ω - c) ^ 2) = P.Var X + (P.E X - c) ^ 2 := by
  unfold Var
  set μ := P.E X with hμ
  have hμ' : ∑ ω, P.w ω * X ω = μ := rfl
  have hs := P.sum_one
  have key : ∀ ω, P.w ω * (X ω - c) ^ 2
      = P.w ω * (X ω - μ) ^ 2 + 2 * (μ - c) * (P.w ω * X ω) - (2 * (μ - c) * μ - (μ - c) ^ 2) * P.w ω :=
    fun ω => by ring
  simp only [E, key, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ', hs]
  ring

theorem Var_le_E_sq_sub (X : Ω → ℝ) (c : ℝ) : P.Var X ≤ P.E (fun ω => (X ω - c) ^ 2) := by
  rw [E_sq_sub]
  nlinarith [sq_nonneg (P.E X - c)]

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  have h := P.E_sq_sub X 0
  simp only [sub_zero] at h
  linarith

theorem Var_const_mul (a : ℝ) (X : Ω → ℝ) : P.Var (fun ω => a * X ω) = a ^ 2 * P.Var X := by
  have h : (fun ω => (a * X ω - a * P.E X) ^ 2) = fun ω => a ^ 2 * (X ω - P.E X) ^ 2 :=
    funext fun ω => by ring
  unfold Var
  rw [E_const_mul, h, E_const_mul]

/-- Minkowski's inequality for two standard deviations, in squared form. -/
theorem Var_add_le (X Y : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hX : P.Var X ≤ a ^ 2)
    (hY : P.Var Y ≤ b ^ 2) : P.Var (fun ω => X ω + Y ω) ≤ (a + b) ^ 2 := by
  unfold Var at *
  rw [E_add]
  have hpt : ∀ ω, (X ω + Y ω - (P.E X + P.E Y)) ^ 2
      ≤ (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2 := by
    intro ω
    have e : (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2
        - (X ω + Y ω - (P.E X + P.E Y)) ^ 2
        = (b * (X ω - P.E X) - a * (Y ω - P.E Y)) ^ 2 / (a * b) := by
      field_simp
      ring
    have h0 : 0 ≤ (b * (X ω - P.E X) - a * (Y ω - P.E Y)) ^ 2 / (a * b) := by positivity
    linarith
  have h1 : 0 ≤ 1 + b / a := by positivity
  have h2 : 0 ≤ 1 + a / b := by positivity
  calc P.E (fun ω => (X ω + Y ω - (P.E X + P.E Y)) ^ 2)
      ≤ P.E (fun ω => (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2) :=
        P.E_mono hpt
    _ = (1 + b / a) * P.E (fun ω => (X ω - P.E X) ^ 2)
          + (1 + a / b) * P.E (fun ω => (Y ω - P.E Y) ^ 2) := by
        rw [E_add, E_const_mul, E_const_mul]
    _ ≤ (1 + b / a) * a ^ 2 + (1 + a / b) * b ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hX h1) (mul_le_mul_of_nonneg_left hY h2)
    _ = (a + b) ^ 2 := by
        field_simp
        ring

theorem uniform_E {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    (uniform Ω).E X = (∑ ω, X ω) / Fintype.card Ω := by
  simp only [E, uniform, ← mul_sum]
  ring

end FinProb

end Chain

namespace AkitaOffset

namespace C1

open OffsetDigit

/-! ### The packing map: `PᵀP = diag(w)` and the entry bound -/

/-- The packing coefficient of logical digit `a` in committed coordinate `p`. -/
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

/-- `PᵀP = diag(w)`: the columns of the packing map are orthogonal with squared norms `wLog`. -/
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

/-- Every committed coordinate reads at most two logical digits, each with coefficient `±1`. -/
theorem pc_abs : ∀ p : Fin 128, ∑ a : Fin 128, |pc a p| ≤ 2 := by
  decide +kernel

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

theorem pack_abs_le {l : Fin 128 → ℤ} {B : ℤ} (h : ∀ a, |l a| ≤ B) (p : Fin 128) :
    |pack l p| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  rw [pack_eq]
  calc |∑ a : Fin 128, pc a p * l a| ≤ ∑ a : Fin 128, |pc a p * l a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 128, |pc a p| * B := sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)
    _ = (∑ a : Fin 128, |pc a p|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (pc_abs p) hB

theorem energy_eq (n : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy n c = ((∑ m ∈ range n, ∑ a : Fin 128, wLog a.val * c m a ^ 2 : ℤ) : ℝ) := by
  unfold energy
  simp only [pack_sq_sum]

theorem wLog_sum : ∑ a : Fin 128, wLog a.val = 224 := by decide +kernel

theorem wLog_sq_sum : ∑ a : Fin 128, wLog a.val ^ 2 = 416 := by decide +kernel

theorem wLog_pos (j : ℕ) : 1 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem wLog_le (j : ℕ) : wLog j ≤ 2 := by
  unfold wLog
  split_ifs <;> norm_num

/-! ### Sums over the 64 response offsets -/

theorem half_64 : half 64 = 32 := by norm_num [half]

theorem even_64 : Even 64 := by decide

theorem sum_fin_offsets {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ o : Fin 64, g ((o.val : ℤ) - 32) = ∑ u ∈ offsets 64, g u := by
  have hn : ((32 : ℤ) - -32).toNat = 64 := by norm_num
  rw [offsets, half_64, Int.Ico_eq_finset_map, sum_map, hn, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun o _ => ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  exact congrArg g (by ring)

theorem off_mem (o : Fin 64) : ((o.val : ℤ) - 32) ∈ offsets 64 := by
  have h := o.isLt
  rw [offsets, half_64, mem_Ico]
  omega

end C1

end AkitaOffset
