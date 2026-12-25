/-! ## Step 1 of Lemma 5.4 on the model: the energy of `S_4` -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain Chain.FinProb

/-- The first committed coordinate that reads logical digit `4t + j`. -/
def packP1 (a : Fin 32 × Fin 4) : Fin 128 :=
  ⟨(if a.1.val < 16 then (if a.2.val = 0 then a.1.val else a.1.val + 16 * a.2.val)
    else (if a.2.val = 0 then a.1.val + 48 else a.1.val + 48 + 16 * a.2.val)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second committed coordinate that reads logical digit `4t + j`, for `j ≠ 0`. -/
def packP2 (a : Fin 32 × Fin 4) : Fin 128 :=
  ⟨(if a.1.val < 16 then a.1.val + 128 - 16 * a.2.val else a.1.val + 48 - 16 * a.2.val) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The sign at the second coordinate. -/
def packS2 (a : Fin 32 × Fin 4) : ℤ := if a.2.val = 0 then 0 else if a.1.val < 16 then -1 else 1

theorem packCoef_eq : ∀ (a : Fin 32 × Fin 4) (p : Fin 128),
    packCoef a.1.val a.2.val p.val
      = (if p = packP1 a then 1 else 0) + (if p = packP2 a then packS2 a else 0) := by
  decide +kernel

theorem pack_gram_pos : ∀ a b : Fin 32 × Fin 4,
    packCoef b.1.val b.2.val (packP1 a).val + packS2 a * packCoef b.1.val b.2.val (packP2 a).val
      = if a = b then wLog (4 * a.1.val + a.2.val) else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)` for the packing map (premise L, logical weights), over all 128² pairs. -/
theorem pack_gram (a b : Fin 32 × Fin 4) :
    ∑ p : Fin 128, packCoef a.1.val a.2.val p.val * packCoef b.1.val b.2.val p.val
      = if a = b then wLog (4 * a.1.val + a.2.val) else 0 := by
  rw [← pack_gram_pos a b]
  simp only [packCoef_eq a, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  rw [sum_ite_eq' univ (packP1 a), sum_ite_eq' univ (packP2 a)]
  simp only [mem_univ, ↓reduceIte]

/-- The physical energy of a cell is its logical energy with the weights `w`. -/
theorem pack_sq (l : Fin 128 → ℤ) :
    ∑ p : Fin 128, pack l p ^ 2 = ∑ k : Fin 128, wLog k.val * l k ^ 2 := by
  have hidx : ∀ a : Fin 32 × Fin 4, 4 * a.1.val + a.2.val < 128 := fun a => by
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    omega
  have hp : ∀ p : Fin 128, pack l p
      = ∑ a : Fin 32 × Fin 4, packCoef a.1.val a.2.val p.val * l ⟨4 * a.1.val + a.2.val, hidx a⟩ :=
    fun p => (Fintype.sum_prod_type fun a : Fin 32 × Fin 4 =>
      packCoef a.1.val a.2.val p.val * l ⟨4 * a.1.val + a.2.val, hidx a⟩).symm
  calc ∑ p : Fin 128, pack l p ^ 2
      = ∑ a : Fin 32 × Fin 4, ∑ b : Fin 32 × Fin 4,
          (∑ p : Fin 128, packCoef a.1.val a.2.val p.val * packCoef b.1.val b.2.val p.val)
            * (l ⟨4 * a.1.val + a.2.val, hidx a⟩ * l ⟨4 * b.1.val + b.2.val, hidx b⟩) := by
        simp only [hp, sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun p _ => by ring
    _ = ∑ a : Fin 32 × Fin 4,
          wLog (4 * a.1.val + a.2.val) * l ⟨4 * a.1.val + a.2.val, hidx a⟩ ^ 2 := by
        refine sum_congr rfl fun a _ => ?_
        simp only [pack_gram, ite_mul, zero_mul]
        rw [sum_ite_eq univ a]
        simp only [mem_univ, ↓reduceIte]
        ring
    _ = ∑ k : Fin 128, wLog k.val * l k ^ 2 := by
        refine Fintype.sum_equiv (finProdFinEquiv.trans (finCongr (by norm_num)))
          _ (fun k : Fin 128 => wLog k.val * l k ^ 2) fun a => ?_
        have h : (finProdFinEquiv.trans (finCongr (show 32 * 4 = 128 by norm_num))) a
            = ⟨4 * a.1.val + a.2.val, hidx a⟩ := by
          apply Fin.ext
          simp [finProdFinEquiv]
          omega
        rw [h]

end C1

end AkitaOffset

