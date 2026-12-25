/-! ## The rows `T_Tin` and `T_5in` (energy) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- One attempt read as (pool, (field cells, response offset)). -/
def attemptEquiv (Φ Pool O : Type) : Φ × (Pool × O) ≃ Pool × (Φ × O) where
  toFun v := (v.2.1, (v.1, v.2.2))
  invFun u := (u.2.1, (u.1, u.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- One L5 attempt: the pool gives masks whose response passes the cap, and the next stage
input has `E(S_T) > 36,098,785`. The range test is dropped (completeness.md Lemma 6.4). -/
theorem attemptT (hF : FieldLaw64) (F : Filter) (s : St 5) :
    uPr (Ph 5 × At 5) (fun v => ∃ m, poolMasks F 7 v.2.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
      36098785 < ET (mkWit (fun p k => z5 s m p k + (((v.2.2 p k).val : ℤ) - 32)) v.1))
      ≤ 2.189 / 10 ^ 21 := by
  refine uPr_comp_le (bal_equiv (attemptEquiv (Offs 56 0 × Offs 7 0) (Fin 165 → Fin (2 ^ 130))
    (Fin 128 → Fin 128 → Fin 64)))
    (A := fun u => ∃ m, poolMasks F 7 u.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
      36098785 < ET (mkWit (fun p k => z5 s m p k + (((u.2.2 p k).val : ℤ) - 32)) u.2.1))
    (fun _ h => h) ?_
  refine uPr_prod_le fun pool => ?_
  cases hpm : poolMasks F 7 pool with
  | none =>
    refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (by norm_num))
    rintro b ⟨m, hm, -⟩
    exact absurd (hpm.symm.trans hm) (by simp)
  | some m =>
    by_cases hC : normSq (z5 s m) ≤ 1603011704
    · refine (uPr_mono ?_).trans (entryT hF (z5 s m) hC)
      rintro b ⟨m', hm', -, h⟩
      obtain rfl : m = m' := Option.some.inj (hpm.symm.trans hm')
      exact h
    · refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (by norm_num))
      rintro b ⟨m', hm', hC', -⟩
      obtain rfl : m = m' := Option.some.inj (hpm.symm.trans hm')
      exact hC hC'

/-- **Row `T_Tin`** (completeness-v2.md Section 7.6, completeness.md Lemma 7.9), with a union
bound over the 4,096 attempts in place of the ratio form of Lemma 5.3′: the bound is
`4096 · 2.189·10⁻²¹ ≤ 9·10⁻¹⁸` and holds for every `S_5`, so it uses neither `E*_5` nor
`θ_5`. -/
theorem rowTin (hF : FieldLaw64) (e5 θ5 : ℝ) {xT : ℝ} (hx : 36098785 ≤ xT) :
    RowTin e5 θ5 xT (9 / 10 ^ 18) := by
  intro F s _ _
  have h1 := attemptT hF F s
  have h2 : ∀ k : Fin 4096, uPr (Ph 5 × (Fin 4096 → At 5))
      (fun w => ∃ m, poolMasks F 7 (w.2 k).1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
        36098785 < ET (mkWit (fun p j => z5 s m p j + ((((w.2 k).2 p j).val : ℤ) - 32)) w.1))
      ≤ 2.189 / 10 ^ 21 := fun k =>
    uPr_comp_le (Bal.prodMap (bal_id (α := Ph 5)) (bal_eval (W := fun _ : Fin 4096 => At 5) k))
      (fun _ h => h) h1
  refine (uPr_mono (B := fun w => ∃ k : Fin 4096, ∃ m, poolMasks F 7 (w.2 k).1 = some m ∧
    normSq (z5 s m) ≤ 1603011704 ∧
    36098785 < ET (mkWit (fun p j => z5 s m p j + ((((w.2 k).2 p j).val : ℤ) - 32)) w.1)) ?_).trans
    ((uPr_exists_le _).trans ?_)
  · rintro w ⟨s6, hs, hE⟩
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ hs
    obtain ⟨m, hm, hC, rfl⟩ := bind_ite_some hk
    exact ⟨k, m, hm, hC.1, hx.trans_lt hE⟩
  · refine (sum_le_sum fun k _ => h2 k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- Row `T_Tin` at the table value `10⁻¹²` and the threshold `x_T = 36,098,785`. -/
theorem rowTin_table (hF : FieldLaw64) (e5 θ5 : ℝ) :
    RowTin e5 θ5 36098785 0.000000000001 := fun F s h1 h2 =>
  (rowTin hF e5 θ5 le_rfl F s h1 h2).trans (by norm_num)

/-- Row `T_Tex` at the table value `10⁻¹²` and the threshold `x_T = 36,098,785`. -/
theorem rowTex_table (hL : MaskLaw 5 151 g5) : RowTex 36098785 0.000000000001 := fun F s h1 h2 =>
  (rowTex hL le_rfl F s h1 h2).trans (by norm_num)

end C1

end AkitaOffset
