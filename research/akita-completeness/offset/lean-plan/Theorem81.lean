import AxResponseDerivation

/-! # Theorem 8.1 of `offset/completeness-final.md` for the exact filter: the abort bound

The final assembly. `assembly/build.py` compiles this file after `ModelExact.lean` and the slices
`SmallTerms`, `EarlyRows`, `Terminal`, `MaskLawExact`, `L4Attempt`, `L5Range`, `L3Norm`, `L5Link`,
`Pi3Rows`, `L3Row` and `ResponseDerivation`, as Lean modules, with every restated declaration
blanked out. So each row below is a theorem about the one copy of the model in `ModelExact.lean`.

`theorem81` and `theorem81_exact` take the rows `Row3` (π_3) and `Row5inSExact` (T_5in range
state) as hypotheses. `row3_table` and `row5inSExact_range` prove them from `L3Row.lean` with
`Pi3Rows.lean` and from `L5Link.lean` with `L5Range.lean`, and `theorem81_final` and
`theorem81_final_exact` have no row hypothesis. The thresholds are `E*_4 = 49117995/2`,
`E*_5 = 90098125/2`, `θ_5 = 12611/100000` and `x_T = 36098785`. -/

open Finset
open scoped Classical

noncomputable section

namespace AkitaOffset

namespace C1

/-- The sandwich `π_5` at the exact filter asks in addition that the masks lie in `Inner`, so it
is at most the exact `π_5`. -/
theorem pi5_le_pi5Exact (s : St 5) : pi5 outerFilter s ≤ pi5Exact s :=
  uPr_mono fun _ ⟨m, hm, hI, hr⟩ => ⟨m, hm, fun r => outerFilter.inner _ (hI r), hr⟩

/-- Row `T_Tin` for the exact filter, from `Terminal.lean`'s row for every sandwich filter. -/
theorem rowTinExact_table (e5 θ5 : ℝ) : RowTinExact e5 θ5 36098785 0.000000000001 :=
  fun s hs hin =>
    rowTin_table fieldLaw64 e5 θ5 outerFilter s hs ⟨hin.1, (pi5_le_pi5Exact s).trans hin.2⟩

/-- `E*_4 = 49117995/2` is above the lower bound that row `T_4in` needs (`L3.row4in`). -/
theorem e4_ge : (3375362830429151595 : ℝ) / 137438950304 ≤ 49117995 / 2 := by norm_num

/-- `E*_5 = 90098125/2` is the `45,049,062.5` that row `T_5in` (energy) needs. -/
theorem e5_ge : (45049062.5 : ℝ) ≤ 90098125 / 2 := by norm_num

/-- **The ideal-offset abort bound from the two open rows.** Ten rows, the δ row and the
proof-of-work row are discharged. -/
theorem abortBoundIdeal_exact (h3 : Row3 0.119194)
    (h5s : Row5inSExact (49117995 / 2) (12611 / 100000) (17398 / 10 ^ 5)) :
    AbortBoundIdeal C1Ideal :=
  abortBoundIdeal_of_rows (49117995 / 2) (90098125 / 2) (12611 / 100000) 36098785
    EarlyRows.row0 EarlyRows.row1 EarlyRows.row2 h3 (L3.row4in e4_ge) row4exExact_table
    (row5inEExact le_rfl e5_ge) h5s row5exExact_table (rowTinExact_table _ _) rowTexExact_table
    rowDelta rowPow

/-- The same at the per-chain bound of the exact filter, `Bexact = 0.395613374350`. -/
theorem abort_le_exact (h3 : Row3 0.119194)
    (h5s : Row5inSExact (49117995 / 2) (12611 / 100000) (17398 / 10 ^ 5)) (x : Request) :
    uPr (Pre × (Fin 256 → C1Spec.Phase)) (fun ω => C1Spec.run x ω.1 256 ω.2 = none)
      ≤ Bexact ^ 256 + epsPow :=
  abort_le_of_rows_exact x (49117995 / 2) (90098125 / 2) (12611 / 100000) 36098785
    EarlyRows.row0 EarlyRows.row1 EarlyRows.row2 h3 (L3.row4in e4_ge) row4exExact_table
    (row5inEExact le_rfl e5_ge) h5s row5exExact_table (rowTinExact_table _ _) rowTexExact_table
    rowDelta rowPow

/-- **Theorem 8.1 at C1 with `M_0 = 0`, for the exact filter, from the two open rows.** For every
wire layout `W` and every request, P_256 with all offsets derived aborts with probability at most
`B^256 + ε_pow + ε_samp + ε_coll`. -/
theorem theorem81 (W : WireR) (h3 : Row3 0.119194)
    (h5s : Row5inSExact (49117995 / 2) (12611 / 100000) (17398 / 10 ^ 5)) :
    AbortBound (C1DerivedR W) :=
  abortBound_R W (abortBoundIdeal_exact h3 h5s)

/-- The same with `Bexact` in place of the `B` of `Target.lean`. -/
theorem theorem81_exact (W : WireR) (h3 : Row3 0.119194)
    (h5s : Row5inSExact (49117995 / 2) (12611 / 100000) (17398 / 10 ^ 5))
    (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ Bexact ^ 256 + epsPow + epsSamp + epsColl :=
  (hT_R W x).trans (add_le_add (add_le_add (abort_le_exact h3 h5s x) le_rfl) le_rfl)

/-- The kernel facts of `Pi3Rows.lean` that `L3Row.row3` takes. -/
theorem pi3Kernel : Pi3.Pi3Kernel :=
  ⟨fun k hk s => Pi3.coeff_sound k hk (Pi3.chk_all k hk) s, Pi3.total_le, Pi3.rowGF_le_rowP,
    Pi3.r6_spec, Pi3.r5_spec, Pi3.h1_spec⟩

/-- **Row `π_3`** (`L3Row.row3`). -/
theorem row3_table : Row3 0.119194 :=
  L3Row.row3 pi3Kernel

theorem ratio_eq : (1.0083621 : ℝ) = 10083621 / 10 ^ 7 := by norm_num

/-- **Row `T_5in`, range state, for the exact filter** at `E*_4` (`row5inSExact_final`), from the
two coefficient bounds of `L5Range.lean` and the L4 ratio of `L4Attempt.lean`. -/
theorem row5inSExact_range :
    Row5inSExact (49117995 / 2) (12611 / 100000) (17398 / 10 ^ 5) :=
  row5inSExact_final L5Range.even_coefficient L5Range.odd_coefficient
    (ratio_eq ▸ l4RatioExact le_rfl)

/-- **Theorem 8.1 at C1 with `M_0 = 0`, for the exact filter.** For every wire layout `W` and
every request, P_256 with all offsets derived aborts with probability at most
`B^256 + ε_pow + ε_samp + ε_coll`. -/
theorem theorem81_final (W : WireR) : AbortBound (C1DerivedR W) :=
  theorem81 W row3_table row5inSExact_range

/-- The same with `Bexact` in place of the `B` of `Target.lean`. -/
theorem theorem81_final_exact (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ Bexact ^ 256 + epsPow + epsSamp + epsColl :=
  theorem81_exact W row3_table row5inSExact_range x

end C1

/-! ## The final numeric step at `Bexact` -/

theorem exp_neg_128_le' : Real.exp (-128) ≤ 1 / (2.7182818283 : ℝ) ^ 128 := by
  have h : Real.exp 1 ^ 128 = Real.exp 128 := mod_cast Real.exp_one_pow 128
  have hpow : (2.7182818283 : ℝ) ^ 128 ≤ Real.exp 128 := by
    rw [← h]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 128
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hpow

set_option exponentiation.threshold 300 in
/-- `ε(0)` at `Bexact` is at most `1.93187 * 2^-163`. -/
theorem epsExact_le : Bexact ^ 256 + epsPow + epsSamp + epsColl ≤ 1.93187 / 2 ^ 163 := by
  have h := exp_neg_128_le'
  have hpow : epsPow ≤ 6419200 * (1 / (2.7182818283 : ℝ) ^ 128) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hrest : (0.395613374350 : ℝ) ^ 256 + 6419200 * (1 / (2.7182818283 : ℝ) ^ 128) +
      91652480 * (99 / 2 ^ 32) ^ 8 + 4465382391808 ^ 2 / 2 ^ 257 ≤ 1.93187 / 2 ^ 163 := by
    norm_num
  unfold Bexact epsSamp epsColl
  linarith

set_option exponentiation.threshold 300 in
/-- The bound of `AbortBound`, with the `B` of `Target.lean`, is at most `1.93187 * 2^-163`
(`Target.lean`'s `eps_le`, proved again in this environment). -/
theorem eps_le' : B ^ 256 + epsPow + epsSamp + epsColl ≤ 1.93187 / 2 ^ 163 := by
  have h := exp_neg_128_le'
  have hpow : epsPow ≤ 6419200 * (1 / (2.7182818283 : ℝ) ^ 128) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hrest : (0.451487605665 : ℝ) ^ 256 + 6419200 * (1 / (2.7182818283 : ℝ) ^ 128) +
      91652480 * (99 / 2 ^ 32) ^ 8 + 4465382391808 ^ 2 / 2 ^ 257 ≤ 1.93187 / 2 ^ 163 := by
    norm_num
  unfold B epsSamp epsColl
  linarith

theorem const_le_rpow : (1.93187 : ℝ) / 2 ^ 163 ≤ (2 : ℝ) ^ (-(16205 : ℝ) / 100) := by
  have hc : (1.93187 : ℝ) ^ 100 ≤ 2 ^ 95 := by norm_num
  have h1 : (1.93187 : ℝ) ≤ (2 : ℝ) ^ ((95 : ℝ) / 100) := by
    have h := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    calc (1.93187 : ℝ) = 193187 / 100000 := by norm_num
      _ ≤ (2 : ℝ) ^ ((19 : ℝ) / 20) := h
      _ = (2 : ℝ) ^ ((95 : ℝ) / 100) := by norm_num
  have h2 : (2 : ℝ) ^ (-(16205 : ℝ) / 100) = (2 : ℝ) ^ ((95 : ℝ) / 100) / 2 ^ 163 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    norm_num
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- **`ε(0) ≤ 2^-162.05` at `Bexact`.** -/
theorem epsExact_le_rpow :
    Bexact ^ 256 + epsPow + epsSamp + epsColl ≤ (2 : ℝ) ^ (-(16205 : ℝ) / 100) :=
  epsExact_le.trans const_le_rpow

/-- **`ε(0) ≤ 2^-162.05`** for the bound of `AbortBound` (`Target.lean`'s `eps_le_rpow`). -/
theorem eps_le_rpow' : B ^ 256 + epsPow + epsSamp + epsColl ≤ (2 : ℝ) ^ (-(16205 : ℝ) / 100) :=
  eps_le'.trans const_le_rpow

end AkitaOffset

end

#print axioms AkitaOffset.C1.rowTinExact_table
#print axioms AkitaOffset.C1.abortBoundIdeal_exact
#print axioms AkitaOffset.C1.theorem81
#print axioms AkitaOffset.C1.theorem81_exact
#print axioms AkitaOffset.C1.pi3Kernel
#print axioms AkitaOffset.C1.row3_table
#print axioms AkitaOffset.C1.row5inSExact_range
#print axioms AkitaOffset.C1.theorem81_final
#print axioms AkitaOffset.C1.theorem81_final_exact
#print axioms AkitaOffset.epsExact_le_rpow
#print axioms AkitaOffset.eps_le_rpow'
