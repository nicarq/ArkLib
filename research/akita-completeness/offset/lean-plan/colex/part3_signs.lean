section Signs

/-- Bit 1 is the sign `-1` (`signedMask`), which `maskOf` writes as `false`. -/
def bitSign : Fin 2 ≃ Bool where
  toFun x := decide (x = 0)
  invFun b := if b then 0 else 1
  left_inv := by decide
  right_inv := by decide

theorem testBit_digits {k : ℕ} (d : Fin k → Fin 2) (j : Fin k) :
    (finFunctionFinEquiv d).val.testBit j.val = decide (d j = 1) := by
  have h1 : (finFunctionFinEquiv.symm (finFunctionFinEquiv d)) j = d j := by
    rw [Equiv.symm_apply_apply]
  have h2 : ((finFunctionFinEquiv.symm (finFunctionFinEquiv d)) j).val =
      (finFunctionFinEquiv d).val / 2 ^ j.val % 2 := rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h2, h1]
  exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; rfl)

/-- A mask with support `A` whose signs are indexed by the positions of `A`. -/
def maskOn (A : Finset (Fin 128)) (σ : A → Bool) (i : Fin 128) : ℤ :=
  if h : i ∈ A then (if σ ⟨i, h⟩ then 1 else -1) else 0

theorem signedMask_digits (A : Finset (Fin 128)) (d : Fin #A → Fin 2) :
    signedMask A (finFunctionFinEquiv d).val =
      maskOn A (Equiv.arrowCongr (A.orderIsoOfFin rfl).toEquiv bitSign d) := by
  funext i
  unfold signedMask maskOn
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    obtain ⟨j, hj⟩ := (A.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    have hij : i = A.orderEmbOfFin rfl j := by
      rw [← coe_orderIsoOfFin_apply, hj]
    have hsymm : (A.orderIsoOfFin rfl).toEquiv.symm ⟨i, hi⟩ = j := by
      rw [← hj]
      exact (A.orderIsoOfFin rfl).symm_apply_apply j
    have hrank : #(A.filter (· < i)) = j.val := by
      rw [hij]
      exact card_filter_lt_orderEmb A rfl j
    rw [hrank, testBit_digits, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
      hsymm]
    rcases Fin.exists_fin_two.mp ⟨d j, rfl⟩ with h | h <;> rw [h] <;> rfl
  · simp only [hi, ↓reduceIte, ↓reduceDIte]

theorem maskOf_eq_maskOn (A : Finset (Fin 128)) (e : Fin 128 → Bool) :
    maskOf A e = maskOn A fun a => e a.val := by
  funext i
  unfold maskOf maskOn
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
  · simp only [hi, ↓reduceIte, ↓reduceDIte]

/-- **`range.md` H1, fair signs.** For a support `A`, the masks `signedMask A s` over all sign
words `s < 2^#A` are the masks `maskOf A e` over all sign patterns `e`, each obtained from
`2^(128 − #A)` patterns. So uniform sign bits give independent fair signs on the support. -/
theorem signs_fair (A : Finset (Fin 128)) (F : (Fin 128 → ℤ) → ℝ) :
    ∑ e : Fin 128 → Bool, F (maskOf A e) =
      2 ^ (128 - #A) * ∑ s ∈ range (2 ^ #A), F (signedMask A s) := by
  have h1 : ∑ s ∈ range (2 ^ #A), F (signedMask A s) = ∑ σ : A → Bool, F (maskOn A σ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun s => F (signedMask A s)) (2 ^ #A),
      ← Equiv.sum_comp finFunctionFinEquiv,
      ← Equiv.sum_comp (Equiv.arrowCongr (A.orderIsoOfFin rfl).toEquiv bitSign)]
    exact sum_congr rfl fun d _ => by rw [signedMask_digits]
  have h2 : ∑ e : Fin 128 → Bool, F (maskOf A e) =
      ∑ p : (A → Bool) × ({x // x ∉ A} → Bool), F (maskOn A p.1) := by
    rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ => Bool)]
    exact sum_congr rfl fun e _ => by rw [maskOf_eq_maskOn]; rfl
  have h3 : Fintype.card ({x // x ∉ A} → Bool) = 2 ^ (128 - #A) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [h2, Fintype.sum_prod_type, h1, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [sum_const, card_univ, h3, nsmul_eq_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat]

theorem sum_div_mod {M : Type*} [AddCommMonoid M] (a b : ℕ) (hb : 0 < b) (G : ℕ → ℕ → M) :
    ∑ c ∈ range (a * b), G (c / b) (c % b) = ∑ r ∈ range a, ∑ s ∈ range b, G r s := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 * b + p.2) (fun c => (c / b, c % b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    rw [mem_range]
    calc r * b + s < r * b + b := by omega
      _ = (r + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b h.1
  · intro c hc
    rw [mem_range] at hc
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hb⟩
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h.2,
      Nat.mod_eq_of_lt h.2, zero_add]
  · intro c _
    exact Nat.div_add_mod' c b
  · rintro ⟨r, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h.2,
      Nat.mod_eq_of_lt h.2, zero_add]

/-- Every 129-bit candidate decodes: its rank is the rank of a support. -/
theorem mask31_inRange (c : Fin (2 ^ 129)) : inRange31 c.val :=
  rank_lt _ (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.2 (by norm_num)))

/-- **`range.md` H1 and H2 for the model.** The mask `mask31` of a uniform 129-bit candidate
(the L1, L2 and L3 challenge answer of `Model.lean`) has the law `TopRows.maskE`: a support
uniform on the union of the cylinders `cyls` and independent fair signs. -/
theorem mask31_law (F : (Fin 128 → ℤ) → ℝ) :
    (∑ c : Fin (2 ^ 129), F (mask31 c.val)) / 2 ^ 129 = maskE F := by
  have hrow : ∀ r ∈ range (2 ^ 98), ∑ s ∈ range (2 ^ 31), F (signedMask (colexSet 128 31 r) s) =
      2 ^ 31 * ((∑ e : Fin 128 → Bool, F (maskOf (colexSet 128 31 r) e)) / 2 ^ 128) := by
    intro r hr
    have hcard : #(colexSet 128 31 r) = 31 := card_colexSet (rank_lt r (mem_range.mp hr))
    rw [signs_fair, hcard]
    norm_num
    ring
  rw [Fin.sum_univ_eq_sum_range (fun c => F (mask31 c)) (2 ^ 129)]
  unfold mask31
  rw [show (2 : ℕ) ^ 129 = 2 ^ 98 * 2 ^ 31 by norm_num,
    sum_div_mod (2 ^ 98) (2 ^ 31) (by positivity)
      (fun r s => F (signedMask (colexSet 128 31 r) s)),
    sum_congr rfl hrow, ← mul_sum,
    colex_first_ranks fun B => (∑ e : Fin 128 → Bool, F (maskOf B e)) / 2 ^ 128,
    show (2 : ℝ) ^ 129 = 2 ^ 31 * 2 ^ 98 by norm_num, mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Independent rows: for a product of functions of the masks of independent uniform candidates,
the expectation is the product of the `maskE` expectations. -/
theorem mask31_rows_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → (Fin 128 → ℤ) → ℝ) :
    (∑ a : ι → Fin (2 ^ 129), ∏ r, f r (mask31 (a r).val)) / (2 ^ 129) ^ Fintype.card ι =
      ∏ r, maskE (f r) := by
  simp_rw [← mask31_law]
  rw [prod_div_distrib, prod_const, card_univ, prod_univ_sum, Fintype.piFinset_univ]

end Signs

