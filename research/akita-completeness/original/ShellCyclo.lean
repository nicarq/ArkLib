import ExactShell

open AkitaFilter Finset

namespace AkitaOriginal.Stock.Incidence

noncomputable section
section Resultant
open Polynomial

private def maskPoly (c : Fin 32 → ℤ) : ℤ[X] :=
  ∑ i : Fin 32, C (c i) * X ^ i.val

private theorem maskPoly_ne {c : Fin 32 → ℤ} (hc : c ≠ 0) : maskPoly c ≠ 0 := by
  intro h
  apply hc
  funext i
  have he := congrArg (fun p : ℤ[X] => p.coeff i.val) h
  simp [maskPoly, Fin.val_inj] at he
  exact he

private theorem maskPoly_degree (c : Fin 32 → ℤ) : (maskPoly c).natDegree ≤ 31 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem degree32 {K : Type} [Field K] : (X ^ 32 + 1 : K[X]).natDegree = 32 := by
  simp

private theorem monic32 : (X ^ 32 + 1 : ℂ[X]).Monic := by
  simpa using (monic_X_pow_add_C (1 : ℂ) (by decide : 32 ≠ 0))

private theorem resultant_nonzero {c : Fin 32 → ℤ} (hc : c ≠ 0) :
    resultant (X ^ 32 + 1) (maskPoly c) ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hinj : Function.Injective φ := Int.cast_injective
  have hi : Irreducible (X ^ 32 + 1 : ℚ[X]) := by
    have he : (cyclotomic 64 ℚ) = X ^ 32 + 1 := by
      rw [show 64 = 2 ^ (5+1) by rfl, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
      simp [Finset.sum_range_succ, add_comm]
    exact he ▸ cyclotomic.irreducible_rat (by decide : 0 < 64)
  have hp : ((maskPoly c).map φ) ≠ 0 :=
    fun h => maskPoly_ne hc (Polynomial.map_injective φ hinj (by rw [h, Polynomial.map_zero]))
  have hcp : IsCoprime ((X ^ 32 + 1 : ℤ[X]).map φ) ((maskPoly c).map φ) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    refine hi.coprime_iff_not_dvd.mpr fun hd => ?_
    have hl := natDegree_le_of_dvd hd hp
    rw [natDegree_map_eq_of_injective hinj, degree32] at hl
    exact (by decide : ¬32 ≤ 31) (hl.trans (maskPoly_degree c))
  intro he
  apply ((resultant_eq_zero_iff (f := (X ^ 32 + 1 : ℤ[X]).map φ)
    (g := (maskPoly c).map φ)).mp ?_).2 hcp
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map, he, map_zero]

private def embedding : Fin 32 ↪ ℂ where
  toFun k := oddRoot 32 k.val
  inj' := by
    intro i j he
    dsimp only at he
    rw [oddRoot_eq_pow i.val, oddRoot_eq_pow j.val] at he
    have := (zeta_primitive (d := 32)).pow_inj (by omega : 2*i.val+1 < 2*32)
      (by omega : 2*j.val+1 < 2*32) he
    exact Fin.ext (by omega)

private theorem root_list : (X ^ 32 + 1 : ℂ[X]).roots = (univ.map embedding).val := by
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (univ.map embedding).nodup).mpr ?_) ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp (show x ∈ univ.map embedding from hx)
    rw [mem_roots monic32.ne_zero, IsRoot.def]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    change oddRoot 32 i.val ^ 32 + 1 = 0
    rw [oddRoot_pow, neg_add_cancel]
  · refine (card_roots' _).trans ?_
    simp

private theorem resultant_eval (c : Fin 32 → ℤ) :
    (resultant (X ^ 32 + 1) (maskPoly c) : ℤ) =
      ∏ i : Fin 32, AkitaFilter.eval c (oddRoot 32 i.val) := by
  let φ := Int.castRingHom ℂ
  have hinj : Function.Injective φ := Int.cast_injective
  change φ (resultant _ _) = _
  rw [← resultant_map_map, ← natDegree_map_eq_of_injective hinj (X ^ 32 + 1),
      ← natDegree_map_eq_of_injective hinj (maskPoly c),
      resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _)]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    monic32.leadingCoeff, one_pow, one_mul, root_list]
  rw [← prod_eq_multiset_prod, Finset.prod_map]
  refine prod_congr rfl fun i _ => ?_
  simp [maskPoly, Polynomial.map_sum, eval_finsetSum, AkitaFilter.eval, embedding, φ]
  rfl

theorem product_lower {c : Fin 32 → ℤ} (hc : c ≠ 0) :
    1 ≤ ∏ i : Fin 32, ‖AkitaFilter.eval c (oddRoot 32 i.val)‖ := by
  rw [← norm_prod, ← resultant_eval]
  have h := Int.one_le_abs (resultant_nonzero hc)
  rw [Complex.norm_intCast]
  exact_mod_cast h

end Resultant

private theorem orthogonal (i j : Fin 32) :
    ∑ k : Fin 32, oddRoot 32 k.val ^ i.val * (starRingEnd ℂ) (oddRoot 32 k.val ^ j.val) =
      if i = j then 32 else 0 := by
  let z := oddRoot 32 0
  have h (k : Fin 32) : oddRoot 32 k.val ^ i.val * (starRingEnd ℂ) (oddRoot 32 k.val ^ j.val) =
      (z ^ i.val * (starRingEnd ℂ) z ^ j.val) *
        (z ^ (2 * i.val) * (starRingEnd ℂ) z ^ (2 * j.val)) ^ k.val := by
    rw [oddRoot_eq_pow k.val, map_pow, map_pow, ← pow_mul, ← pow_mul, mul_pow,
      ← pow_mul, ← pow_mul, mul_mul_mul_comm,
      ← pow_add, ← pow_add]
    simp only [z, show i.val + 2 * i.val * k.val = (2 * k.val + 1) * i.val by ring,
      show j.val + 2 * j.val * k.val = (2 * k.val + 1) * j.val by ring]
  simp_rw [h]
  rw [← mul_sum]
  unfold z
  rw [sum_zeta_pow (by omega) (by omega) ⟨i.val+j.val, by omega⟩]
  by_cases he : i = j
  · subst j
    rw [← mul_pow, zeta_mul_conj]
    simp
  · have hne : 2 * i.val ≠ 2 * j.val := by omega
    simp [hne, he]

private theorem energy_identity (c : Fin 32 → ℤ) (k : Fin 32) :
    ((‖eval c (oddRoot 32 k.val)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 32, ∑ j : Fin 32, ((c i : ℂ) * c j) *
        (oddRoot 32 k.val ^ i.val * (starRingEnd ℂ) (oddRoot 32 k.val ^ j.val)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold eval
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_intCast]
  ring

theorem parseval (c : Fin 32 → ℤ) :
    ∑ k : Fin 32, ‖eval c (oddRoot 32 k.val)‖ ^ 2 = 32 * ∑ j, (c j : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [energy_identity]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp
  ring

private theorem am_product (S : Finset (Fin 32)) (hS : S.card = 30)
    (f : Fin 32 → ℝ) :
    ∏ i ∈ S, f i ≤ ((∑ i ∈ S, f i ^ 2) / 30) ^ 15 := by
  have h := Real.geom_mean_le_arith_mean S (fun _ => 1) (fun i => f i ^ 2)
    (fun _ _ => zero_le_one) (by simp [hS]) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, hS] at h
  have hle := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg (fun i _ => sq_nonneg _)) _) h 30
  rw [Real.rpow_inv_natCast_pow (by positivity) (by decide), prod_pow] at hle
  norm_num at hle
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul]
  exact hle

private theorem mirror_norm (c : Fin 32 → ℤ) :
    ‖eval c (oddRoot 32 31)‖ = ‖eval c (oddRoot 32 0)‖ := by
  have he : oddRoot 32 31 = (starRingEnd ℂ) (oddRoot 32 0) := by
    unfold oddRoot
    rw [← Complex.exp_conj]
    conv_rhs => rw [← Complex.exp_periodic _]
    simp only [map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  rw [he, eval_conj, Complex.norm_conj]

theorem value_lower {c : Fin 32 → ℤ} (hc : c ≠ 0) {u : ℝ}
    (hu : (∑ j, (c j : ℝ) ^ 2) ≤ u) :
    1 ≤ ‖eval c (oddRoot 32 0)‖ ^ 2 * (16 * u / 15) ^ 15 := by
  let f := fun k : Fin 32 => ‖eval c (oddRoot 32 k.val)‖
  let S := ((univ : Finset (Fin 32)).erase 0).erase 31
  have hS : S.card = 30 := by decide
  have hp : (∏ i, f i) = f 0 ^ 2 * ∏ i ∈ S, f i := by
    have hm : f 31 = f 0 := mirror_norm c
    rw [← mul_prod_erase univ f (mem_univ 0),
      ← mul_prod_erase _ f (show 31 ∈ (univ : Finset (Fin 32)).erase 0 by decide),
      hm, ← mul_assoc, sq]
  have hsum : ∑ i ∈ S, f i ^ 2 ≤ 32 * u := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans ?_
    exact (parseval c).le.trans (by linarith)
  refine (product_lower hc).trans (hp.le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  exact (am_product S hS f).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) 15)

end
end AkitaOriginal.Stock.Incidence
