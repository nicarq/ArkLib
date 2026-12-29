import PoolAdmission

open Finset EarlyRows AkitaAnnulus
open scoped Classical
noncomputable section
namespace AkitaOriginal.Stock
attribute [local irreducible] AkitaFilter.shell

private theorem support_sum {n k : ℕ} {A : Finset (Fin n → ℤ)}
    (ha : ∀ c ∈ A, (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #(univ.filter fun i => c i ≠ 0) = k)
    (F : (Fin n → ℤ) → ℝ) (hF : ∀ c, 0 ≤ F c) :
    ∑ c ∈ A, F c ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ∑ σ ∈ range (2 ^ k), F (signedMask S σ) := by
  let W := (univ : Finset (Fin n)).powersetCard k ×ˢ range (2 ^ k)
  let m := fun a : Finset (Fin n) × ℕ => signedMask a.1 a.2
  have hs : A ⊆ W.image m := by
    intro c hc
    obtain ⟨hw, hk⟩ := ha c hc
    obtain ⟨s, h, e⟩ := exists_signs _ hk c hw (fun i => by simp)
    exact mem_image.mpr ⟨(_, s), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hk⟩, mem_range.mpr h⟩, e⟩
  have hi : Set.InjOn m W := by
    rintro ⟨S, a⟩ hS ⟨T, b⟩ hT he
    obtain ⟨h, ha⟩ := mem_product.mp hS
    have hb := (mem_product.mp hT).2
    change signedMask S a = signedMask T b at he
    have hs := congrArg (fun c : Fin n → ℤ => univ.filter fun i => c i ≠ 0) he
    simp only [signedMask_support] at hs
    subst T
    exact Prod.ext rfl (signedMask_signs_inj S (mem_powersetCard.mp h).2
      (mem_range.mp ha) (mem_range.mp hb) he)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun c _ _ => hF c)).trans
  rw [sum_image hi, sum_product]

private theorem core_exp_sum (b : Fin 128 → ℝ) :
    ∑ c ∈ core, Real.exp (∑ i, (c i : ℝ) * b i) ≤
      (#(AkitaFilter.shell 128 31) : ℝ) *
      ((∑ i, Real.cosh (b i)) / 128) ^ 31 := by
  refine (support_sum (A := core) (k := 31) (fun c (hc : c ∈ core) => ((mem_core c).mp hc).1)
    (fun c => Real.exp (∑ i, (c i : ℝ) * b i))
    (fun c => (Real.exp_pos _).le)).trans ?_
  have hc := TopRows.esym_le (fun i => (Real.cosh_pos (b i)).le) univ 31
  rw [card_univ, Fintype.card_fin, TopRows.esym] at hc
  simp only [Nat.cast_ofNat] at hc
  rw [AkitaFilter.card_shell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm _ (2 ^ 31 : ℝ),
    mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ 31))
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 ^ 31)).mp
    (sign_avg S 31 (mem_powersetCard.mp hS).2.le b).le

theorem core_mgf (hc : 13 * #(AkitaFilter.shell 128 31) ≤ 20 * #core)
    (t : Fin 128 → ℝ) (θ : ℝ) :
    mean (fun c => Real.exp (θ * rowDot t c)) ≤
    20 / 13 * ((∑ i, Real.cosh (θ * t i)) / 128) ^ 31 := by
  let F := fun (c : Fin 128 → ℤ) => Real.exp (∑ i, (c i : ℝ) * (θ * t i))
  have he (c : ↥core) : Real.exp (θ * rowDot t c) = F c.val := by
    unfold F rowDot
    rw [mul_sum]
    apply congrArg Real.exp
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he]
  rw [mean, ← mul_sum, Fintype.card_coe, sum_coe_sort, inv_mul_le_iff₀
    (show (0 : ℝ) < #core by exact_mod_cast card_pos.mpr core_nonempty)]
  refine (core_exp_sum (fun i => θ * t i)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : 13 * (#(AkitaFilter.shell 128 31) : ℝ) ≤ 20 * #core := by exact_mod_cast hc
  linarith only [h]

end AkitaOriginal.Stock
