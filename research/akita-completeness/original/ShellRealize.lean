import ShellSum
open Finset AkitaFilter
namespace AkitaOriginal.Stock.Incidence.Cert
attribute [local irreducible] shell

private def site (n : ℕ) : Fin 32 := ⟨n%32,by omega⟩

private theorem distinct {i : ℕ} (hi : i < 8990) :
    Function.Injective (fun j : Fin 4 => site (direction i j.val)) := by
  have h := valid hi
  unfold good at h
  obtain ⟨_,_,_,_,_,_,_,h01,h02,h03,h12,h13,h23⟩ :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  intro a b he
  have hd : direction i a.val % 32 = direction i b.val % 32 := congrArg Fin.val he
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hd h01
  · exact absurd hd h02
  · exact absurd hd h03
  · exact absurd hd.symm h01
  · rfl
  · exact absurd hd h12
  · exact absurd hd h13
  · exact absurd hd.symm h02
  · exact absurd hd.symm h12
  · rfl
  · exact absurd hd h23
  · exact absurd hd.symm h03
  · exact absurd hd.symm h13
  · exact absurd hd.symm h23
  · rfl

private theorem realize (n : Fin 4 → ℕ) (hn : Function.Injective (fun j => site (n j))) :
    ∃ c ∈ shell 32 4, value c = ∑ j, η^(n j) := by
  let d (j : Fin 4) := site (n j)
  change Function.Injective d at hn
  let s (j : Fin 4) := (-1:ℤ)^(n j / 32)
  let c (k : Fin 32) := ∑ j : Fin 4, if d j = k then s j else 0
  have hd (j) : c (d j) = s j := by
    unfold c
    rw [sum_eq_single j]
    · simp
    · intro k _ hk
      exact ite_eq_right (fun he => hk (hn he))
    · simp
  have h0 (k) (hk : k ∉ univ.image d) : c k = 0 := by
    exact sum_eq_zero fun j _ => ite_eq_right (fun h => hk (mem_image.mpr ⟨j,mem_univ _,h⟩))
  have he : {k ∈ (univ : Finset (Fin 32)) | c k ≠ 0} = univ.image d := by
    ext k
    rw [mem_filter, and_iff_right (mem_univ _)]
    refine ⟨fun hk => Classical.byContradiction fun hm => hk (h0 k hm),fun hk => ?_⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    rw [hd]
    unfold s
    exact pow_ne_zero _ (by norm_num)
  refine ⟨c,(mem_shell (c:=c) (w:=4)).mpr ⟨?_,?_⟩,?_⟩
  · intro k
    by_cases hk : k ∈ univ.image d
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hk
      rw [hd]
      exact Or.inr (neg_one_pow_eq_or _ _)
    · exact Or.inl (h0 k hk)
  · rw [he,card_image_of_injective _ hn,card_univ,Fintype.card_fin]
  · change (∑ k : Fin 32, (c k:ℂ)*η^k.val) = _
    rw [← sum_subset (f:=fun k : Fin 32 => (c k:ℂ)*η^k.val) (subset_univ (univ.image d))
      (fun k _ hk => by rw [h0 k hk,Int.cast_zero,zero_mul]),sum_image hn.injOn]
    apply sum_congr rfl
    intro j _
    rw [hd]
    simp only [s,d,site,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [← show η ^ 32 = -1 from oddRoot_pow _,←pow_mul,mul_comm,←pow_add,Nat.mod_add_div]

theorem point_mem (x : Index) : ∃ c ∈ shell 32 4, value c = point x := by
  obtain ⟨i,k⟩ := x
  simp only [point,z,mul_sum,←pow_add]
  apply realize
  have he (n : ℕ) : site (k.val + n) = site k.val + site n := by
    apply Fin.ext
    rw [Fin.val_add]
    exact Nat.add_mod _ _ _
  simp only [he]
  intro a b h
  exact distinct i.isLt (add_left_cancel h)

end AkitaOriginal.Stock.Incidence.Cert
