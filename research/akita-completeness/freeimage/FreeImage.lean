import Mathlib

open Finset

namespace AkitaFreeImage

theorem privateBlock {ι R : Type*} [Fintype ι] [CommRing R]
    (b : R) (hb : (1 + (Fintype.card ι : R)) * b = 1) (y : ι → R) :
    ∃ x : ι → R, ∀ i, x i + ∑ j, x j = y i := by
  let a := ∑ j, y j
  refine ⟨fun i => y i - b*a, fun i => ?_⟩
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  change y i - b*a + (a - Fintype.card ι * (b*a)) = y i
  linear_combination -a * hb

theorem independentChanges {U T V : Type*} [AddCommGroup U] [AddCommGroup T]
    [AddCommGroup V] (g : U →+ T) (h : U →+ V)
    (change : ∀ t, ∃ u, g u = t ∧ h u = 0) (x y : T) (v : V) :
    Nonempty ({u // g u = x ∧ h u = v} ≃ {u // g u = y ∧ h u = v}) := by
  obtain ⟨a, ha, hb⟩ := change (y-x)
  refine ⟨⟨fun u => ⟨u.val+a, ?_⟩, fun u => ⟨u.val-a, ?_⟩, ?_, ?_⟩⟩
  · rw [map_add,map_add,u.property.1,u.property.2,ha,hb]
    exact ⟨by abel,add_zero _⟩
  · rw [map_sub,map_sub,u.property.1,u.property.2,ha,hb]
    exact ⟨by abel,sub_zero _⟩
  · intro u
    exact Subtype.ext (add_sub_cancel_right u.val a)
  · intro u
    exact Subtype.ext (sub_add_cancel u.val a)

theorem distinctPivots {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c : ι → Finset α) (used : Finset α) (p : ℕ) (hu : #used ≤ p)
    (one : ∀ i, 0 < #(c i \ used))
    (pairs : ∀ k : ℕ, 2 ≤ k → k ≤ Fintype.card ι →
      #{i | k-1 ≤ #{j | j ≠ i ∧ #(c i ∪ c j) < k+p}} < k) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ c i \ used := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i => c i \ used)).mp
  intro s
  by_cases hs : #s < 2
  · rcases s.eq_empty_or_nonempty with he|⟨i, hi⟩
    · simp [he]
    have hle := card_le_card (show c i \ used ⊆ s.biUnion (fun i => c i \ used) from
      fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩)
    have := one i
    omega
  by_contra! bad
  apply (not_le_of_gt (pairs #s (by omega) (card_le_univ s)))
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← card_erase_of_mem hi]
  apply card_le_card
  intro j hj
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
  have sub : (c i ∪ c j) \ used ⊆ s.biUnion (fun i => c i \ used) := by
    intro x hx
    obtain ⟨h, hx⟩ := mem_sdiff.mp hx
    rcases mem_union.mp h with h|h
    · exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨h, hx⟩⟩
    · exact mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨h, hx⟩⟩
  have h1 := card_le_card sub
  have h2 := le_card_sdiff used (c i ∪ c j)
  omega

theorem oneBadDiagonal {n : ℕ} {K : Type*} [Field K]
    (A B : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (agree : ∀ i j, i ≠ 0 ∨ j ≠ 0 → A i j = B i j)
    (pivot : (A.submatrix Fin.succ Fin.succ).det ≠ 0)
    (hA : A.det = 0) (hB : B.det = 0) : A 0 0 = B 0 0 := by
  have h : A.det - B.det = 0 := by rw [hA,hB,sub_zero]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, ← sum_sub_distrib,
    Fin.sum_univ_succ] at h
  have eq (j : Fin (n+1)) : A.submatrix Fin.succ j.succAbove =
      B.submatrix Fin.succ j.succAbove := by
    ext i k
    exact agree _ _ (.inl (Fin.succ_ne_zero i))
  simp only [← eq, agree 0 _ (.inr (Fin.succ_ne_zero _)),
    sub_self, sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero] at h
  have e0 := eq 0
  rw [Fin.succAbove_zero] at e0
  rw [← e0] at h
  exact mul_right_cancel₀ pivot (sub_eq_zero.mp h)

theorem oneRawLayer {W L K : Type*} [Fintype W] [Fintype L]
    (other : W → L) (digit : W → K) (joint : Function.Injective fun x => (other x, digit x))
    (bad : Finset W) (unique : ∀ x ∈ bad, ∀ y ∈ bad, other x = other y → digit x = digit y) :
    #bad ≤ Fintype.card L := by
  have inj : Set.InjOn other bad := by
    intro x hx y hy h
    exact joint (Prod.ext h (unique x hx y hy h))
  classical
  rw [← card_image_of_injOn inj]
  exact card_le_univ _

theorem twoMasks {R : Type*} [CommRing R] (c t u x x' y y' : R)
    (ht : IsUnit t) (hu : IsUnit u)
    (h : c+t*x = c+t*x') (k : c+u*y = c+u*y') : (x,y) = (x',y') :=
  Prod.ext (ht.mul_right_inj.mp (add_left_cancel h)) (hu.mul_right_inj.mp (add_left_cancel k))

theorem liftUnit {R : Type*} [CommRing R] [CharP R 8] (x y z : R) (h : x*y=1+2*z) :
    IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨y * (1-2*z+4*z^2), ?_⟩
  rw [← mul_assoc, h]
  have h8 : (8 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 8
  calc
    _ = 1+8*z^3 := by ring
    _ = 1 := by rw [h8,zero_mul,add_zero]

theorem masksShort (x y : ℤ) (a : -2 ≤ x) (b : x ≤ 2)
    (c : -2 ≤ y) (d : y ≤ 2) (h : x % 8 = y % 8) : x = y := by omega

theorem degreePivots (r : ℕ) (h : 0 < r) : 8*(4*r+2) ≤ 48*r := by omega

theorem hankelOverlap (r j : ℕ) (hr : 0 < r) (hj : j < 511) :
    j ≤ 255+r ∨ 255-r ≤ j := by omega

theorem nativeLayer : ∀ s : Fin 11, ∃ w : Fin 2, (8*s.val+w.val)%11 < 10 := by decide

theorem noSharedGroup (r s i j : ℕ) (hrs : r < s) (hi : i < 256) (hj : 16 ≤ j) :
    (8*(256*r+i)+1)/11 < 8*(256*s+j)/11 := by omega

theorem pressure (d : ℕ) (hd : d ≤ 24) : d+3+5+45 ≤ 77 := by omega

theorem listGap :
    5368+5*2048+32*128 < 31*768 ∧
    2*(5368+5*1024)+32*64 < 31*768 ∧
    32*768 < 2*(5368+6*1024)+32*64 := by decide

theorem pairsRare : 62736 * 9^64 * 2^37 < (2:ℕ)^256 := by norm_num

theorem rootsShort : 2*7*(1+128+128^2+128^3+128^4) < (4294967197:ℕ) := by norm_num

end AkitaFreeImage
