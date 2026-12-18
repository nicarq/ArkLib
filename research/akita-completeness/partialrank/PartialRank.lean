import Mathlib

open Module Finset

namespace AkitaPartialRank

section Density

variable {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [AddCommGroup Y] [Module K Y]

theorem localDeficit (M : V →ₗ[K] W) (p : W →ₗ[K] Y) (d : ℕ)
    (budget : finrank K W ≤ finrank K (LinearMap.range M) + d) :
    finrank K (LinearMap.range p) ≤ finrank K (LinearMap.range (p.comp M)) + d := by
  let f := p.domRestrict (LinearMap.range M)
  have h : LinearMap.range f = LinearMap.range (p.comp M) := by
    ext y
    constructor
    · rintro ⟨⟨w, v, rfl⟩, rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨M v,v,rfl⟩,rfl⟩
  let g : LinearMap.ker f →ₗ[K] LinearMap.ker p :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker p => z.val) e))
  have a := f.finrank_range_add_finrank_ker
  have b := p.finrank_range_add_finrank_ker
  have c := LinearMap.finrank_le_finrank_of_injective inj
  rw [h] at a
  omega

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem eventCost [Fintype K] [Fintype V] [DecidableEq W] (M : V →ₗ[K] W)
    (s : Finset W) :
    #{x : V | M x ∈ s} ≤ s.card * Fintype.card K ^ finrank K (LinearMap.ker M) := by
  classical
  let bad := univ.filter (fun x : V => M x ∈ s)
  have cover : ∀ x ∈ bad, M x ∈ s := fun x hx => (mem_filter.mp hx).2
  calc
    bad.card = ∑ y ∈ s, #{x ∈ bad | M x = y} := card_eq_sum_card_fiberwise cover
    _ ≤ ∑ _y ∈ s, Fintype.card K ^ finrank K (LinearMap.ker M) := by
      refine sum_le_sum fun y _ => ?_
      let t := bad.filter (fun x => M x = y)
      by_cases h : t.Nonempty
      · obtain ⟨z,hz⟩ := h
        let g : t → LinearMap.ker M := fun x => ⟨x.val-z, by
          rw [LinearMap.mem_ker, map_sub, (mem_filter.mp x.property).2,
            (mem_filter.mp hz).2, sub_self]⟩
        have inj : Function.Injective g := fun _ _ e =>
          Subtype.ext (sub_left_inj.mp (congrArg Subtype.val e))
        have bound := Fintype.card_le_of_injective g inj
        rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := K)] at bound
        exact bound
      · change t.card ≤ _
        rw [not_nonempty_iff_eq_empty.mp h, card_empty]
        exact Nat.zero_le _
    _ = _ := by simp

omit [FiniteDimensional K W] in
theorem density [Fintype K] [Fintype V] [Fintype W] [DecidableEq W] (M : V →ₗ[K] W)
    (s : Finset W) (d : ℕ) (budget : finrank K W ≤ finrank K (LinearMap.range M) + d) :
    #{x : V | M x ∈ s} * Fintype.card W ≤
      s.card * Fintype.card V * Fintype.card K ^ d := by
  have h := M.finrank_range_add_finrank_ker
  refine (Nat.mul_le_mul_right _ (eventCost M s)).trans ?_
  rw [Module.card_eq_pow_finrank (K := K) (V := W),
    Module.card_eq_pow_finrank (K := K) (V := V), mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by omega))

theorem invisible (p : W →ₗ[K] Y) (L U : Submodule K W)
    (inc : L ≤ U) (m r e : ℕ) (cap : finrank K L ≤ m)
    (aux : r ≤ finrank K (LinearMap.range (p.domRestrict L)))
    (fee : finrank K U ≤ finrank K L + e) :
    finrank K (U ⊓ LinearMap.ker p : Submodule K W) + r ≤ m + e := by
  have h := (p.domRestrict U).finrank_range_add_finrank_ker
  have le : LinearMap.range (p.domRestrict L) ≤ LinearMap.range (p.domRestrict U) := by
    rintro y ⟨⟨x,hx⟩,rfl⟩
    exact ⟨⟨x,inc hx⟩,rfl⟩
  have a := Submodule.finrank_mono le
  have he : (LinearMap.ker (p.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker p := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hp⟩
      exact ⟨⟨x,hx⟩,hp,rfl⟩
  have b := (Submodule.equivSubtypeMap U (LinearMap.ker (p.domRestrict U))).finrank_eq
  rw [he] at b
  omega

end Density

theorem sumAndDifference {R : Type*} [CommRing R] (a b x x' y y' : R)
    (unit : IsUnit (a-b)) (sum : x+y = x'+y') (slot : a*x+b*y = a*x'+b*y') :
    (x,y) = (x',y') := by
  have h : x = x' := by
    apply unit.mul_right_inj.mp
    linear_combination slot - b * sum
  exact Prod.ext h (add_left_cancel (h ▸ sum))

theorem halfDual {K : Type*} [Field K] (σ x y : K) (nz : σ ≠ 0)
    (single : y = σ*x) (half : x = 0 ∨ y = 0) : x = 0 ∧ y = 0 := by
  rcases half with h|h
  · exact ⟨h,by rw [single,h,mul_zero]⟩
  · exact ⟨(mul_eq_zero.mp (single.symm.trans h)).resolve_left nz,h⟩

theorem energy (a b : ℝ) : (a+b)^2+(b-a)^2 = 2*a^2+2*b^2 := by ring

theorem splitPrice (f g : ℝ → ℝ) (a b : ℝ)
    (S : Set ℝ) (conv : ConvexOn ℝ S f) (ma : 2*a ∈ S) (mb : 2*b ∈ S)
    (ha : f (2*a) ≤ g (2*a)) (hb : f (2*b) ≤ g (2*b)) :
    f (a+b) ≤ (g (2*a) + g (2*b))/2 := by
  have h := conv.2 ma mb (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*(2*a)+1/2*(2*b) = a+b by ring] at h
  linarith

theorem lowerSlot (start r x j : ℕ) (s : start = 18 ∨ start = 132)
    (hx : x ≤ r) (hj : j ≤ r) (diff : x ≠ r ∨ j ≠ r) :
    (256*x+start+2*j)/6 < (256*r+start+2*r)/6 := by omega

theorem diagonal (r : ℕ) (hr : r < 60) :
    (256*r+18+2*r)%6 = 0 ∧ (256*r+132+2*r)%6 = 0 ∧ 132+2*r+5 < 256 := by omega

theorem disjoint (r s i j : ℕ) (lt : r < s) (hi : i < 256) (hj : 16 ≤ j) (lo : 66 ≤ r) :
    (256*r+i-16768)/11 < (256*s+j-16768)/11 := by omega

theorem liftA (X z : Polynomial ℤ) :
    (1+X)*z*X^2047 - z*(X^2047-1) = (1+X^2048)*z := by
  rw [show (2048:ℕ) = 2047+1 from rfl, pow_succ]
  ring

theorem maskCharge : 240 * 9^64 * 2^45 < (2:ℕ)^256 := by norm_num

theorem deficitLimit : 42*1024*32+7400+8 < (5957-24*23)*256 ∧
    (5957-24*23)*256 ≤ 43*1024*32 := by decide

end AkitaPartialRank
