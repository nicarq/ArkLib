import Pool.ImageShifts

namespace PooledCost.QuarterShift

open Module LinearMap Submodule

variable {L U W : Type} [Field L]
  [AddCommGroup U] [Module L U] [FiniteDimensional L U]
  [AddCommGroup W] [Module L W]

def interior (x : U ≃ₗ[L] U) (S : Submodule L U) : ℕ → Submodule L U
  | 0 => S
  | n + 1 => S ⊓ (interior x S n).comap x.toLinearMap

theorem loss (x : U ≃ₗ[L] U) (S : Submodule L U) (a : ℕ)
    (ha : finrank L (S ⊔ S.comap x.toLinearMap : Submodule L U) ≤ finrank L S + a)
    (n : ℕ) : finrank L S ≤ finrank L (interior x S n) + n * a := by
  induction n with
  | zero =>
    rw [interior, Nat.zero_mul, Nat.add_zero]
  | succ n ih =>
    have h : interior x S n ≤ S := by
      cases n with
      | zero => exact le_rfl
      | succ => exact inf_le_left
    have hsub : S ⊔ (interior x S n).comap x.toLinearMap ≤ S ⊔ S.comap x.toLinearMap :=
      sup_le_sup_left (comap_mono h) S
    have hdim := (finrank_mono hsub).trans ha
    have hr := finrank_sup_add_finrank_inf_eq S ((interior x S n).comap x.toLinearMap)
    have hc : finrank L ((interior x S n).comap x.toLinearMap) = finrank L (interior x S n) := by
      rw [← x.finrank_map_eq ((interior x S n).comap x.toLinearMap),
        map_comap_eq_of_surjective (f := x.toLinearMap) x.surjective]
    rw [interior, Nat.succ_mul]
    omega

theorem scalar (x : U ≃ₗ[L] U) (S : Submodule L U) (f : U →ₗ[L] W) (a : ℕ)
    (ha : finrank L (S ⊔ S.comap x.toLinearMap : Submodule L U) ≤ finrank L S + a)
    (h : ∀ u v : U, f u = f v → f (x u) = f (x v) → f (x (x u)) = f (x (x v)) →
      f (x (x (x u))) = f (x (x (x v))) → u = v) :
    finrank L S ≤ 4 * finrank L (S.map f) + 3 * a := by
  let A := interior x S 3
  let B := S.map f
  let i : A →ₗ[L] U := A.subtype
  let t := x.toLinearMap
  let p : A →ₗ[L] B := (f.comp i).codRestrict B fun u => mem_map_of_mem (f := f) u.property.1
  let q : A →ₗ[L] B := (f.comp (t.comp i)).codRestrict B fun u =>
    mem_map_of_mem (f := f) u.property.2.1
  let r : A →ₗ[L] B := (f.comp (t.comp (t.comp i))).codRestrict B fun u =>
    mem_map_of_mem (f := f) u.property.2.2.1
  let s : A →ₗ[L] B := (f.comp (t.comp (t.comp (t.comp i)))).codRestrict B fun u =>
    mem_map_of_mem (f := f) u.property.2.2.2
  have hinj : Function.Injective ((p.prod q).prod (r.prod s)) := by
    intro u v huv
    apply Subtype.ext
    apply h
    · exact congrArg (fun t => (t.1.1 : W)) huv
    · exact congrArg (fun t => (t.1.2 : W)) huv
    · exact congrArg (fun t => (t.2.1 : W)) huv
    · exact congrArg (fun t => (t.2.2 : W)) huv
  have hd := finrank_le_finrank_of_injective hinj
  rw [finrank_prod, finrank_prod] at hd
  change finrank L (interior x S 3) ≤
    finrank L (S.map f) + finrank L (S.map f) + (finrank L (S.map f) + finrank L (S.map f)) at hd
  have he := loss x S a ha 3
  omega

theorem pair (x : U ≃ₗ[L] U) (S : Submodule L U) (f : U →ₗ[L] W) (a : ℕ)
    (ha : finrank L (S ⊔ S.map x.toLinearMap : Submodule L U) ≤ finrank L S + a)
    (h : ∀ u v u' v' : U, f u = 0 → f v = 0 → f u' = 0 → f v' = 0 →
      u + x v = u' + x v' → u = u' ∧ v = v') :
    finrank L S ≤ 2 * finrank L (S.map f) + a := by
  let g := f.comp S.subtype
  let i : g.ker →ₗ[L] U := S.subtype.comp g.ker.subtype
  let B := S ⊔ S.map x.toLinearMap
  let j := i.coprod (x.toLinearMap.comp i)
  have hj : Function.Injective j := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ he
    have heq := h (i u) (i v) (i u') (i v') u.property v.property u'.property v'.property he
    exact Prod.ext (Subtype.ext (Subtype.ext heq.1)) (Subtype.ext (Subtype.ext heq.2))
  let k := j.codRestrict B fun z =>
    Submodule.add_mem_sup z.1.val.property (mem_map_of_mem (f := x.toLinearMap) z.2.val.property)
  have hk : Function.Injective k := fun _ _ he => hj (congrArg Subtype.val he)
  have hd := finrank_le_finrank_of_injective hk
  rw [finrank_prod] at hd
  have he := finrank_range_add_finrank_ker g
  have hi : g.range ≤ S.map f := by
    rintro _ ⟨u,rfl⟩
    exact mem_map_of_mem (f := f) u.property
  have hr := finrank_mono hi
  change finrank L B ≤ finrank L S + a at ha
  omega

theorem four (x : U ≃ₗ[L] U) (S : Submodule L U) (f : U →ₗ[L] W) (a : ℕ)
    (B : Submodule L U) (ha : finrank L B ≤ finrank L S + a)
    (hb : ∀ u v w z : U, u ∈ S → v ∈ S → w ∈ S → z ∈ S →
      (u + x v) + (x (x w) + x (x (x z))) ∈ B)
    (h : ∀ u v w z : U, f u = 0 → f v = 0 → f w = 0 → f z = 0 →
      (u + x v) + (x (x w) + x (x (x z))) = 0 → u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0) :
    3 * finrank L S ≤ 4 * finrank L (S.map f) + a := by
  let g := f.comp S.subtype
  let i : g.ker →ₗ[L] U := S.subtype.comp g.ker.subtype
  let t := x.toLinearMap
  let j := (i.coprod (t.comp i)).coprod
    ((t.comp (t.comp i)).coprod (t.comp (t.comp (t.comp i))))
  have hj : Function.Injective j := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    rintro ⟨⟨u,v⟩,⟨w,z⟩⟩ he
    have heq := h (i u) (i v) (i w) (i z) u.property v.property w.property z.property he
    exact Prod.ext (Prod.ext (Subtype.ext (Subtype.ext heq.1)) (Subtype.ext (Subtype.ext heq.2.1)))
      (Prod.ext (Subtype.ext (Subtype.ext heq.2.2.1)) (Subtype.ext (Subtype.ext heq.2.2.2)))
  let k := j.codRestrict B fun z => hb _ _ _ _
    z.1.1.val.property z.1.2.val.property z.2.1.val.property z.2.2.val.property
  have hk : Function.Injective k := fun _ _ he => hj (congrArg Subtype.val he)
  have hd := finrank_le_finrank_of_injective hk
  rw [finrank_prod, finrank_prod] at hd
  have he := finrank_range_add_finrank_ker g
  have hi : g.range ≤ S.map f := by
    rintro _ ⟨u,rfl⟩
    exact mem_map_of_mem (f := f) u.property
  have hr := finrank_mono hi
  omega

end PooledCost.QuarterShift
