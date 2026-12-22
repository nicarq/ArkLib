import Mathlib.GroupTheory.Index

namespace PooledCost.MaskParity

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def twice (G : Type) [AddCommGroup G] : G →+ G where
  toFun x := x + x
  map_zero' := add_zero 0
  map_add' x y := add_add_add_comm x y x y

theorem restricted (f : A →+ B) (H : AddSubgroup A) :
    Nat.card ↥(H ⊓ f.ker) * Nat.card ↥(H.map f) = Nat.card H := by
  have e : (H ⊓ f.ker : AddSubgroup A) ≃ (f.domRestrict H).ker :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have r : (f.domRestrict H).range = H.map f := by
    change (f.comp H.subtype).range = _
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  rw [Nat.card_congr e, ← r]
  exact AddSubgroup.card_ker_mul_card_range _

theorem kernel_projection [Finite A] (f : A →+ B) (p : A →+ C)
    (hp : p.ker = (twice A).range)
    (hf : (twice B).ker ≤ f.range) :
    Nat.card ↥(f.ker.map p) * Nat.card (twice B).ker = Nat.card p.range := by
  have commute : (twice B).comp f = f.comp (twice A) := by
    ext x
    exact (map_add f x x).symm
  have hr : f.range.map (twice B) = p.ker.map f := by
    rw [← AddMonoidHom.range_comp, commute, AddMonoidHom.range_comp, hp]
  have u := restricted p f.ker
  have v := restricted f p.ker
  have t := restricted (twice B) f.range
  rw [inf_comm] at v
  rw [inf_eq_right.mpr hf, hr] at t
  apply Nat.mul_left_cancel (n := Nat.card p.ker) Nat.card_pos
  rw [AddSubgroup.card_ker_mul_card_range p, ← AddSubgroup.card_ker_mul_card_range f,
    ← t, ← u, ← v]
  ac_rfl

end PooledCost.MaskParity
