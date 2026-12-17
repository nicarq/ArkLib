import Reference

open Finset
namespace AkitaReference

theorem slotBounds (h : ℕ) (lo : 256 ≤ h) (hi : h < 640) :
    640 ≤ h + 440 ∧ h + 440 < 1408 ∧ h%5 = (h+440)%5 ∧
    (h+440)/5 = h/5 + 88 ∧ h/5 < 128 ∧ 51 ≤ h/5 := by omega

theorem outerIndex (h s : ℕ) (hi : h < 640) (hs : s < 8) :
    (8*(h+440)+s)/88 = (8*h+s)/88 + 40 ∧
    (8*(h+440)+s)%88 = (8*h+s)%88 ∧
    (8*(h+440)+s)/88 < 128 := by omega

theorem openingIndex (h s : ℕ) (hi : h < 640) (hs : s < 8) :
    (8*(h+440)+s)/11 = (8*h+s)/11 + 320 ∧
    (8*(h+440)+s)%11 = (8*h+s)%11 ∧
    (8*(h+440)+s)/11 < 1024 := by omega

def exposeSum (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.1+p.2,p.1)
  invFun p := (p.2,p.1-p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem conditionalUniform {G : Type} [Fintype G] [AddCommGroup G]
    (f : G → G → ℝ) :
    ∑ p : G × G, f (p.1+p.2) p.1 = ∑ s : G, ∑ x : G, f s x := by
  rw [← Fintype.sum_prod_type' f]
  exact Fintype.sum_equiv (exposeSum G) _ _ (fun _ => rfl)

theorem repeatedMultiplier {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (a b δ : G) : f (a+δ) + f (b-δ) = f a + f b := by
  rw [← map_add, ← map_add]
  congr 1
  abel

theorem bandUniform {R I : Type} [CommRing R] [Fintype R] [Fintype I] [DecidableEq I]
    (c : I → Rˣ) (shift : I → R) (f : (I → R) → ℝ) :
    ∑ x : I → R, f (fun i => (c i : R) * x i + shift i) = ∑ y : I → R, f y := by
  let e : (I → R) ≃ (I → R) := {
    toFun := fun x i => (c i : R) * x i + shift i
    invFun := fun y i => (↑(c i)⁻¹ : R) * (y i - shift i)
    left_inv := by intro x; funext i; simp
    right_inv := by intro y; funext i; simp }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end AkitaReference
