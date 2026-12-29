import ShellRealize
import ShellBand

open Finset AkitaFilter
namespace AkitaOriginal.Stock.Incidence
attribute [local irreducible] shell
open Cert

private theorem transfer {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (y : β → ℂ) (x : α → ℂ) (he : ∀ a, y (f a) = x a)
    (hsep : ∀ a b, a ≠ b → 0.000007 ≤ ‖x a - x b‖) :
    ∀ c ∈ univ.image f, ∀ d ∈ univ.image f, c ≠ d → 0.000007 ≤ ‖y c - y d‖ := by
  intro c h₁ d h₂ hcd
  obtain ⟨a,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨b,_,rfl⟩ := mem_image.mp h₂
  rw [he,he]
  exact hsep a b (fun h => hcd (congrArg f h))

theorem four_positions : FourPositions (shell 32 4) value := by
  choose f hf he using point_mem
  have hi : Function.Injective f := by
    intro a b hab
    apply point_inj
    rw [← he,hab,he]
  have hc : #(shell 32 4) = 575360 := by rw [card_shell]; decide +kernel
  have hm : shell 32 4 = univ.image f := by
    symm
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun x _ => hf x)
    rw [hc,card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin]
  refine ⟨hc,?_,?_,?_,?_⟩
  · intro c h
    simpa only [value,Nat.cast_ofNat] using norm_eval_le (mem_shell.mp h) (oddRoot_pow 0)
  · rw [hm]
    exact transfer f value point he Cert.separation
  · rw [hm,sum_image hi.injOn]
    simp only [he]
    exact total_radial
  · rw [hm,sum_image hi.injOn]
    simp only [sum_image hi.injOn,he]
    exact total_inverse

theorem annulus128 : AnnulusOne 128 := annulus_of_four four_positions

end AkitaOriginal.Stock.Incidence
