import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi

open Module
open scoped Classical

namespace AkitaPivots

variable {F I : Type} [Field F] [Fintype I]

theorem coordinates (V : Submodule F (I → F)) :
    ∃ s : Set I, Fintype.card s ≤ finrank F V ∧
      ∀ v : V, (∀ i ∈ s, v.val i = 0) → v = 0 := by
  let p (i : I) : V →ₗ[F] F := (LinearMap.proj i).comp V.subtype
  obtain ⟨s, h, maximal⟩ := exists_maximal_linearIndepOn F p
  refine ⟨s, ?_, ?_⟩
  · have bound := h.linearIndependent.fintype_card_le_finrank
    rwa [Module.finrank_linearMap_self] at bound
  · intro v hz
    have killed (f : V →ₗ[F] F) (hf : f ∈ Submodule.span F (p '' s)) : f v = 0 := by
      induction hf using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, hi, rfl⟩ := hmem
        exact hz i hi
      | zero => rfl
      | add f g _ _ hf hg => simp [hf, hg]
      | smul a f _ hf => simp [hf]
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact hz i hi
    obtain ⟨a, ha, hm⟩ := maximal i hi
    have e : a * v.val i = 0 := killed _ hm
    exact (mul_eq_zero.mp e).resolve_left ha

variable {D A : Type} [Fintype D] [Nonempty D] [Fintype A]

theorem gridCard (code : A → I → D) (inj : Function.Injective code)
    (digit : D → F) (distinct : Function.Injective digit)
    (V : Submodule F (I → F))
    (diff : ∀ x y, (digit ∘ code x) - (digit ∘ code y) ∈ V) :
    Fintype.card A ≤ Fintype.card D ^ finrank F V := by
  obtain ⟨s, bound, detect⟩ := coordinates V
  let encode : A → s → D := fun x i => code x i.val
  have mono : Function.Injective encode := by
    intro x y he
    have hz := detect ⟨_, diff x y⟩ (by
      intro i hi
      have e : code x i = code y i := congrFun he ⟨i, hi⟩
      exact sub_eq_zero.mpr (congrArg digit e))
    have ee : digit ∘ code x = digit ∘ code y := sub_eq_zero.mp (congrArg Subtype.val hz)
    exact inj (funext fun i => distinct (congrFun ee i))
  have n := Fintype.card_le_of_injective encode mono
  rw [Fintype.card_fun] at n
  exact n.trans (Nat.pow_le_pow_right Fintype.card_pos bound)

theorem sliceCard {W : Type} [AddCommGroup W] [Module F W] [Module.Finite F W]
    (code : A → I → D) (inj : Function.Injective code)
    (digit : D → F) (distinct : Function.Injective digit)
    (test : (I → F) →ₗ[F] W) (onto : Function.Surjective test)
    (same : ∀ x y, test (digit ∘ code x) = test (digit ∘ code y)) :
    Fintype.card A ≤ Fintype.card D ^ (Fintype.card I - finrank F W) := by
  have dim := test.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_pi] at dim
  rw [← dim, Nat.add_sub_cancel_left]
  apply gridCard code inj digit distinct (LinearMap.ker test)
  intro x y
  rw [LinearMap.mem_ker, map_sub, same x y, sub_self]

end AkitaPivots
