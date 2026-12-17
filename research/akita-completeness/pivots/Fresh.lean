import Windows

open Finset
open OAI.RyserCoveringCounterexample.FiniteLaw
open scoped Classical

namespace AkitaPivots

variable {F I J R B : Type} [Field F] [CommRing R] [Fintype I] [Fintype J]
    (a : I → J → R) (stage : I → ℕ) (n : ℕ) (p : R ≃+* (B → F))

theorem splitLift
    (sep : ∀ b i, stage i < n → separated (fun k j => p (a k j) b) stage i)
    (y : I → R) (fixed : ∀ i, n ≤ stage i → y i = 0) :
    ∃ u, images a u = y := by
  have lift (b : B) :=
    jointLift (fun k j => p (a k j) b) stage n (sep b) (fun i => p (y i) b)
      (fun i h => by simp [fixed i h])
  choose v hv using lift
  refine ⟨fun j => p.symm (fun b => v b j), ?_⟩
  funext i
  apply p.injective
  funext b
  simpa [images, Finset.sum_apply] using congrFun (hv b) i

def selected : (J → R) →+ ({i // stage i < n} → R) where
  toFun x i := images a x i.val
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def holds (old : I → R) (x : J → R) : Prop :=
  ∀ i, n ≤ stage i → images a x i = old i

theorem freshLaw [Fintype R]
    (sep : ∀ b i, stage i < n → separated (fun k j => p (a k j) b) stage i)
    (old : I → R) [Nonempty {x // holds a stage n old x}] :
    (uniform {x // holds a stage n old x}).map (fun x => selected a stage n x.val) =
      uniform ({i // stage i < n} → R) := by
  apply AkitaReach.translationLaw
  intro y
  let target (i : I) := if h : stage i < n then y ⟨i,h⟩ else 0
  have fix (i : I) (hi : n ≤ stage i) : target i = 0 := by simp [target, hi.not_gt]
  obtain ⟨u,hu⟩ := splitLift a stage n p sep target fix
  refine ⟨u, ?_, ?_⟩
  · ext i
    simp [selected, hu, target, i.property]
  · intro x
    unfold holds
    rw [map_add, hu]
    exact ⟨fun h i hi => by simpa [fix i hi] using h i hi,
      fun h i hi => by simp [fix i hi, h i hi]⟩

end AkitaPivots
