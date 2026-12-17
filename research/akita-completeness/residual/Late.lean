import Mathlib
import RowSpace

open Finset Module

namespace AkitaLate

variable {K : Type*} [Field K]

theorem compressionSupport (s t d : ℕ) (hs : 94 ≤ s ∧ s < 128) (ht : t < 8) (hd : d < 10) :
    1034 ≤ (88*s+11*t+d)/8 ∧ (88*s+11*t+d)/8 < 1408 ∧
    (88*s+11*t+d)%11 = d := by omega

theorem sourceStart (i d : ℕ) (hd : d < 11)
    (h : 96*256 ≤ 16768+11*i+d) : 709 ≤ i := by omega

theorem gridStep {ι : Type*} [Fintype ι] (digits : Finset K) (hd : digits.card = 8)
    (s : Finset (ι → K)) (U : Submodule K (ι → K))
    (inSpace : ∀ x ∈ s, x ∈ U) (grid : ∀ x ∈ s, ∀ i, x i ∈ digits)
    {d j : ℕ} (dim : finrank K U ≤ d + j) : s.card ≤ 8^(d+j) := by
  apply Retained.gridCount id 8 (d+j) (by decide) s U dim
  · exact Set.injOn_id _
  · exact fun x hx y hy => U.sub_mem (inSpace x hx) (inSpace y hy)
  · exact fun i => ⟨digits, hd.le, fun x hx => grid x hx i⟩

theorem shiftCover (y : ℕ → K) :
    ∃ u v : ℕ → K, (∀ i, 256 ≤ i → u i = 0 ∧ v i = 0) ∧
      ∀ j < 511, y j = u j + if j < 255 then 0 else v (j-255) := by
  refine ⟨fun i => if i < 255 then y i else 0, fun i => if i < 256 then y (i+255) else 0, ?_, ?_⟩
  · intro i hi
    simp [show ¬ i < 255 by omega, show ¬ i < 256 by omega]
  · intro j hj
    by_cases h : j < 255
    · simp [h]
    · simp [h, show j-255 < 256 by omega, show j-255+255 = j by omega]

theorem completeDirection {A B V : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [Module.Finite K B] (f : V →ₗ[K] A) (g : V →ₗ[K] B)
    (rank : finrank K (LinearMap.range (f.prod g)) =
      finrank K (LinearMap.range f) + finrank K B)
    (y : B) : ∃ x, f x = 0 ∧ g x = y := by
  let h := g.comp (LinearMap.ker f).subtype
  have eq : LinearMap.ker (f.prod g) = LinearMap.ker f ⊓ LinearMap.ker g := by
    ext x
    simp [LinearMap.mem_ker]
  have k : (LinearMap.ker h).map (LinearMap.ker f).subtype = LinearMap.ker (f.prod g) := by
    rw [eq]
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv)⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy),rfl⟩
  have mapdim := (Submodule.equivMapOfInjective (LinearMap.ker f).subtype
    (LinearMap.ker f).subtype_injective (LinearMap.ker h)).finrank_eq
  rw [k] at mapdim
  have whole := LinearMap.finrank_range_add_finrank_ker (f.prod g)
  have first := LinearMap.finrank_range_add_finrank_ker f
  have rest := LinearMap.finrank_range_add_finrank_ker h
  have onto : LinearMap.range h = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨x,hx⟩ := (LinearMap.range_eq_top.mp onto) y
  exact ⟨x, LinearMap.mem_ker.mp x.property, hx⟩

theorem sameDifference {V : Type*} [AddCommGroup V] (u v : Fin 1024 → V) (s t : V)
    (obs : ∀ i, s+u i = t+v i) (i j : Fin 1024) : u i-v i = u j-v j := by
  have h (k) : u k-v k = t-s := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (u k)]
    exact obs k
  exact (h i).trans (h j).symm

theorem replaceOnGood {X Y : Type*} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (read : X → Y) (move : X → Y → X)
    (stable : ∀ x y, move (x + move x y) y = move x y)
    (payoff : X → Y → ℕ)
    (act : ∀ x y, payoff (x + move x y) (read (x + move x y)) = payoff x (read x + y)) :
    Fintype.card Y * (∑ x, payoff x (read x)) = ∑ x, ∑ y, payoff x y := by
  have shift (y : Y) : Function.Injective (fun x => x + move x y) := by
    intro x z h
    change x + move x y = z + move z y at h
    have eq : move x y = move z y := by rw [← stable x y, h, stable]
    rw [eq] at h
    exact add_right_cancel h
  have eq (y : Y) : ∑ x, payoff x (read x) = ∑ x, payoff x (read x + y) := by
    let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (shift y))
    exact (Fintype.sum_equiv e (fun x => payoff x (read x + y))
      (fun x => payoff x (read x)) (fun x => (act x y).symm)).symm
  calc
    _ = ∑ _ : Y, ∑ x, payoff x (read x) := by simp
    _ = ∑ y, ∑ x, payoff x (read x + y) := Finset.sum_congr rfl (fun y _ => eq y)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ =>
        Fintype.sum_equiv (Equiv.addLeft (read x)) _ _ fun _ => rfl

end AkitaLate
