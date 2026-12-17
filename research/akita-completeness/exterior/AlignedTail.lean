import Tail

open Finset
namespace AkitaExterior

theorem injectiveMask {R α : Type*} [CommRing R] (s base : R) (hs : IsUnit s)
    (mask : α → R) (hm : Function.Injective mask) :
    Function.Injective (fun a => base + s * mask a) := by
  intro a b h
  apply hm
  exact hs.mul_left_cancel (add_left_cancel h)

theorem responseCount {R α : Type*} [CommRing R] [Fintype α] [DecidableEq R]
    (s base : R) (hs : IsUnit s) (mask : α → R) (hm : Function.Injective mask)
    (targets : Finset R) :
    (univ.filter fun a => base + s * mask a ∈ targets).card ≤ targets.card := by
  apply card_le_card_of_injOn (fun a => base + s * mask a)
  · intro x hx
    exact (mem_filter.mp hx).2
  · exact (injectiveMask s base hs mask hm).injOn

theorem filterCost (mass pass cap : ℝ) (h : mass ≤ cap)
    (hp : (995:ℝ)/1000 ≤ pass) (hc : 0 ≤ cap) :
    mass / pass ≤ cap * (1000/995) := by
  rw [div_le_iff₀ (by linarith : 0 < pass)]
  nlinarith

end AkitaExterior
