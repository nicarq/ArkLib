import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

namespace AkitaConsecutive

def Covers (b a : ℕ) : Prop :=
  ∀ i : ℕ, i < 64 → ∃ j d : ℕ, j < 6 ∧ d < 11 ∧ 11*((b+j)%128)+d=64*a+i

theorem noWrap (r i : ℕ) (hr : r < 128) (hi : i < 6)
    (h : 320 ≤ 11*((r+i)%128)+10) : r+i < 128 := by
  by_contra! ge
  have small : r+i-128 < 128 := by omega
  rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt small] at h
  omega

theorem windows (b a : ℕ) (ha : 5 ≤ a ∧ a < 10) :
    Covers b a ↔ a=5 ∧ b%128=29 := by
  constructor
  · intro h
    obtain ⟨i,x,hi,hx,hl⟩ := h 0 (by decide)
    obtain ⟨j,y,hj,hy,hr⟩ := h 63 (by decide)
    rw [← Nat.mod_add_mod b 128 i] at hl
    rw [← Nat.mod_add_mod b 128 j] at hr
    have ui := noWrap (b%128) i (Nat.mod_lt _ (by decide)) hi (by omega)
    have uj := noWrap (b%128) j (Nat.mod_lt _ (by decide)) hj (by omega)
    rw [Nat.mod_eq_of_lt ui] at hl
    rw [Nat.mod_eq_of_lt uj] at hr
    have bound : 64*a ≤ 11*(b%128)+2 ∧ 11*(b%128) ≤ 64*a := by omega
    have cases : a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> omega
  · rintro ⟨rfl,hb⟩ i hi
    refine ⟨(i+1)/11, (i+1)%11, by omega, by omega, ?_⟩
    rw [← Nat.mod_add_mod b 128, hb]
    omega

theorem eightStarts (b : ℕ) :
    b+5<1024 ∧ b%128=29 ↔ ∃ t : ℕ, t<8 ∧ b=128*t+29 := by
  constructor
  · intro h
    exact ⟨b/128,by omega,by omega⟩
  · rintro ⟨t,ht,rfl⟩
    omega

theorem smallAddress (j : ℕ) (hj : j < 1024) :
    88*29 ≤ (5120+j)/2 ∧ (5120+j)/2 < 88*35 ∧
    320 ≤ (5120+j)/16 ∧ (5120+j)/16 < 384 := by omega

variable {U V Y : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup Y]

theorem correctionIff (l : U →+ V) (h : U →+ Y) :
    (∀ y, ∃ x, l x = 0 ∧ h x = y) ↔
    (Function.Surjective h ∧ ∀ x, ∃ k, h k = 0 ∧ l k = l x) := by
  constructor
  · intro lift
    constructor
    · intro y
      obtain ⟨x,_,hx⟩ := lift y
      exact ⟨x,hx⟩
    · intro x
      obtain ⟨z,hz,hx⟩ := lift (h x)
      exact ⟨x-z, by rw [map_sub,hx,sub_self], by rw [map_sub,hz,sub_zero]⟩
  · rintro ⟨onto,corr⟩ y
    obtain ⟨x,hx⟩ := onto y
    obtain ⟨k,hk,hl⟩ := corr x
    exact ⟨x-k, by rw [map_sub,hl,sub_self], by rw [map_sub,hk,sub_zero,hx]⟩

theorem adaptiveCount (l : U →+ V) (h : V → U →+ Y) (v : V) (y : Y)
    (onto : Function.Surjective (h v))
    (corr : ∀ x, ∃ k, h v k = 0 ∧ l k = l x) :
    Nat.card {x // l x = v} =
      Nat.card Y * Nat.card {x // l x = v ∧ h v x = y} := by
  have lifts := (correctionIff l (h v)).mpr ⟨onto,corr⟩
  choose shift sl sh using lifts
  let A := {x // l x = v}
  let B := {x // l x = v ∧ h v x = y}
  let f : A → Y × B := fun x =>
    (h v x.val, ⟨x.val - shift (h v x.val - y),
      by rw [map_sub,sl,sub_zero,x.property],
      by rw [map_sub,sh,sub_sub_cancel]⟩)
  let g : Y × B → A := fun p =>
    ⟨p.2.val + shift (p.1 - y), by rw [map_add,sl,add_zero,p.2.property.1]⟩
  refine (Nat.card_congr (Equiv.mk f g ?_ ?_)).trans (Nat.card_prod Y B)
  · intro x
    apply Subtype.ext
    exact sub_add_cancel _ _
  · rintro ⟨u,b⟩
    have hu : h v (b.val + shift (u-y)) = u := by
      rw [map_add,b.property.2,sh]
      abel
    apply Prod.ext
    · exact hu
    · apply Subtype.ext
      change b.val + shift (u-y) - shift (h v (b.val + shift (u-y)) - y) = b.val
      rw [hu,add_sub_cancel_right]

theorem combineGroups {W : Type*} [AddCommGroup W]
    (early : U →+ V) (paid : U →+ W) (nextRow : U →+ Y)
    (previous : ∀ w, ∃ u, early u = 0 ∧ paid u = w ∧ nextRow u = 0)
    (step : ∀ y, ∃ u, early u = 0 ∧ nextRow u = y) :
    ∀ w y, ∃ u, early u = 0 ∧ paid u = w ∧ nextRow u = y := by
  intro w y
  obtain ⟨b,eb,nb⟩ := step y
  obtain ⟨a,ea,pa,na⟩ := previous (w - paid b)
  exact ⟨a+b, by rw [map_add,ea,eb,zero_add], by rw [map_add,pa,sub_add_cancel],
    by rw [map_add,na,nb,zero_add]⟩

theorem earlierProducts {R : Type*} [CommRing R] (c d s t inv : R)
    (hc : inv*c = 1) (ht : t = 0) (h : c*s+d*t=0) : s=0 := by
  rw [ht,mul_zero,add_zero] at h
  calc
    s = (inv*c)*s := by rw [hc,one_mul]
    _ = 0 := by rw [mul_assoc,h,mul_zero]

#print axioms noWrap
#print axioms windows
#print axioms eightStarts
#print axioms smallAddress
#print axioms correctionIff
#print axioms adaptiveCount
#print axioms combineGroups
#print axioms earlierProducts

end AkitaConsecutive
