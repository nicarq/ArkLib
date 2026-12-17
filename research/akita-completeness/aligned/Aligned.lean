import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace AkitaAligned

variable {U V D S Y : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup D]
  [AddCommGroup S] [AddCommGroup Y]

theorem preserveScalar (early : U →+ V) (discard : U →+ D) (scalar : U →+ S)
    (keep : U →+ Y)
    (lift : ∀ y, ∃ x, early x = 0 ∧ discard x = 0 ∧ keep x = y)
    (correct : ∀ x, early x = 0 → discard x = 0 →
      ∃ k, early k = 0 ∧ discard k = 0 ∧ keep k = 0 ∧ scalar k = scalar x) :
    ∀ y, ∃ x, early x = 0 ∧ discard x = 0 ∧ scalar x = 0 ∧ keep x = y := by
  intro y
  obtain ⟨x, he, hd, hy⟩ := lift y
  obtain ⟨k, ke, kd, ky, ks⟩ := correct x he hd
  exact ⟨x-k, by rw [map_sub, he, ke, sub_zero], by rw [map_sub, hd, kd, sub_zero],
    by rw [map_sub, ks, sub_self], by rw [map_sub, hy, ky, sub_zero]⟩

theorem jointCount (early : U →+ V) (discard : U →+ D) (scalar : U →+ S)
    (keep : U →+ Y) (e : V) (d : D) (s : S) (y : Y)
    (lift : ∀ t, ∃ x, early x = 0 ∧ discard x = 0 ∧ keep x = t)
    (correct : ∀ x, early x = 0 → discard x = 0 →
      ∃ k, early k = 0 ∧ discard k = 0 ∧ keep k = 0 ∧ scalar k = scalar x) :
    Nat.card {x // early x = e ∧ discard x = d ∧ scalar x = s} =
    Nat.card Y * Nat.card {x // early x = e ∧ discard x = d ∧ scalar x = s ∧ keep x = y} := by
  choose shift hv hd hs hy using preserveScalar early discard scalar keep lift correct
  let A := {x // early x = e ∧ discard x = d ∧ scalar x = s}
  let B := {x // early x = e ∧ discard x = d ∧ scalar x = s ∧ keep x = y}
  let f : A → Y × B := fun x =>
    (keep x.val, ⟨x.val - shift (keep x.val - y),
      by rw [map_sub, hv, sub_zero, x.property.1],
      by rw [map_sub, hd, sub_zero, x.property.2.1],
      by rw [map_sub, hs, sub_zero, x.property.2.2],
      by rw [map_sub, hy, sub_sub_cancel]⟩)
  let g : Y × B → A := fun z =>
    ⟨z.2.val + shift (z.1 - y),
      by rw [map_add, hv, add_zero, z.2.property.1],
      by rw [map_add, hd, add_zero, z.2.property.2.1],
      by rw [map_add, hs, add_zero, z.2.property.2.2.1]⟩
  refine (Nat.card_congr (Equiv.mk f g ?_ ?_)).trans (Nat.card_prod Y B)
  · intro x
    apply Subtype.ext
    exact sub_add_cancel _ _
  · rintro ⟨t,x⟩
    have h : keep (x.val + shift (t-y)) = t := by
      rw [map_add, hy, x.property.2.2.2]
      abel
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change x.val + shift (t-y) - shift (keep (x.val + shift (t-y)) - y) = x.val
      rw [h, add_sub_cancel_right]

theorem structuralZero (j : ℕ) (hj : j < 512) :
    let t := (9*512+j-3312)/8
    162 ≤ t ∧ t ≤ 225 ∧ 16 ≤ t/10 ∧ t/10 ≤ 22 := by
  dsimp
  omega

theorem emptyRow {A : Type*} [Zero A] (image : ℕ → A)
    (h : ∀ i, 16 ≤ i/10 → i/10 ≤ 22 → image i = 0)
    (j : ℕ) (hj : j < 512) : image ((9*512+j-3312)/8) = 0 :=
  h _ (structuralZero j hj).2.2.1 (structuralZero j hj).2.2.2

theorem uncovered (a b : ℝ) (ha : a ≤ 57344) (hb : b ≤ 16)
    (h : 0 ≤ b) : b * (a - 19152) ≤ 611072 := by
  nlinarith

theorem energyGap (w h x p m c e : ℝ)
    (hw : h ≤ 800000000) (hx : x ≤ 20680794 + 430000) (hm : m ≤ 1267730)
    (hc : c ≤ 49152) (he : e ≤ x + 12/(11*1024)*w + p + c)
    (hbad : 24900000 < e) :
    1620000 < 12/(11*1024)*max 0 (w-h) + (p-m) := by
  linarith [le_max_right (0:ℝ) (w-h)]

theorem squareBudget (w p bad : ℝ)
    (hw : w ≤ (1001/880)*75000000000000)
    (hp : p ≤ 161513356)
    (hb : bad*1620000^2 ≤ (12/(11*1024))^2*w + p) :
    bad ≤ 99/1000000 := by linarith

theorem conditionalGuarantee (a b c d bad : ℝ)
    (ha : a ≤ 99/1000000) (hb : b ≤ 19/1000000)
    (hc : c ≤ 3/1000000) (hd : d ≤ 1/1000000)
    (hs : bad ≤ a+b+c+d) : 1-bad ≥ 999878/1000000 := by linarith

#print axioms preserveScalar
#print axioms jointCount
#print axioms structuralZero
#print axioms emptyRow
#print axioms uncovered
#print axioms energyGap
#print axioms squareBudget
#print axioms conditionalGuarantee

end AkitaAligned
